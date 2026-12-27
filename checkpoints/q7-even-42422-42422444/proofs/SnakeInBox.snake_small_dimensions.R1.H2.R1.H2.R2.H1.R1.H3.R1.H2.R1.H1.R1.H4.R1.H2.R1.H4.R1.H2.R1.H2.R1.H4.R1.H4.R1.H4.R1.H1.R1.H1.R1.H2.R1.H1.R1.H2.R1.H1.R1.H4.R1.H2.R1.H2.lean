import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s38901 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260743) (lf 90117) (lf 90117)) (node (lf 1297089471455674396) (lf 1026920777309929496) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 14295867589) (lf 954865381355978810) (lf 14295867589) (lf 14295867589)) (node (lf 107598678076773038304034852) (lf 6272586621870053474326) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 79174032212100) (lf 3252619) (lf 79174032212100) (lf 79174032212100)) (node (lf 12550758563) (lf 8412535038512355262492) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140365) (lf 123152819290198) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941613) (lf 999900282681540634) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 12482723851) (lf 1812127763) (lf 1812127763)) (node (lf 1466515) (lf 112162668904506) (lf 1466515) (lf 1466515)) (node (lf 6107586579) (lf 8559964864919107715080) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 8191264189316566958122) (lf 7986667575) (lf 7986667575))) (node (node (lf 120409073885339) (lf 1008908577555300363) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124077) (lf 918828889500385324) (lf 4094124077) (lf 4094124077)) (node (lf 14832804045) (lf 8191075021639542636556) (lf 14832804045) (lf 14832804045)) (lf 3277079))) (node (node (node (lf 1138823) (lf 3342673) (lf 1138823) (lf 1138823)) (node (lf 12013838499) (lf 1026932871938015256) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106338197510) (lf 8486511182484352008250) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 828753600967917590) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 97318390292645) (lf 8412634117704157593628) (lf 97318390292645) (lf 97318390292645)) (node (lf 8707800064226900869260) (lf 1035951067114553440) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856897071) (lf 909828290536620064) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190509573) (lf 14630871130) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680279) (lf 136353133035596) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832803989) (lf 855785093397463048) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 8560289146082511536176) (lf 2105565) (lf 2105565))) (node (node (lf 33537319477261) (lf 1117009265149542484) (lf 33537319477261) (lf 33537319477261)) (node (lf 12819292319) (lf 9150593961442522431532) (lf 12819292319) (lf 12819292319)) (node (lf 105784551419033653416149022) (lf 7231979437793722482700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321))) (node (node (node (lf 1409392645) (lf 3342687) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 119854284357656) (lf 15369281699) (lf 15369281699)) (node (lf 15637995657) (lf 8412697194487219961932) (lf 15637995657) (lf 15637995657)) (node (lf 135805189808295) (lf 7453340372176197894166) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647199) (lf 100064886702104) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 8265123215508996046876) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 101166210785318) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 7453340379872779288612) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 47832447049751) (lf 16644104312) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 126458467762266) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955625001034) (lf 5903624713299868942348) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3293443) (lf 999907981276201030) (lf 3293443) (lf 3293443))) (node (node (lf 990879889489084564) (lf 1117019160754192486) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 140750240546976) (lf 8043735279319965663286) (lf 140750240546976) (lf 140750240546976)) (node (lf 123710025212113) (lf 6272586620770541846548) (lf 123710025212113) (lf 123710025212113)) (lf 3260715))) (node (node (node (lf 7231862348606289805445) (lf 3162479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 819750800901554310) (lf 123155772080156) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175256455500821782538) (lf 8412697198885266473044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16712016103) (lf 6272631660065350516762) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695919) (lf 819740903416971292) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 119858310889516) (lf 12819226791) (lf 12819226791)) (node (lf 1513262256791076940) (lf 7674476113383164837896) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763))) (node (node (lf 1261021641035644936) (lf 1026915282369413164) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064422427) (lf 8043600165833586163756) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241869909) (lf 7231799293808627335180) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 8560199081786545356862) (lf 3244301) (lf 3244301))) (node (node (lf 10805829783) (lf 14630469656) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 8486511180285328752694) (lf 15235375299) (lf 15235375299)) (node (lf 6913024067) (lf 828759098391920660) (lf 6913024067) (lf 6913024067)) (lf 3522875)))) (node (node (node (node (lf 155659) (lf 3195211) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 954865381221548056) (lf 15100813471) (lf 15100813471)) (node (lf 14295801989) (lf 8486457139288823463994) (lf 14295801989) (lf 14295801989)) (node (lf 128108474179749) (lf 8191048005539336503318) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 352267) (lf 3449251) (lf 352267) (lf 352267)) (node (lf 33538393350187) (lf 7527109337371195686940) (lf 33538393350187) (lf 33538393350187)) (node (lf 100344827939109294114897932) (lf 126451354222678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315693645) (lf 7453376403172240179226) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013707411) (lf 13690830859) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 6493974564656153624584) (lf 14698569923) (lf 14698569923)) (node (lf 136356019617974) (lf 909828291610361904) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 6862900449933387776138) (lf 981896878281670732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564735) (lf 8412670155297269645356) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 828753600296828940) (lf 1826911) (lf 1826911)) (lf 3522841))) (node (node (node (lf 1204363) (lf 3473749) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 9150611983537613340730) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 8191120063133374562326) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 112711552868493) (lf 3441023) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739125901) (lf 954848888681562140) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 999873891919446024) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 7453340377673756033056) (lf 7449927727) (lf 7449927727))) (node (node (lf 117108525670547) (lf 15033524320) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 125358553464916) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641372183) (lf 999900281473581064) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652382) (lf 936853188446388286) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 85837127663781805736280076) (lf 1008926172627337306) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12819308721) (lf 1116987273641852972) (lf 12819308721) (lf 12819308721)) (node (lf 123160269373598) (lf 7674755338759085572108) (lf 123160269373598) (lf 123160269373598)) (lf 3195173))) (node (node (node (lf 4630683653) (lf 3490145) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1035953265466703896) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1908933) (lf 8412724216084984234060) (lf 1908933) (lf 1908933)) (node (lf 9076843046387410583718) (lf 7453376400973216923670) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1187975) (lf 116557561364504) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 9150566931048665137180) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 111063023394890) (lf 13893198023) (lf 13893198023)) (node (lf 974965) (lf 828759099599880230) (lf 974965) (lf 974965))) (node (node (lf 84023517546408279781031942) (lf 819749699509993516) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 7010591510958326464662) (lf 126458870415456) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287405265141786) (lf 6493920523659648335884) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3482023) (lf 1044946176573243466) (lf 3482023) (lf 3482023))) (node (node (lf 1302559) (lf 837755296490422296) (lf 1302559) (lf 1302559)) (node (lf 4765294659) (lf 954863184077553718) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 6493974571253223391252) (lf 141302345490641) (lf 141302345490641)) (lf 3178801))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 6715389547731715719196) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410282221763) (lf 8412724220483030745172) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040960203) (lf 828753601236353050) (lf 16040960203) (lf 16040960203))) (node (node (lf 11879456909) (lf 1008892087766876188) (lf 11879456909) (lf 11879456909)) (node (lf 167129056133164) (lf 11543642156) (lf 167129056133164) (lf 167129056133164)) (node (lf 15101206735) (lf 7674512142180183867400) (lf 15101206735) (lf 15101206735)) (node (lf 958565) (lf 8560199068592405823526) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 918834388870463542) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051482) (lf 9150404810258172526636) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510321741) (lf 8559964867118130970636) (lf 6510321741) (lf 6510321741)) (node (lf 3162383) (lf 8191291226307494019142) (lf 3162383) (lf 3162383))) (node (node (lf 12819095707) (lf 917528) (lf 12819095707) (lf 12819095707)) (node (lf 55530505150531) (lf 1026920778115612726) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 936849887495585812) (lf 15369789603) (lf 15369789603)) (lf 3277119)))) (node (node (node (node (lf 548883) (lf 3391821) (lf 548883) (lf 548883)) (node (lf 1008894837821505680) (lf 1026922976333217816) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 125907840311429) (lf 1008908577555529786) (lf 125907840311429) (lf 125907840311429)) (node (lf 1044961022799544484) (lf 828750302432985110) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 1400971) (lf 3187075) (lf 1400971) (lf 1400971)) (node (lf 33538124898317) (lf 8412553052910864777244) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886871693) (lf 1008926170815397978) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941709) (lf 7453223284083444187168) (lf 1941709) (lf 1941709))) (node (node (lf 14161207443) (lf 14227767307) (lf 14161207443) (lf 14161207443)) (node (lf 12013838485) (lf 136351925076026) (lf 12013838485) (lf 12013838485)) (node (lf 46734814781461) (lf 7674566185375712411656) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307161204) (lf 1071957878195994672) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8043618172539877081226) (lf 1117004865827602443) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4228341791) (lf 1026915279752052780) (lf 4228341791) (lf 4228341791)) (node (lf 53332690001999) (lf 7010555458514021908492) (lf 53332690001999) (lf 53332690001999)) (lf 3277083))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 123151745466392) (lf 1351717) (lf 1351717)) (node (lf 1630405) (lf 8412670172889455689804) (lf 1630405) (lf 1630405)) (node (lf 135805324288167) (lf 855785094336987158) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 112711552966797) (lf 100064886702087) (lf 112711552966797) (lf 112711552966797)) (node (lf 130303739076749) (lf 8486457122796149047324) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747535) (lf 936831193717538838) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 828753601907441700) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295474325) (lf 15436144742) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091751) (lf 14630469718) (lf 105015777091751) (lf 105015777091751)) (node (lf 1843413) (lf 7453367386077380771848) (lf 1843413) (lf 1843413)) (node (lf 2105593) (lf 891820490707484740) (lf 2105593) (lf 2105593))) (node (node (lf 88521223397517) (lf 1117012563684425818) (lf 88521223397517) (lf 88521223397517)) (node (lf 17248542897) (lf 8412553067204515938358) (lf 17248542897) (lf 17248542897)) (node (lf 1843297) (lf 5682272796012252938260) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3391845) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 136347495825432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1712265) (lf 8486529206778466173004) (lf 1712265) (lf 1712265)) (node (lf 62129454243941) (lf 8781559988681230073878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1302667) (lf 7516389383) (lf 1302667) (lf 1302667)) (node (lf 7449600047) (lf 9150593952646429409308) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 936857581996605510) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091))) (node (node (lf 100065692762246) (lf 954857688331354156) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 15301738596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 7305577262904345001996) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178761) (lf 1071971072872398928) (lf 3178761) (lf 3178761))) (node (node (lf 6375612447) (lf 85769423388696) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 100063075024950) (lf 13356277955) (lf 13356277955)) (node (lf 17248821457) (lf 7453205263087864905748) (lf 17248821457) (lf 17248821457)) (lf 3359031))) (node (node (node (lf 1368199) (lf 3457393) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8043555121041219354652) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14698537163) (lf 9150611997831264501844) (lf 14698537163) (lf 14698537163)) (node (lf 16040878251) (lf 7010528444612839030810) (lf 16040878251) (lf 16040878251))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 11879702701) (lf 116560447045686) (lf 11879702701) (lf 11879702701)) (node (lf 1008921229322190992) (lf 6051207670890045292552) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147495) (lf 909828291207708714) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 981884783653765174) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276699) (lf 8264979109117012951084) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241755165) (lf 6493947545257412608012) (lf 6241755165) (lf 6241755165)) (node (lf 3293455) (lf 8191291228506517274698) (lf 3293455) (lf 3293455))) (node (node (lf 14966841503) (lf 981879282806915096) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 7822338323837052616762) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1859779) (lf 7453367392674450538516) (lf 1859779) (lf 1859779)) (lf 3457347)))) (node (node (node (node (lf 1138821) (lf 3211601) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 954875276826345496) (lf 2886000675) (lf 2886000675)) (node (lf 47834057990211) (lf 8265123232001670463546) (lf 47834057990211) (lf 47834057990211)) (node (lf 61029942616135) (lf 8191075027137100775446) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 33538393350157) (lf 7822338307344378200092) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 9150612001129799385178) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 7305703374689027883040) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 1138774) (lf 1220629) (lf 1220629)) (node (lf 101167016476820) (lf 123158993305676) (lf 101167016476820) (lf 101167016476820)) (node (lf 102762974726246480931749908) (lf 828753600028393480) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 892989) (lf 7674737344151785357360) (lf 892989) (lf 892989))) (node (node (lf 33537319477275) (lf 1008922874092453972) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325111) (lf 981879284283686956) (lf 12819325111) (lf 12819325111)) (node (lf 6510338079) (lf 936849886958714892) (lf 6510338079) (lf 6510338079)) (lf 3490077))) (node (node (node (lf 872488965) (lf 3440987) (lf 872488965) (lf 872488965)) (node (lf 10773348923200854310916) (lf 136347495612440) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15638077639) (lf 1026932871938097228) (lf 15638077639) (lf 15638077639)) (node (lf 127008828350631) (lf 936849887629803542) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980976582794) (lf 196619) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1062944631225090188) (lf 1008892084881113116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989319) (lf 999883787524096026) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913457) (lf 7453277329477995986980) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238247673875) (lf 1106032) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802102669479) (lf 917590) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 8191264170624869285896) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1044942878038360132) (lf 3195139) (lf 3195139))) (node (node (lf 121506840682645) (lf 1117015862219309152) (lf 121506840682645) (lf 121506840682645)) (node (lf 17248493729) (lf 8412634131997808754742) (lf 17248493729) (lf 17248493729)) (node (lf 1585320401457348640) (lf 7674521155976508391444) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3326247))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (node (lf 100617059360931) (lf 112160655638556) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 1117004865827897420) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800420) (lf 828750302701420570) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 1433735) (lf 10470088732) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 102266124582956) (lf 16040468655) (lf 16040468655)) (node (lf 53331750412365) (lf 999913474338046032) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023651) (lf 1044936279760633894) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 981879286095626284) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 16643981424) (lf 16711622839) (lf 16711622839)) (node (lf 990912328639266970) (lf 8559955859918876213260) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 7453367415764194721854) (lf 3293449) (lf 3293449))) (node (node (lf 4228112407) (lf 12482723864) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 8486484158687564480566) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 7453223277486374420500) (lf 1859683) (lf 1859683)) (lf 3359035))) (node (node (node (lf 1188963496369373188) (lf 3391859) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11745468587) (lf 7527091322972686172188) (lf 11745468587) (lf 11745468587)) (node (lf 44535388921925) (lf 119854284357718) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723248810) (lf 855785094605422618) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 7674638256168252833928) (lf 12214919222) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959873587) (lf 125356540198966) (lf 3959873587) (lf 3959873587)) (node (lf 5704933443) (lf 7305586267904576503816) (lf 5704933443) (lf 5704933443)) (node (lf 974935) (lf 7453340383171314171946) (lf 974935) (lf 974935))) (node (node (lf 102815008792731) (lf 1035927979182309430) (lf 102815008792731) (lf 102815008792731)) (node (lf 104466155454618) (lf 918828887755554860) (lf 104466155454618) (lf 104466155454618)) (node (lf 14832853149) (lf 6272613637970259607564) (lf 14832853149) (lf 14832853149)) (lf 3277077)) (node (node (lf 53328528793625) (lf 94565516541976) (lf 53328528793625) (lf 53328528793625)) (node (lf 15369543875) (lf 8412634134196832010298) (lf 15369543875) (lf 15369543875)) (node (lf 107598678076773038304280644) (lf 8560199058696801173524) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342661))))) (node (node (node (node (node (lf 155653) (lf 3293511) (lf 155653) (lf 155653)) (node (lf 1297089471455674392) (lf 100063074762776) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 15369609413) (lf 8043735281518988918842) (lf 15369609413) (lf 15369609413)) (node (lf 128108474425509) (lf 828747003898052630) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1138699) (lf 3375481) (lf 1138699) (lf 1138699)) (node (lf 6862972516324592599178) (lf 8486322014807327686684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 1117015860944044118) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194661) (lf 1044936278955327514) (lf 7584194661) (lf 7584194661))) (node (node (lf 5570256915) (lf 12483387450) (lf 5570256915) (lf 5570256915)) (node (lf 12550856883) (lf 116560715481146) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 828747002958528520) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 8560199070791429079082) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194820755) (lf 102262098051083) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124061) (lf 9150503889449974857772) (lf 4094124061) (lf 4094124061)) (node (lf 14832803997) (lf 828752500785184780) (lf 14832803997) (lf 14832803997)) (lf 3293463))) (node (node (node (lf 1204359) (lf 3375445) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 1035940071326973976) (lf 15235063971) (lf 15235063971)) (node (lf 12027736550504854511622) (lf 1008908578629353530) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 108203214782563847118798886) (lf 7453232285785140805654) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390292621) (lf 8486421093999130017820) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898132620) (lf 1117015860944175200) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 999900283084193824) (lf 7584211023) (lf 7584211023))) (node (node (lf 10182728842672787832836) (lf 15033171975) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 14227783764) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 891813890416492552) (lf 14295802005) (lf 14295802005)) (node (lf 1941725) (lf 882809992917844030) (lf 1941725) (lf 1941725))) (node (node (lf 51129505521677) (lf 119855827861590) (lf 51129505521677) (lf 51129505521677)) (node (lf 105015911309487) (lf 1026915280557473836) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195727) (lf 7453340366678639755276) (lf 123710025195727) (lf 123710025195727)) (lf 3277089))) (node (node (node (lf 2483134469) (lf 3375457) (lf 2483134469) (lf 2483134469)) (node (lf 11611185285) (lf 1117012562409111576) (lf 11611185285) (lf 11611185285)) (node (lf 1712325) (lf 8486484170782192386124) (lf 1712325) (lf 1712325)) (node (lf 9076870068535266394310) (lf 8191210135125922136086) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 647215) (lf 102263909990424) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 8412697168098940895260) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 909818392046288934) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992464) (lf 7453367401470543560740) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 84022336846697872777953286) (lf 16643981323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 14630649946) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625000986) (lf 6051198665889813790732) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3318163) (lf 1044943977549987910) (lf 3318163) (lf 3318163))) (node (node (lf 990879889489084556) (lf 136348770959472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 140750240481440) (lf 8265096208204882935862) (lf 140750240481440) (lf 140750240481440)) (node (lf 15101321425) (lf 7010456383720266088468) (lf 15101321425) (lf 15101321425)) (lf 3309867))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 125354795368476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 8486484175180238897236) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16712016101) (lf 6493992588950267789338) (lf 16712016101) (lf 16712016101))) (node (node (lf 7600842271574581133446) (lf 918820095219302428) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 123156845821996) (lf 16040452263) (lf 16040452263)) (node (lf 1513271052884099148) (lf 6493920521460625080328) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 94565516541963) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 8264961094718503436332) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 7453160222693544607756) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 7674755370644922777670) (lf 3260685) (lf 3260685))) (node (node (lf 12819112095) (lf 15033171992) (lf 12819112095) (lf 12819112095)) (node (lf 8338874188302428700867) (lf 1008906379606097974) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 7453277320681902964756) (lf 15504023779) (lf 15504023779)) (lf 3309885)))) (node (node (node (node (lf 286731) (lf 3244363) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 102260353220632) (lf 10805813393) (lf 10805813393)) (node (lf 15369543813) (lf 954865383100809274) (lf 15369543813) (lf 15369543813)) (node (lf 130307497435301) (lf 6051252714582900473878) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 614411) (lf 3473785) (lf 614411) (lf 614411)) (node (lf 26941055131661) (lf 7822257242551085383708) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082829) (lf 136347495825494) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315693613) (lf 7674755346455666966554) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161191059) (lf 13691347020) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 828750301493461000) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 936849889374634032) (lf 2039929) (lf 2039929))) (node (node (lf 8043492070650799079562) (lf 1008918476045942860) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34638576148527) (lf 9150539918246993887276) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332690034775) (lf 7453232280287582666764) (lf 53332690034775) (lf 53332690034775)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3490133) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 116555749425176) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 1116994970223247418) (lf 15503843527) (lf 15503843527)) (node (lf 131407277777095) (lf 828759098526138390) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95118293049477) (lf 3506559) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 8043735265026314502172) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 666609718516678668) (lf 5436465227) (lf 5436465227)) (node (lf 13503521126143398363182) (lf 7453376406470775062560) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14295408787) (lf 15301927012) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 126458065109076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12618104422856248672326) (lf 1044936277747367944) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 210014640652350) (lf 999903583229689918) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 85837127663780156267462668) (lf 1026940571136852058) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819308705) (lf 7527109351664846848054) (lf 12819308705) (lf 12819308705)) (node (lf 1008928926708908190) (lf 8560199054298754662412) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227941))) (node (node (node (lf 4630814725) (lf 3514795) (lf 4630814725) (lf 4630814725)) (node (lf 56628540137507) (lf 125351842578456) (lf 56628540137507) (lf 56628540137507)) (node (lf 1613961) (lf 8486511192379956658252) (lf 1613961) (lf 1613961)) (node (lf 9076870068535266164902) (lf 7674755344256643710998) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1302673) (lf 5771558919) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 8412724189696705167388) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 909831586185822270) (lf 14966972619) (lf 14966972619)) (node (lf 958547) (lf 7453277330577507614758) (lf 958547) (lf 958547))) (node (node (lf 100615985488019) (lf 918828887084204043) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651925158) (lf 15033303136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610379350171) (lf 828743704692031500) (lf 122610379350171) (lf 122610379350171)) (node (lf 3514795) (lf 1071967774337515594) (lf 3514795) (lf 3514795))) (node (node (lf 2214846491) (lf 918820090991050776) (lf 2214846491) (lf 2214846491)) (node (lf 5033730115) (lf 9150539923744552026166) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 828750302298767380) (lf 123710025113761) (lf 123710025113761)) (lf 3211569))) (node (node (node (lf 581639) (lf 3375473) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 7527046286976412385308) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 1008922872280514644) (lf 13758980291) (lf 13758980291)) (node (lf 16040960171) (lf 7453232287984164061210) (lf 16040960171) (lf 16040960171))) (node (node (lf 14026940557) (lf 1026906486276390940) (lf 14026940557) (lf 14026940557)) (node (lf 1369155862660497452) (lf 136350985551916) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 15101206733) (lf 8191020976244990836744) (lf 15101206733) (lf 15101206733)) (node (lf 958549) (lf 8560289140584953397286) (lf 958549) (lf 958549))) (node (node (lf 32437673615379) (lf 954863185889493046) (lf 32437673615379) (lf 32437673615379)) (node (lf 11584825526706189451290) (lf 7822257251347178405932) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510321693) (lf 6051225687487578062860) (lf 6510321693) (lf 6510321693)) (node (lf 3211535) (lf 8781587036667273412678) (lf 3211535) (lf 3211535))) (node (node (lf 14966579355) (lf 16643981336) (lf 14966579355) (lf 14966579355)) (node (lf 55531042021443) (lf 9150611981338590085174) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892579) (lf 1044936278552674324) (lf 1892579) (lf 1892579)) (lf 3309887)))) (node (node (node (node (lf 548899) (lf 3457357) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1035930175722176536) (lf 1335331) (lf 1335331)) (node (lf 125908377182341) (lf 1026922976333447226) (lf 125908377182341) (lf 125908377182341)) (node (lf 1062975421309026468) (lf 7231844335302459260950) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1663115) (lf 3219847) (lf 1663115) (lf 1663115)) (node (lf 59926403964941) (lf 8486340029205837201436) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724033677) (lf 9150593986731289870426) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941677) (lf 828753601639006240) (lf 1941677) (lf 1941677))) (node (node (lf 12013756563) (lf 14228217940) (lf 12013756563) (lf 12013756563)) (node (lf 12416491669) (lf 116561923440716) (lf 12416491669) (lf 12416491669)) (node (lf 12544308438262509879364) (lf 8191075019440519381000) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712016057) (lf 7453340386469849055280) (lf 16712016057) (lf 16712016057))) (node (node (lf 1286173) (lf 1117004867103031372) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 94565516886060) (lf 4228309039) (lf 4228309039)) (node (lf 6510338135) (lf 7453277316283856453644) (lf 6510338135) (lf 6510338135)) (lf 3293467))) (node (node (node (lf 1597603) (lf 3490135) (lf 1597603) (lf 1597603)) (node (lf 55528357404707) (lf 125351037157400) (lf 55528357404707) (lf 55528357404707)) (node (lf 15637995717) (lf 8486457149184428113996) (lf 15637995717) (lf 15637995717)) (node (lf 128108608413863) (lf 882806692101259286) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 6346382602072256233604) (lf 85771235328024) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 792728653582860428) (lf 954848890426392604) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5302214727) (lf 765696606900404250) (lf 5302214727) (lf 5302214727)) (node (lf 62129856946281) (lf 7453232293481722200100) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 15435874315) (lf 14295408773) (lf 14295408773)) (node (lf 105015777091735) (lf 15033172054) (lf 105015777091735) (lf 105015777091735)) (node (lf 2040021) (lf 7674728314962298044424) (lf 2040021) (lf 2040021)) (node (lf 2105569) (lf 909834889216999492) (lf 2105569) (lf 2105569))) (node (node (lf 121506840682651) (lf 1026943869671735392) (lf 121506840682651) (lf 121506840682651)) (node (lf 17248542881) (lf 9150422830154240180278) (lf 17248542881) (lf 17248542881)) (node (lf 53332689952801) (lf 6493929535256949604372) (lf 53332689952801) (lf 53332689952801)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3424613) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912192639614982) (lf 94568469331996) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15638077577) (lf 1026932872743518284) (lf 15638077577) (lf 15638077577)) (node (lf 66527500755045) (lf 8191291199919214952470) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433739) (lf 7516389387) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 1026906484464451612) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 999907976779907142) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059))) (node (node (lf 100066162565254) (lf 94563771711499) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653868811560468630) (lf 136354743648356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 999920078253867210) (lf 7453151215494289850380) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 1044957171689521246) (lf 3211529) (lf 3211529))) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 1116992771199778870) (lf 13624713411) (lf 13624713411)) (node (lf 15101206689) (lf 7674566191972782178324) (lf 15101206689) (lf 15101206689)) (lf 3408183))) (node (node (node (lf 1630343) (lf 3482023) (lf 1630343) (lf 1630343)) (node (lf 10994520702001000833034) (lf 8412490002516081475612) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 14698504387) (lf 1035944470044786772) (lf 14698504387) (lf 14698504387)) (node (lf 16040681643) (lf 7453250302382673575962) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879587985) (lf 11543085063) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 12214517814) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 6493929528659879837704) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 999900283755282474) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897477251082) (lf 1008906381418037302) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911211163) (lf 8412553061706957799468) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 828747003226963980) (lf 15101305051) (lf 15101305051)) (node (lf 3326223) (lf 8781695136252470034526) (lf 3326223) (lf 3326223))) (node (node (lf 8191210140627843104918) (lf 1008900880973791256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11953940565911115702276) (lf 918836584336949306) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1859747) (lf 7674728321559367811092) (lf 1859747) (lf 1859747)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 112155958018072) (lf 6644129827) (lf 6644129827)) (node (lf 56630151012419) (lf 8412697184591615311930) (lf 56630151012419) (lf 56630151012419)) (node (lf 61029942616103) (lf 8560009908611962896406) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 59926672416781) (lf 918820091662532636) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 1035947768579670106) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 7453277327278972731424) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074131) (lf 14630469639) (lf 46730922074131) (lf 46730922074131)) (node (lf 11946721428) (lf 125358016593996) (lf 11946721428) (lf 11946721428)) (node (lf 12544308438262509764628) (lf 7453232278088559411208) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 761917) (lf 7674755358550294872112) (lf 761917) (lf 761917))) (node (node (lf 15944730714125) (lf 1026937272601968724) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819325103) (lf 8412724198492798189612) (lf 12819325103) (lf 12819325103)) (node (lf 52232909938767) (lf 999900281742016524) (lf 52232909938767) (lf 52232909938767)) (lf 3522845))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 1315106069256880132) (lf 1008926169741606936) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14027382921) (lf 112157702930508) (lf 14027382921) (lf 14027382921)) (node (lf 135805726941383) (lf 999900282413105174) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046286980775231620) (lf 1138712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1062946280693858444) (lf 1026906483659030556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 936836691275677728) (lf 7449731143) (lf 7449731143)) (node (lf 62129856716849) (lf 855785095276511268) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 30238650343447) (lf 917515) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841255) (lf 16643981398) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 8781559980984648679432) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227907) (lf 1071964475802632260) (lf 3227907) (lf 3227907))) (node (node (lf 121506840682637) (lf 125351842578443) (lf 121506840682637) (lf 121506840682637)) (node (lf 17248428193) (lf 8486421108292781178934) (lf 17248428193) (lf 17248428193)) (node (lf 12986944728738600452128) (lf 8191029990041315360788) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162411))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (node (lf 127005338427555) (lf 116558702215196) (lf 127005338427555) (lf 127005338427555)) (node (lf 50032947060803) (lf 1026937269984608340) (lf 50032947060803) (lf 50032947060803)) (node (lf 1621361844068098150) (lf 7010483408616565243930) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 1695879) (lf 10469212171) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 112161729380396) (lf 11745452199) (lf 11745452199)) (node (lf 62127843434573) (lf 5460866824533992112136) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1008900880973791243) (lf 18143619768329) (lf 18143619768329)) (node (lf 2039993) (lf 7527091331768779194412) (lf 2039993) (lf 2039993)) (node (lf 999919527894007962) (lf 8781316788803793485836) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7453376422963449479230) (lf 3326217) (lf 3326217))) (node (node (lf 6375596055) (lf 13690830872) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 981884781841825846) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 828753600833699860) (lf 6913040483) (lf 6913040483)) (lf 3391803))) (node (node (node (lf 145136138895364) (lf 3473779) (lf 145136138895364) (lf 145136138895364)) (node (lf 11611234467) (lf 7822239228152575868956) (lf 11611234467) (lf 11611234467)) (node (lf 44535388921869) (lf 1117012562409111638) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857723052202) (lf 882806692369694746) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1204243) (lf 12214255627) (lf 1204243) (lf 1204243)) (node (lf 1499315) (lf 126456051843126) (lf 1499315) (lf 1499315)) (node (lf 6107619411) (lf 7453160220494521352200) (lf 6107619411) (lf 6107619411)) (node (lf 974903) (lf 7453367404769078444074) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 100063074762763) (lf 120407194837147) (lf 120407194837147)) (node (lf 104466155389082) (lf 8043699245025388494892) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101305045) (lf 828750301761896460) (lf 15101305045) (lf 15101305045)) (lf 3162391)) (node (node (lf 53328528777241) (lf 1116987273641295896) (lf 53328528777241) (lf 53328528777241)) (node (lf 117111747289283) (lf 8486421110491804434490) (lf 117111747289283) (lf 117111747289283)) (node (lf 107598678076773038304280612) (lf 8781559987581718446100) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162439))))) (node (node (node (node (node (lf 286725) (lf 3342663) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 1116992771199516696) (lf 10805829789) (lf 10805829789)) (node (lf 13758931077) (lf 8265096210403906191418) (lf 13758931077) (lf 13758931077)) (node (lf 130307497681061) (lf 7010456384819777716246) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 106507) (lf 3408249) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 819740901605031964) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 125351842578518) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584194637) (lf 7453340374375221149722) (lf 7584194637) (lf 7584194637))) (node (node (lf 10134659219) (lf 13690830855) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 12482953274) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 7453178234893030866952) (lf 14295916739) (lf 14295916739)) (node (lf 16712130743) (lf 8781559999676346351658) (lf 16712130743) (lf 16712130743))) (node (node (lf 120409073901723) (lf 1116994970222804999) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094009373) (lf 8043735273822407524396) (lf 4094009373) (lf 4094009373)) (node (lf 14832738461) (lf 7010501415318493364236) (lf 14832738461) (lf 14832738461)) (lf 3326231))) (node (node (node (lf 1335431) (lf 3391829) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 112157702848536) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 9150593969139103825978) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777123) (lf 828755799991205910) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 95118293082253) (lf 3383707) (lf 95118293082253) (lf 95118293082253)) (node (lf 130304007577771) (lf 918820093407363100) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707854107422429315212) (lf 1117018059967430756) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584210991) (lf 1044936279357980704) (lf 7584210991) (lf 7584210991))) (node (node (lf 83418980732527781374738436) (lf 15033491552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 65425170161687) (lf 119860995244116) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 909828288926007304) (lf 121510330671253) (lf 121510330671253)) (node (lf 17181802716) (lf 891817192172601406) (lf 17181802716) (lf 17181802716))) (node (node (lf 33537050976269) (lf 126452897726550) (lf 33537050976269) (lf 33537050976269)) (node (lf 105015911309471) (lf 9150611975841031946284) (lf 105015911309471) (lf 105015911309471)) (node (lf 123160269373646) (lf 7453367388276404027404) (lf 123160269373646) (lf 123160269373646)) (lf 3293473))) (node (node (node (lf 4630618117) (lf 3408225) (lf 4630618117) (lf 4630618117)) (node (lf 15369347237) (lf 1026943867054456856) (lf 15369347237) (lf 15369347237)) (node (lf 15638077637) (lf 981896876469731404) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266394278) (lf 7453367393773962166294) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593105864873558022) (lf 112155286503435) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 7449485359) (lf 8486484144393913319452) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 909820591069544490) (lf 14966989007) (lf 14966989007)) (node (lf 13577312605488510992432) (lf 828755801064947750) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 84023517438318590189256710) (lf 16644137080) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 136354072559706) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955624935450) (lf 6124985642184786214924) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 10469212184) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140749837828256) (lf 8412670160794827784246) (lf 140749837828256) (lf 140749837828256)) (node (lf 17248821471) (lf 7453178241490100633620) (lf 17248821471) (lf 17248821471)) (lf 3391789))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 10469900316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 981901274516242516) (lf 120410416455883) (lf 120410416455883)) (node (lf 136355080093924) (lf 7453223280784909303834) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 9731940489) (lf 954848892238331932) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 1513271053890756686) (lf 828743704423596040) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 135255098540210) (lf 7674755353052736733222) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 32437673631771) (lf 94567329038380) (lf 32437673631771) (lf 32437673631771)) (node (lf 32439015923739) (lf 8412535047308448284716) (lf 32439015923739) (lf 32439015923739)) (node (lf 6241869853) (lf 7674521151578461880332) (lf 6241869853) (lf 6241869853)) (node (lf 3293453) (lf 8191264204709729747014) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 15301640216) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 9150593966940080570422) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 855785094202769428) (lf 1876195) (lf 1876195)) (lf 3211583)))) (node (node (node (node (lf 548875) (lf 3342667) (lf 548875) (lf 548875)) (node (lf 123705863938193) (lf 981886979388424216) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 9150539925943575281722) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062977070778040516) (lf 6125039690877872898070) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 1155211) (lf 3506553) (lf 1155211) (lf 1155211)) (node (lf 59926672416811) (lf 837755298369716252) (lf 59926672416811) (lf 59926672416811)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315497005) (lf 8191264180520473935898) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403111059) (lf 14227767303) (lf 10403111059) (lf 10403111059)) (node (lf 12416606373) (lf 126456320278586) (lf 12416606373) (lf 12416606373)) (node (lf 981901281160872082) (lf 7231844327605877866504) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988264583272) (lf 999900284157935664) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618172539944263818) (lf 1026932874555457612) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576148511) (lf 981879282807259180) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332690034767) (lf 828755799320117260) (lf 53332690034767) (lf 53332690034767)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 1117009263874179096) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177349128326) (lf 8043735291414593568844) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777063) (lf 7453277321781414592534) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 112710479093893) (lf 3539327) (lf 112710479093893) (lf 112710479093893)) (node (lf 130304007577765) (lf 8265096193911231774748) (lf 130304007577765) (lf 130304007577765)) (node (lf 5436465223) (lf 999876090942701580) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 8191264183819008819232) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 15301640203) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091763) (lf 14227996756) (lf 105015777091763) (lf 105015777091763)) (node (lf 12618104422856248672278) (lf 1071957875511640072) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 210014640521278) (lf 1044939579503476798) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 85837127663781805736230924) (lf 119854284357643) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248542905) (lf 7822257256844736544822) (lf 17248542905) (lf 17248542905)) (node (lf 123160269275294) (lf 8781559983183671934988) (lf 123160269275294) (lf 123160269275294)) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3539297) (lf 9463472261) (lf 9463472261)) (node (lf 56628540203047) (lf 1117018059967332376) (lf 56628540203047) (lf 56628540203047)) (node (lf 15637979273) (lf 1008918474234003532) (lf 15637979273) (lf 15637979273)) (node (lf 9076870067985174806694) (lf 8191264178321450680342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433745) (lf 5771558923) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 8486511165991677591580) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 936853183950094398) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 918828891312324652) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 136354475212896) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 7010429357724455305228) (lf 122610245066955) (lf 122610245066955)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567))) (node (node (lf 2214846487) (lf 954848888546885656) (lf 2214846487) (lf 2214846487)) (node (lf 5033746499) (lf 1026920777310191670) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 7010483405318030360596) (lf 15101305041) (lf 15101305041)) (lf 3244337))) (node (node (node (lf 1122439) (lf 3408241) (lf 1122439) (lf 1122439)) (node (lf 32438613270563) (lf 7822194192156302082076) (lf 32438613270563) (lf 32438613270563)) (node (lf 14698520779) (lf 9150593983432754987092) (lf 14698520779) (lf 14698520779)) (node (lf 15906463915) (lf 6494019610548032061466) (lf 15906463915) (lf 15906463915))) (node (node (lf 10805715081) (lf 85769423388683) (lf 10805715081) (lf 10805715081)) (node (lf 1369155862660497452) (lf 102266795671606) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14027432081) (lf 8559955857719852957704) (lf 14027432081) (lf 14027432081)) (node (lf 2023543) (lf 8781650069469870669862) (lf 2023543) (lf 2023543))) (node (node (lf 50031738740763) (lf 100064618528822) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834533905444192282) (lf 837764094462738476) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241820749) (lf 6125012663782550487052) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 8560289158177139441734) (lf 3244303) (lf 3244303))) (node (node (lf 12819095703) (lf 918828887084204056) (lf 12819095703) (lf 12819095703)) (node (lf 55531042086981) (lf 1035927977370370102) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007363) (lf 1071957876316946452) (lf 15504007363) (lf 15504007363)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 102262098051096) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 102262098280506) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070777794724) (lf 7453205264187376533526) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 1155085) (lf 3375485) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 837755300114546716) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 8486529214475047567450) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 7453232291282698944544) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 1106006) (lf 14161240211) (lf 14161240211)) (node (lf 12349489316) (lf 13690912844) (lf 12349489316) (lf 12349489316)) (node (lf 12544308438262509879316) (lf 8560009900915381501960) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1153058410315186360) (lf 7453367408067613327408) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 18143888236565) (lf 116557561380948) (lf 18143888236565) (lf 18143888236565)) (node (lf 4228309023) (lf 1116987273641639980) (lf 4228309023) (lf 4228309023)) (node (lf 53332690001951) (lf 882806691430170636) (lf 53332690001951) (lf 53332690001951)) (lf 3326235))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 55528357404677) (lf 126450683002904) (lf 55528357404677) (lf 55528357404677)) (node (lf 13356277897) (lf 954875278705459276) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526599) (lf 891813891356016662) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 196615) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1062946280693907620) (lf 9150539909450900865052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6375989323) (lf 909811794976522266) (lf 6375989323) (lf 6375989323)) (node (lf 62129856946257) (lf 7453250307880231714852) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954848892909928580) (lf 15436177510) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505339063) (lf 15301640278) (lf 135802505339063) (lf 135802505339063)) (node (lf 2040033) (lf 7453376393276635529224) (lf 2040033) (lf 2040033)) (node (lf 3162371) (lf 936856486981271620) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416589985) (lf 7822338321638029361206) (lf 12416589985) (lf 12416589985)) (node (lf 53332555735073) (lf 828744804740546580) (lf 53332555735073) (lf 53332555735073)) (lf 3260711))) (node (node (node (lf 10000375941) (lf 3506533) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912193109417990) (lf 100066027552796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1908873) (lf 9150611993433217990732) (lf 1908873) (lf 1908873)) (node (lf 66528037642343) (lf 6125039693076896153626) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695883) (lf 9329049624) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 9150611967044938924060) (lf 11879702695) (lf 11879702695)) (node (lf 8781650092566125297862) (lf 936859781019861066) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 679987) (lf 936849888703545382) (lf 679987) (lf 679987))) (node (node (lf 819742003734659206) (lf 94567328825388) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515703) (lf 15435956326) (lf 1515703) (lf 1515703)) (node (lf 999920078253867162) (lf 7674512144379207122956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 1071978769453793374) (lf 3227913) (lf 3227913))) (node (node (lf 4228112411) (lf 11543085080) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 8265123229802647207990) (lf 14161584323) (lf 14161584323)) (node (lf 17248821409) (lf 8191075026037589147668) (lf 17248821409) (lf 17248821409)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3506545) (lf 1122313) (lf 1122313)) (node (lf 10994520700901422022666) (lf 774704905331245084) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8043708269824413548682) (lf 1026940568519524438) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15235375275) (lf 828759098794573850) (lf 15235375275) (lf 15235375275))) (node (node (lf 14027071633) (lf 11543830572) (lf 14027071633) (lf 14027071633)) (node (lf 97318457409680) (lf 119858981978166) (lf 97318457409680) (lf 97318457409680)) (node (lf 5839167571) (lf 828744803935240200) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 1044936280029069354) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 1026920779927552054) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 102816351084699) (lf 837764096207568940) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832853205) (lf 7010456379322219577356) (lf 14832853205) (lf 14832853205)) (lf 3195157)) (node (node (lf 1318945) (lf 1026915279751708696) (lf 1318945) (lf 1318945)) (node (lf 13758931139) (lf 8043699252721969889338) (lf 13758931139) (lf 13758931139)) (node (lf 1876069) (lf 7674755343157132083220) (lf 1876069) (lf 1876069)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3260753) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 981896874993221656) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 981886980865081402) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273252903) (lf 828752501456273430) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538124849165) (lf 8043699236229295472668) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132676) (lf 1026943867859796064) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584211047) (lf 8191147090228696973344) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190509587) (lf 14630838362) (lf 46731190509587) (lf 46731190509587)) (node (lf 12349374612) (lf 126457528238156) (lf 12349374612) (lf 12349374612)) (node (lf 14295916741) (lf 7453250292487068925960) (lf 14295916741) (lf 14295916741)) (node (lf 1711431637323710524) (lf 8781560002974881234992) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 18143888187405) (lf 1035944471588290644) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819325087) (lf 8486511174787770613804) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 1044936278015803404) (lf 6376087639) (lf 6376087639)) (lf 3178785))) (node (node (node (lf 2483101701) (lf 3244383) (lf 2483101701) (lf 2483101701)) (node (lf 1315106069726666756) (lf 1026940568519524376) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1908935) (lf 1117004865827684428) (lf 1908935) (lf 1908935)) (node (lf 135805726941351) (lf 1044936278686892054) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253963) (lf 94567328481304) (lf 253963) (lf 253963)) (node (lf 1433647) (lf 1035913683047989276) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 999887086058979360) (lf 7449862223) (lf 7449862223)) (node (lf 62129722695761) (lf 909828290805055524) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 47830836387863) (lf 1138800) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642841239) (lf 123159932829786) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232909840411) (lf 5534689831825006821388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 909835988728627270) (lf 3252619) (lf 3252619))) (node (node (lf 121506572181645) (lf 1117018061242564708) (lf 121506572181645) (lf 121506572181645)) (node (lf 104465954111648) (lf 918834387058524214) (lf 104465954111648) (lf 104465954111648)) (node (lf 1585320401323032608) (lf 8559964871516177481748) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3195179))) (node (node (node (lf 13221666949) (lf 3309929) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298467) (lf 10469687324) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 116555749441620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835916005) (lf 7453205266386399789082) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433759) (lf 10470121500) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 116559775957036) (lf 12819226795) (lf 12819226795)) (node (lf 62128917192783) (lf 7231754255613330292744) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023603) (lf 7453340380972290916390) (lf 2023603) (lf 2023603))) (node (node (lf 18143619751945) (lf 1008900883859898412) (lf 18143619751945) (lf 18143619751945)) (node (lf 1531963) (lf 7822239236948668891180) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 5682272791614206427148) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7674755366246876266558) (lf 3178765) (lf 3178765))) (node (node (lf 6375858207) (lf 14227767320) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 9150566945342316298294) (lf 15235342531) (lf 15235342531)) (node (lf 6778806339) (lf 7453232284685629177876) (lf 6778806339) (lf 6778806339)) (lf 3440955))) (node (node (node (lf 145137145552902) (lf 3506547) (lf 145137145552902) (lf 145137145552902)) (node (lf 12550774955) (lf 8043600157037493141532) (lf 12550774955) (lf 12550774955)) (node (lf 42336231399437) (lf 1026943867054456918) (lf 42336231399437) (lf 42336231399437)) (node (lf 129757540335786) (lf 909828290133966874) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1543675923) (lf 12214951990) (lf 1543675923) (lf 1543675923)) (node (lf 1532083) (lf 12214730806) (lf 1532083) (lf 1532083)) (node (lf 5839151171) (lf 7674521149379438624776) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 7453376411968333201450) (lf 7986798679) (lf 7986798679))) (node (node (lf 102814874558611) (lf 918836587893719098) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816283967642) (lf 8265060173910305767468) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101305037) (lf 7010483400919983849484) (lf 15101305037) (lf 15101305037)) (lf 3211543)) (node (node (lf 1297054836638056472) (lf 918834384642424856) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 125907840311491) (lf 918836586081779770) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678058756990325784612) (lf 5903651740395191353366) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3211591))))) (node (node (node (node (node (lf 548869) (lf 3162443) (lf 548869) (lf 548869)) (node (lf 123705863954589) (lf 918836583665713176) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369674949) (lf 8412670162993851039802) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 7453178242589612261398) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 221195) (lf 3424633) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 9150404801462079504412) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 1117018059967332438) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194605) (lf 8191210137324945391642) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403094675) (lf 13691314252) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (node (lf 16577781943) (lf 891813893100847152) (lf 16577781943) (lf 16577781943))) (node (node (lf 120409073868947) (lf 954875280517398604) (lf 120409073868947) (lf 120409073868947)) (node (lf 1423171021246398492) (lf 8265096202707324796972) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 8265136760400524181660) (lf 7453223273088327909388) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3490073))) (node (node (node (lf 1597575) (lf 3424597) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1117004865827602456) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 1026922977138868282) (lf 13893165251) (lf 13893165251)) (node (lf 128108608643271) (lf 7453250300183650320406) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 112710479126669) (lf 3408255) (lf 112710479126669) (lf 112710479126669)) (node (lf 95119232770189) (lf 9150503880653881835548) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 909801899371872264) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 1071957877122252832) (lf 7449927759) (lf 7449927759))) (node (node (lf 10537312403) (lf 15033171979) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578662) (lf 123159530176596) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 990909030104334484) (lf 936849886690279432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7449862207) (lf 909831590682116158) (lf 7449862207) (lf 7449862207))) (node (node (lf 85837127663781805736280084) (lf 7516897291) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 860289795624386718) (lf 1035922479812231212) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1008928926708908190) (lf 7453376395475658784780) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3326241))) (node (node (node (lf 2483200005) (lf 3440993) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 123152819290136) (lf 15369281669) (lf 15369281669)) (node (lf 14027366537) (lf 9150566957436944203852) (lf 14027366537) (lf 14027366537)) (node (lf 8781695141208057757862) (lf 7674728322658879438870) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187979) (lf 116553869885451) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 981870488190664732) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 999895882152001584) (lf 16040730831) (lf 16040730831)) (node (lf 13577312604388730732592) (lf 7453250308979743342630) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84023517546408279848181766) (lf 819749693805658123) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135801968320663) (lf 125359358771296) (lf 135801968320663) (lf 135801968320663)) (node (lf 12765561280206010400794) (lf 6272559594774731063308) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3449251) (lf 936859785516154954) (lf 3449251) (lf 3449251))) (node (node (lf 990879889489035404) (lf 774704900767711256) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1597507) (lf 8486457137089800208438) (lf 1597507) (lf 1597507)) (node (lf 15101321377) (lf 6272613642368306118676) (lf 15101321377) (lf 15101321377)) (lf 3457325))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 136349911810076) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893214411) (lf 9150566961834990714964) (lf 13893214411) (lf 13893214411)) (node (lf 16040960227) (lf 6272640667264605274138) (lf 16040960227) (lf 16040960227))) (node (node (lf 10805715085) (lf 981870490002604060) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 126455380754476) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 7453151213295266594824) (lf 14027448525) (lf 14027448525)) (node (lf 991349) (lf 8191264187117543702566) (lf 991349) (lf 991349))) (node (node (lf 32437539397651) (lf 1116987274916986924) (lf 32437539397651) (lf 32437539397651)) (node (lf 11584834534455804051498) (lf 819749697698054188) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510321749) (lf 8191029985643268849676) (lf 6510321749) (lf 6510321749)) (node (lf 3326221) (lf 8781560015069509140550) (lf 3326221) (lf 3326221))) (node (node (lf 10671579287) (lf 15435874328) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 8486529194683838267446) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 909828289731313684) (lf 15369789635) (lf 15369789635)) (lf 3244351)))) (node (node (node (node (lf 286739) (lf 3375437) (lf 286739) (lf 286739)) (node (lf 15100813469) (lf 1008908577555300376) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289221) (lf 981886979388653626) (lf 117111747289221) (lf 117111747289221)) (node (lf 1062977070778040484) (lf 6493974572352735019030) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 1269899) (lf 3539321) (lf 1269899) (lf 1269899)) (node (lf 24741897609229) (lf 8043618171436002656284) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793849485) (lf 8486511200076538052698) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941733) (lf 8781559990880253329434) (lf 1941733) (lf 1941733))) (node (node (lf 12013723795) (lf 14228185172) (lf 12013723795) (lf 12013723795)) (node (lf 12416606357) (lf 12483166266) (lf 12416606357) (lf 12416606357)) (node (lf 1744981) (lf 7453205256490795139080) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 1044936280431722544) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 8043618171440365453450) (lf 112157702848523) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4228341815) (lf 1008900880974135340) (lf 4228341815) (lf 4228341815)) (node (lf 6510338139) (lf 7453250294686092181516) (lf 6510338139) (lf 6510338139)) (lf 3244315))) (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 8338730055520019054755) (lf 119852807929880) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382981) (lf 8265096220299510841420) (lf 14027382981) (lf 14027382981)) (node (lf 135805324288199) (lf 7674638250666331865110) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 112711552835717) (lf 1105931) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 909808496441638932) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 8781559994178788212768) (lf 16040911023) (lf 16040911023))) (node (node (lf 117108525670533) (lf 15301959780) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957927) (lf 136353669906516) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 7453340364479616499720) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018081) (lf 1071961177267748926) (lf 17249018081) (lf 17249018081))) (node (node (lf 88521223397525) (lf 119856096477274) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819243169) (lf 8264979114614571089974) (lf 12819243169) (lf 12819243169)) (node (lf 122610177917086) (lf 8560289126291302236172) (lf 122610177917086) (lf 122610177917086)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3375461) (lf 10000343173) (lf 10000343173)) (node (lf 10846928735012479320070) (lf 126451354222616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1908945) (lf 9150593979034708475980) (lf 1908945) (lf 1908945)) (node (lf 1908841) (lf 8560199059796312801302) (lf 1908841) (lf 1908841))) (node (node (lf 1695889) (lf 123151744958475) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1008892085954936860) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 909835984232333382) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931))) (node (node (lf 86871553228934) (lf 954857684640038923) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 126459138850916) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 7231790286609372577804) (lf 122610245066907) (lf 122610245066907)) (node (lf 3383707) (lf 1044949475108126800) (lf 3383707) (lf 3383707))) (node (node (lf 4228128799) (lf 1008892084880637976) (lf 4228128799) (lf 4228128799)) (node (lf 97322144410151951708749891) (lf 1035927976699150390) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15101304993) (lf 7231844334202947633172) (lf 15101304993) (lf 15101304993)) (lf 3309873))) (node (node (node (lf 1237127) (lf 3441009) (lf 1237127) (lf 1237127)) (node (lf 90067113590792198824411146) (lf 774704903586414620) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198019) (lf 1026937270790029396) (lf 13893198019) (lf 13893198019)) (node (lf 16040878283) (lf 828755800259641370) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456905) (lf 85771236016156) (lf 11879456905) (lf 11879456905)) (node (lf 167133284016174) (lf 112162400469046) (lf 167133284016174) (lf 167133284016174)) (node (lf 15101206673) (lf 5903633718300100444168) (lf 15101206673) (lf 15101206673)) (node (lf 991351) (lf 7453277332776530870314) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 100064886964278) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276715) (lf 8043618180232095678508) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 6272586616372495335436) (lf 6241820701) (lf 6241820701)) (node (lf 3260687) (lf 8781650087062056714310) (lf 3260687) (lf 3260687))) (node (node (lf 14966579351) (lf 94563771711512) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 1116992771199991862) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15504007331) (lf 7453340371076686266388) (lf 15504007331) (lf 15504007331)) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3178833) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 1116994970222805016) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1116994970223034426) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 7674566193072293806102) (lf 1892455) (lf 1892455))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9150422815860589019164) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 1026940569324912730) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 7453250305681208459296) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 704523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12349489300) (lf 119860458373196) (lf 12349489300) (lf 12349489300)) (node (lf 12544308434414017740820) (lf 7453223270889304653832) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893021) (lf 7453376415266868084784) (lf 893021) (lf 893021))) (node (node (lf 18143888236557) (lf 981901276328181844) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732412989545260630046) (lf 8265123224305089069100) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510338127) (lf 909828289194442764) (lf 6510338127) (lf 6510338127)) (lf 3391773))) (node (node (node (lf 1089541) (lf 3391835) (lf 1089541) (lf 1089541)) (node (lf 1315075282931302404) (lf 7516897304) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1712327) (lf 9150539935839179931724) (lf 1712327) (lf 1712327)) (node (lf 131407143526567) (lf 909828289865531414) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7527046280383705464964) (lf 1105944) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1062946280693907596) (lf 981870486714236956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731147) (lf 936833392740794394) (lf 7449731147) (lf 7449731147)) (node (lf 62129856913489) (lf 7010555471708161441828) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 917511) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 15435874390) (lf 101717107859607) (lf 101717107859607)) (node (lf 16644833492) (lf 7674755336560062316552) (lf 16644833492) (lf 16644833492)) (node (lf 3187075) (lf 999906881764573252) (lf 3187075) (lf 3187075))) (node (node (lf 88521223348365) (lf 123152819290123) (lf 88521223348365) (lf 88521223348365)) (node (lf 17248493745) (lf 8265060179407863906358) (lf 17248493745) (lf 17248493745)) (node (lf 1585320401457348688) (lf 7453160227091591118868) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3309863))) (node (node (node (lf 11074117765) (lf 3359079) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 102265050841116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476048404616) (lf 1035940071998275660) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 66528037642341) (lf 6272613645666841002010) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1302663) (lf 10469212167) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 100067101294636) (lf 12819243183) (lf 12819243183)) (node (lf 1712209) (lf 999910175803162698) (lf 1712209) (lf 1712209)) (node (lf 13651122103079349665842) (lf 999900283486847014) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 18143619768341) (lf 981879282806915083) (lf 18143619768341) (lf 18143619768341)) (node (lf 16711622839) (lf 136354877866086) (lf 16711622839) (lf 16711622839)) (node (lf 999920078253801626) (lf 8191020978444014092300) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 1071984267011932264) (lf 3260681) (lf 3260681))) (node (node (lf 6375596059) (lf 12214255640) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 8412697182392592056374) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005126304) (lf 8560009907512451268628) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3522871))) (node (node (node (lf 1188963496369373188) (lf 3359091) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10994520702000933650442) (lf 9150359765465805717532) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1679437) (lf 1035947767908483158) (lf 1679437) (lf 1679437)) (node (lf 130857723248842) (lf 7453277323980437848090) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 14027202705) (lf 11543863340) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 7231799291609604079624) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 1071957877793341482) (lf 974951) (lf 974951))) (node (node (lf 87421711769747) (lf 1035927978913873974) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155454634) (lf 9150422824656682041388) (lf 104466155454634) (lf 104466155454634)) (node (lf 14832853197) (lf 7453178237092054122508) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 53328528793629) (lf 1035922479140667416) (lf 53328528793629) (lf 53328528793629)) (node (lf 14295802051) (lf 8265060181606887161914) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 8191264177221939052564) (lf 57731139018789) (lf 57731139018789)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3293521) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 1008918473160097816) (lf 11476967587) (lf 11476967587)) (node (lf 12027664488512300269574) (lf 8412724206189379584058) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61029808136231) (lf 7453223278585886048278) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 9887797121271134789642) (lf 3506557) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 90673421238057828838834188) (lf 8265060165114212745244) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 9150612004428334268512) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897103) (lf 891813892027105312) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46731190542357) (lf 14630469643) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499191) (lf 13691125836) (lf 1499191) (lf 1499191)) (node (lf 14295916693) (lf 7453277314084833198088) (lf 14295916693) (lf 14295916693)) (node (lf 2105581) (lf 8191291214212866113584) (lf 2105581) (lf 2105581))) (node (node (lf 51129505521685) (lf 116555749425163) (lf 51129505521685) (lf 51129505521685)) (node (lf 12819292335) (lf 1008900882047959084) (lf 12819292335) (lf 12819292335)) (node (lf 6376087631) (lf 1071957875780075532) (lf 6376087631) (lf 6376087631)) (lf 3211553))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 1035947767908483096) (lf 11611185315) (lf 11611185315)) (node (lf 1630345) (lf 8265123241897275113548) (lf 1630345) (lf 1630345)) (node (lf 131407143297191) (lf 1071957876451164182) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 100059182202891) (lf 385055) (lf 385055)) (node (lf 3288719403) (lf 1116978477548617756) (lf 3288719403) (lf 3288719403)) (node (lf 100949364644900102929465414) (lf 909817292534661156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 1044936279626416164) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 47832447000599) (lf 16643981319) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 125358956118106) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033349713947) (lf 5682263784414951669772) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 936857586492899398) (lf 3260675) (lf 3260675))) (node (node (lf 720662262378037388) (lf 126453166243942) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 140750240546992) (lf 9150503894947532996662) (lf 140750240546992) (lf 140750240546992)) (node (lf 15101321437) (lf 6125012668180596998164) (lf 15101321437) (lf 15101321437)) (lf 3244331))) (node (node (node (lf 13221798021) (lf 3342697) (lf 13221798021) (lf 13221798021)) (node (lf 127005875364007) (lf 119857237147676) (lf 127005875364007) (lf 127005875364007)) (node (lf 12175202411205714526218) (lf 1117009263874195540) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15638257893) (lf 8191075029336124031002) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695903) (lf 774704907143184412) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 11543429164) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 7453115184498247565320) (lf 62128917192781) (lf 62128917192781)) (node (lf 1859795) (lf 7453367402570055188518) (lf 1859795) (lf 1859795))) (node (node (lf 1261025489527685140) (lf 1026915279751708683) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 34638710399003) (lf 819749695953223724) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321755) (lf 828744804203675660) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 8191264200311683235902) (lf 3195149) (lf 3195149))) (node (node (lf 10805829787) (lf 704536) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 8412724203990356328502) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 7453250299084138692628) (lf 6778806307) (lf 6778806307)) (lf 3506491))) (node (node (node (lf 9731907717) (lf 3539315) (lf 9731907717) (lf 9731907717)) (node (lf 12550791339) (lf 8264961085922410414108) (lf 12550791339) (lf 12550791339)) (node (lf 44535388872717) (lf 1035951066443415638) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857051963562) (lf 936849887898239002) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812111379) (lf 12483354682) (lf 1812111379) (lf 1812111379)) (node (lf 1466531) (lf 136351656640566) (lf 1466531) (lf 1466531)) (node (lf 5839151123) (lf 8191029983444245594120) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 7674755355251759988778) (lf 7986798647) (lf 7986798647))) (node (node (lf 120407060603027) (lf 1008908577555300359) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 8412634126500250615852) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101304989) (lf 7453205258689818394636) (lf 15101304989) (lf 15101304989)) (lf 3227927)) (node (node (lf 10625756950164884652056) (lf 981884780365135896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 125908377182403) (lf 9150503897146556252218) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076771388835266596) (lf 6125012669280108625942) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227975))))))
set_option maxRecDepth 524288 in
private def p38901 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf403b511f82b60b0481f511d80ca00fc03c511b8b66139281fc06520e620fc3db824f001e001481f507380ca1d643c19072a0c7418c12a47e990ca1fa288cc2ab05e9445e08081d301120d8c191816f21f2419c3c75047802a03148238738a22b041418b5113907e1f0a888c7270d89443e03781ef029d442e0ea808722151fde44087f6a21b041481748058fda2012885c39702de44263f59107907e1e4a82ed05d018944163b580c4a0930d8c062904902dd3ea60628fa909c1440e06284e51f533ea43b45101807601940ca80790eeb1dd409150ffa15e07f2829c21d20a543f6032809900f243ee8568760a1f304040a1426f86c609ba87bc55f09f6162c2a1501b80e2406a86ac6e721a91f6e44c87daa1eb01940e681fd028643ce83387a0a1e321943e050ef80da43b60279016a19b01b486650eb86aa0d32874c8210fda1d9a873c09921cb1f0c41f8764a1c7023407482ab21254386118831aa1bf20fc3a050dd85aa0982387c70f21b71c744428899112d436606580d720d91c4637387108e971d2c415501b85aa406a86bcfdf0b714356377870ea1a7229c41bc899106d221e4448886a1a31dc406250cf9066212c45547118e2213dc2b088850a2a209644c8824a19b03bc8364fd58f763f5417450cb8432423e8479028a193083c1e150c78df2164c39650c583d20e9a861c6531f35430617c838f06d142fe073905a8eeb1dd44498752a17b131c07150bb89a616aa3a2c0e50e89408e06580d1204540be03781ed205d42e618981c0a16f09c485ac0c5208e1ef2859c8910f7542c644087b2a15f1e84856c8810ea9427e034909ea15716c410050a981ca0202853c15b03f942962e385aaa147019c062906502911f6645287d8a143037c1d3506f8f7a41bc175509f807601da3afc8930ebd3e7e36b871d1f3e21da84ec7690f7603140b68276a137228c39650998dce403c451c71d1f3e228a84bcf87109d40d636b9035109d4256075909380ae02ca848c08900d2086483c908f84e242363d8908b91261ef2831d0630f65422610783c4a10f01a483c50858396065c062809b20bb1da4448875c8e8b023402680b28e87201406287450ee51cde3d787b70e6e1d0c3a8880320b9420e3b680c48e7b03143b4876d0e6e1cf43a887ff20bb417403d5081818a10843b6907f91021ffa83ec7af20f141ee26585aea0f308641285077879a14a4212507582024182839c0770006050a82fd05f018941c604c82e90ebe41be44987caa0db013c040506b812641a626080e2a0c34184062506791021dfa832c77f20c722043b650618ede3f2c0a1505f8ee20bb43e7c7430f9d41760038420a0b702340db9022a0b322443bd505780ce00f40ad905580ee409606290250ea1414e170807106620982828c8650f2140ee81d87aea09f074c0a1504d91221eba825c8930f191fee44887faa0931e34823c8930ed541163ce81fea08707f406290250f390636047818ca08304140a647818f0221943da503f828601dc81ec77b207722443a8503983fa048c3cf903791261dd281ac8a510ed3f9630e8fe4a0671d0c3db5031809a0202817c333029940b607482f4a0571edc06287430ee106460478190a05308641274191821a0642813c2e9018a1f24812c8910ed1408e02a80b2a0432ba432a8ae6a03f032c06683a6a03b01c4170901b843a0982438c07105c2087413147498e9221c280cc6ef0e563e24386501781da02027c5c08f03211f5e3778f8a8e9b1d343eb5015844e08a43724ff18b0a3fc23a5c74b111940462b581fb0b71402e37390112015404e05384a6834f05a40d35011871216243a7c8830e9e228c807c6ef0e59403617d8316a0171bbc38850099f7e00d2803c5b90dd613d442388270a29401610f80570491400e37d872c8fa322943e8500181c216b27ffc5b7104a22644224ffd8dce1c427fdc4f51fdd3fe609f8328904f222441347878e961e1a7fbc05b04911f7e41d884b0fbd3fd64118835914a20d23a3c7470faa0ca27f9c823105b22944164ff18416029c0e14fef8e023fb609f852c9fd70b741414fe98b021a54206849c9fcf1a442bb846d09393f9639486c3114622944354fe38e1a3f862db8fdf910e22244234fdd8dd613d428942218442087c1be4fdb80da03bc0404fd98e4215f410881e3077d17061ec85c09faf1ebc7eac8910f913f4e06580cf0b553f4626781ef0b4d3f3e06780df04213f364008fcb90ca1e027e4c6270c5e1b927e3c2fd06293f1606a80db00693f0e34186e90c023f0638e88531112226a7dfc22104461b927dec4d301c53eee085850c9f7315f42514fb783ca169a7dac0ed1f6701b40404fb1820a04d27d7c57d094d3eb634c87249f571fec7d4c891102d172616c86b08b83024c26484748b5317242e087248b4b16a406f85a49f4f07942e584c50b553e96123824100693e8e2c287249f431c7441a8f9f914a22527cec22505053e6e373870f0bf63e664428851913221423e3c71d0f8e21cc44e4f978d323e562be87249f271b8c36d81e703d20d327c8c63f1ef53e3e2af85429f1b13a427780e29f171c3c3958f8991063e1e45288a29f0b1b9c37987109f0704540c54f818dce3dfe37a87109efb141428380349ef7089416d82689ef3157c2c58f7789f615027bac6850ad21212386c6e70e19) (ReplayFast.packedGroup 6 0x1a40b8878f1fab22043aa807c864b086404382c101ce0c940ac8def1987416c14287919faa09c2192c10103a6086404382c1064a09c43df88810eaa427c8908def0b370c4c760432581ce021c0468285050e42fc7608def00ae427c0598751032622443c581708643021c8e1421b9f4e40a47658ec71a3639ac71182c301120d8c03281d5020242948d5832506421e440ba816f0a7215948498e9502b606640ca8ddd04363b9c2cd87bd11261e7c89182028b3702241618277042e14ee1898eb2843704040448cc30a76166c13b8273043644c2849c19301120b0c073877f2126432c77350938f7a224c3b591ca8eff0224046827704e6085c14290931d65166e3df87bd1102224c3bf876b0b3605123c8c10103aa0d8c04482c30f1e1e343c88881112621943bb879f0f8209dc1398005042e0a1475991091d2a056c0fe819506263772884c057011a039c85f80b31bba064c0ac8122a14b04040ea836301120b0c852817502de064c8558ee72212056c74a80e7219544260ea806506c60b0c87c877b11221d44032808920e620fc3e1917704ed42ae2ce859f2145429603280890f1e1e4444088650efe1f0487c827302b605641428e95217e3772814cfa7011a01a4166902923560c8c7038e2d1c4e021c0ea8363043209dc3df87bd0f862204449883f0f561ecc3b5879f0f961e4c12880c50c2e12a48848539236239348528e1505de0ba43518285050e394470f86b100ae033406e80b30b56064c85550a583ca4292884c08702ea000c07f8db70626387c1438236a0530b3403491091a0a39dc7398e07011208640ec911f205240fc72e87b302b222046e287bf217e0a141385109859a01a404391bf221145061898de2a21307541668eef1c4e347488f8e97207e039c77881591bbe06dc86591412375441e2e785d50e49432e0f285c704213e9e88491070a72432c8d78ecb1d8e346c7358d8b058602241b1806503aa00e414582730f7a1f0c449883f0ed61f2c3b280c522aa02640cb8e9523963b9c16182ed09b63e9c77251cb80ca0b0c8d8c59f018946be19191af1c0d432e88490cb2212441c04381d523623b2c7638d8b05860d8c1458273225b1ef444987e5225946c60ea808700d20b348d88d1f1dde38b46c983630432040401c82770f7e1ef444088930e761ecc3b5801504ae03148e4c3c70836185c25491c79e2e4716039842ca3630b340348087236246fe1b18219236709dc3df88810f6640a28d8c1d51c4e347488f8e9722830b340ea8087228246fc780459b8b3603128a0c2cd0b3e16748ad51099dba3c4c7428ef91a5e368c03482c1010e086401c828b04e245043df5107a366441c865ce6b1cee35dc7398069059a021414590caa20f46cc883808703aa46c40ea8087059a44247778e2d06c6086408091c382ea46de8788276a2130b340ea808722121f9c8db911f1d2e46ec8dfd1bf2383171c0f285aca37f01a425484cf09a6418c77e861f1e0946f67e785aca3772bd42ad85570a06173c1ad8536a21307540438d1d19f60d8c8968101221205d28dcc0cf0b5946de1668069010e389c6b1836320520a2c8468272a36b1a4c15b51b3a36639ac1918e06a367021c0ea91af23633b2c7638e231b160b0c1b18101051605d413990f1a1e21e428d7c087059a0c8c7168e271ac60d8c10c828b1faa09da883ce7d1e4e46ac8838ed28fd720fc3f547e7859a01a40ea912d0fce40a2883c2cd00d207540438ef11c6e0d8c080902902ea441c3db51ad8e420efa3f3c7b311021f9a8d5ced323530c8c71b51a78b262e32406c7ed10194696448878aa347021414b80430131437e00a90df0f6d468607e81570285467e04781eb230d467607982d505e9466e0f080e2a3330874124503181de40c285ad0b504ed465e06286bb0ed222448cac7c905dd464e2e982108edf1dbc0625191809a3ed28c7c04d00da42a28c6c0511f693f6e0288fdaa31701347ed511780d2445a8c4c0f70986038a8c3c0f7230b1314071513f802a44fc3b05183804a00740405135a0ba027280bc14d0036405a3bcc12310ca1de23b6c065018a01943b688810efe44d40a151818d76138a8bfc7fb0ea11d0e032808b0e8645328a7c065229d45f614282e8a2f70314404876aa1e743cc1015179879a118a8bbc00500ed418e83180c4a2eb0b1c814517381ee45ba8b8c7fd1013224c404516f81220b4c071516d80ca03143b488910ea201ec002902aa2d703cc1085065818a41940a247ff818a1da43b6889111021d443ff8079000e107a8b4c0c50ed21db444888810ea21ffc20f800700f5459e03882d501c5456e0ea808722b54596067916381c20bd28b0c5b109c9457e4538728a2bb0c8c81f515b82020c8c851515984ee003c0b751578bea09228aac0390139454e85687bea2a312cc39e514f85de3f5c814514d895601941e68420a297019421051498972187439e5143a28603128a3c81709c5451682e8098a2871db48a0d0ad00f51dce3b980c4a27f220439d513d850a0bd289dc06502b6051289cc0cb226f037417a5135863e0982881c5b3220544ce856881a8e7b019439e5131851a3e7a87ac15b21e944be3b480c4a05740ac1284879913221e436b512180ca4482896c363072d44ae85687cca253409403e51278b861692892c06500f9448e2d885a4a243)) (q (ReplayFast.packedGroup 6 0x1b5a39fc8770dad12fe40a84be879f1fc41e743878fc60e1a00ac73f00291ce639c80148e6b1cd400a407780ca01da3e5c36303aa0b241cb47c380ca072c0ae803b032a01da3dec06922e91ede0808067209d1ebe0e591088f2701c486e477b81223faa23ac09308e902ee04680ba816f023405b476b80e23e42130c07104c109a6038826884cb01c4132426380e2098a133c07104cd0a0e04882828e7702447ce415580de055205ac08d016902ce04680b28173023405c414f80de053a20dc08f1f05062e047818a8313023c0c4418f811e063a062c0711ef5020617290bc80fb01f40408edd1e263a1477c80690582021c10c90a91d52072c20d8da30516065c13887bd0f86224c41f876b0eca031404c8039008a1cec697441ba1523aa474287af1a5e053484a8dee82a30a1c76083131e4d05360e587ca810301f4040814d02a239dc7658eef1b26021c0ea82cd06c6086413b87c3107e1e4c3bd8f090f6e3a6c0cb9109202e378c14783131d71054616190a902a239ac6bb8e73010a0a2c10c902882a30b0c04381d50836054468e8d8f1d2e00e40cb87cb20e2377c14b8eb506263bc203bd0ff00ed0546161806f0432416c0a8515980d2448403b803922630c4c6c3441b810e0b0c7638d1b1d2a362c1b1819700720a2c20d512d807603fc3dd504199ce066c66f47b383c201bc820414d80fa1ecc73b8ecb1dde021c0ea8363059a086413b87c3107e1e4c0a68e9b221242546f15109810e03fc0ca816e829b01bc0f0814d003603ec84e47b3810201f43d98e731d8e34740ea90a91d2e1f2c84a8ddea1cf17c401a5095820a424e0378150a0f30c4c75a47cb82ba065487f909e8f771dd484f47b3810201f4873806f225a1ecc6828e5d0eaa44246e24769862639923aac1cf043201a404482c3011a057484f87510eaa224444087690f761e843e680c504e2080c0fe82ef050a0a1c26e81931cca425474547b380de1f2c88487b28f970b0c044821906c609dc3df88810eaa01a407f8fa1032a343c01d807a8f670b0c044821906c609dc3de88930f961dac3df88810f660754034806f018a41e417784a90c2e1a7c6fd86b1019a0374849814ca25b0b0c0378d1b1cd63a540ea836321f23774884c10502a143e60ae81950f1a07f2876c3b90e4a1a54124509d81ce02347d081932139439e03e90a983c2054e0378152a14b039c046909d816a02cc20c82109f2b1ccc7ca509381f6006c1b180890586023413b8fa10f7a064c44980b30f9645f2040c07d00de020473b8ecb1dde021c0ea8363059a086413b87c3107e1e4c3d78d930ef61edc74d81971f4203fc8498de28f6f01bc0f0814c8ef7021c07d810502de066c6f1408180fa0b0c3db80811ce6021c3bd8e970f5e363c0cb908fa11e00dc0288eb5052e41c2849d0d90299423e0348d8f1d2e1dc4739507d837e2712661c4af0972330a040c2c3011208643d780811aee0a2c814d02904e1416e07d81051f421e2e3c58197032a354a3c5cd7f03363742040c2c3011208641b182770f7a224c3e5876b0f7e22043d981d500d201bc128861720b60a2c1438d8705de0144062869d010212a43c58daca0b70b0c044836304ee40a63de88930f963f5280bc08906c609dc3e1883f0eca3e8400180989fab0b0c1744fa785160a1c6c34fa1811207541b191b702dd1ede1618ec71cd602240ea83630ef63a543d78d8b0516065c13987c3107e1d943c98fa08f1b02243d1879f10ca224c3e0878d22b11ebe026806f21511dee03781e1202d106e873827288331ccc7cb407d80fa106476e8f131d0a3be472080690582021c0e9821908363aa48c78da30516065c13887bd0f86224c41f876b0eca031404c80450e773d6422384351eba12b47ad441b843204040e98087058201a48c88da3051609c43de88930ed6031420d8441a31a3b0220dc2c1010e086414582710f7a224c3e587bf11021eac39d80690086424417580150472106c3288f5b08823d8220cc4191cee3b2c7778e2d085b021c0ea8363059a0864191912d04ed1066161918f085a01a43bd8e731c4e363c04381d502020c8c20c8eb500a2463474b8771810e01b404080f1089610fc77f8efb1dfa11fc0228741895a421220cc069042a0a5c021824f0f6e1ebc41f88910ee21d043b287830f92031400a809d02920bac20c84db19873bf421d8efe8ef70b0c04482190ef6381c6b181d506c60a2c13b87bf0f86220441f87ab0eca1e4c6618e15032e3e8604c800302dd330e1458219231a387c02182368f170334358477b86460864044806905861dec6bb828b211d1dee1918219011201a41618363236510b6161806d1d8e39ac7118d8b011207541b18101051609cc3e1883f0f2605bc0cb819b1d2a43b46ee43258d32127210dc1d500d20c8c87c407d9f4e086c76e8f131d0a3be46978e410582021c793821900fa056c0ac8ea91bde039c661407d864a086404382c100d201f4216459b8202074c04387510eaa2244440877b0f161eec3d0913b02de09c40ff8361051a3de42af8fa080fb040410c8087058201a401d909f0ea2224439a87af213a005412884a9078e106c7ad807300f90c9610c8087058201a41928ea902b640a40ca842d9bde10b41388fd50f7d10b6143859a80fb01a403e842d0ea2185c448907ca053056c08081d3010e) (q (ReplayFast.packedGroup 6 0x3af48d0c2bf050e3ba28a7d14f050e44b46ec514f84320afc77482711bb21efc856909ea293054410c80892292453c815d02b1afd453e10c8089229e337c815c28b205546261898d16a29f03b48a780511f65453e10c914ea293452403e918f075634928bec219011240aa8bcc61d0792437c84351778c3a12b47ec51758c3a456e1e48420a2ab125c05b515385ca454626880e2a29f0224847902b0516361a8a5d0bf050a40aa8a4d18f1a1d41be15f906f04e144ee341885ea26b02dc2c281c0a25f205c270511f8d221c9288dc10f062d442634a8fa2a2031ef43c087b6a1fb0b940714f13a0b21eda29dc8350b1a15020a8cf131d2a01f40a88d1b0a763b4a87cc20309ba0bba848d0ad224914ee3e18ddd221a388c84882870a7543b60758493016d166e080815b03960afc3a891a502e205bc136859aa1230afc0ad853b1dd3085c01e827122a601e20a8cf131d2a072c8c78d8b032e3b4c15f8d8b051643747598051011201f4848910d1f66388c07880671dca115421f8ee91dc20544256884aa1cb46d44ea50dd8086085c855c09921ca09c2848cd8b051606fc8da8a52a11f02241438217205541de199815282a31d743e4809905d60114360815087af0f5c1ea86e4a0db015c158849b016d418e0eb884aa05301e481e87b69e273b4c1d5807c8eff1dd403c41519dbe111c772407d80fa1dfc0a88e771dde3c4c10c82c906c60c7c8364cc5809e3eca14dc19b06a105460a8877f0536418c6628ef09fcb21fc42485b6998b363c74b8e73032e331475a8fe51a3a1f0c8484fe59b1e3a5c7398197010e0b048474cc58582010c14b9028897f0c4c748429b80fa1dfc8318e7302a2363c77c831f20ee34747788039053640cc3ac807a85370b0418f824f04aa003c10a8eb5215600e40ea8087058201a48a18039058240a414c829b03aa331403d87510ea61d648d2875f0f9e05c404d82ef0dee1a9c2cf84bf09b63f92855c19b21230c4c6ef5077a0ee463475a50778582085414b824f209a1f2417444bf8ac60bbc26d859f10be12fa831c77f04320b040a8807d063e418c6bb828b20e309c43df90b10f79418e10c82c120c609dc13883630516368a0a8c77f00fa0c7c0a88f131cee1f9c777506d84ee418e3df90b1049d413e0ad87b682a301f40a883551de11f96856807a8eab01540db90a482a31dfc160918f00fa0c7c10c87e50eaa34bc7428ea9029a1ef46f787b1211605441384755843202241608069063e1ef43d887b52066422c3d1827704e20d8c1428d051cba1d5444081cf1b8a381c8688105209e064c1008597221e3a32827c1052046053a3f2c21905820c7c07387e51a5e1ef43d8903321161d641388285050e42fc7608def00ae427c05b80b302b216147208f2703c2413a3f2c31f0fca0784073821905821ef43d8908b04ee09c41b18285050e399402b80b70166161473e904f829e00bc87647e584320b043de87b12066422c13b827106c60a146828e07217e076483981591b890d4607f8f7486930d2436e83508eff01f418f8e6b1dba3b1c765836305921dfc6c5828b04e61f043f487ca8eff39ac76e81d51d8e0b241b1807d063e463c68d877f1d2a0e5c82787e51bba422c13b82171d660c4c769477f9cd607541b1877f20c606dc6ee50639cd60d8c0ea90630eff039c164877f0f821fa41cb50639cd603fc16483630326442a3b6c0710ed9415e0ee90aaa09f072c87c502b857e1e4280bc2c9202d40a604290709fd7021489a4fd980d240aa7d0c06920c53e7604591509f230b048a4474389661d0a7c1c2c1229d1cde03587369ef7073482b4f7585923e82137c08904dd2296257911a91430b0c177489f811645e244ec2cd22b5226e25a9076913303fc8804897810a43f244ac5851fb1224e0e691a0912301cc8c44889839a44ea440c1cd223d21f6256914a90e702148aa4869858e424203dc06500f501e603280788bfb1ba42fe45ff8dd217fa0b7c08702dd093e034824e813b021404e4275811209d2138c08904e105c6043817082eb021c0ba442180d6108204cc0850131117e045845e883f01ac20f442580d61092211c06b084505ce043817284a701a4129425780d2095a128c06904a1095603482548293019c0a4414580ce05120a3c067028d050e033814288bb022c22e44618116118204dc0850135027e042809e90cf137c7ba45178dd6145a28dc6eb0a35146637585188a2b1bac28a4277811209da231c08b08c5144e375851284e7022413946018dd218022fcc6e90bf117ee37485fa90c301bc836485991122162418c88910611f5644487d490a72224429485f913221f2408c89910211f1644c87c48f2f22643cb47ab91021eaa3bbc8810eed212e448912e8e6b224439a4807912221823f7c891100d1f863f787e08f371fbc3cd47898fde1e22424c84b109120ee425883a9067212c419482b909620aa3ccc84b0f310f3e43983ce90b721cc42d481390e6204a39fc8a50e7d215e45288568fdb1fb443448418fda217a41fc7ed108120863f688208ff31fb43fc4387907e0e1a432c83f10cd217641f885c8f5b20fc3d647a390ca1e8a39cc8930e711fd644987f48f53224c3d4471d91421c7243fc89f0e3921f644b871c90f7225438e4877913a1c7240ac89b0e391b5e43f86d68fe321f436b47e390f6) (ReplayFast.packedGroup 6 0x354c8868d6302b64684898409f858201a404f8d8f1a3a0d843aa8e27205e006c3b8475582ae377c0278770890b11fc04d4361813e363c0cb81f51b1e27140df90e5052e41e204fc1cb010e0b0403482190eaa1eec01b800306c21da43ea828b032e010404f43618f760b040ab836119be339c145819721ba46221b0c157000600dc10c81cb010e0b0403487d50516065c04fc04504e243c43e0908b22260d8482891050eca05c404f856305160864160827122261d9404f90dd20de136c3428485102621dc6578313197d1f5610c81cb010e0b0422a8fb31b5603c421f8da922ee369a3ddc21905821a7c66f87bb2366358a3ddc2c104321a7c080808700d211546d5844b087e36948bc8da68ed3337c67d8041221a339a3aac75506260acc7d389d48d3f065c34f475583ea1e2c83e469f851642aa2cdc07d239a01f425f83ab1d2d054673581511d8d067e03e918f033e3b2c73b8eef1a3e0eac74d86030b363c6c07586030396021c163821900d202341c4875500f21d443a991a5209a42cc42590370f7a421c13b84a905f21bfc34f8e2d065201bc0f6910d0fa6038c6f1883705ca03fc0ca81251e3a1cd40b884f9097a15842a0469f810e040434f475581d60b1c10c8037007e3c5424980b7050a452234fc2c7043201a403c8751209a212c39a91c9210d180e0ae815b1bc64434716459b8396166c716910d1132378a2dac30d0dc9166e08080870b3600f401d91411d71166e163821900d201e43a8904d10961cd484384a9095a0f1c2cd40159f9600522cdc617238d067e8c7807d033e3b1c7398d1d0582021c2cd8ddf221a389c0e981010b6a3a5c83c815b00d20854890803d1ef61d443a987390952416482683c7028a094420e8617238a3bf22dac1e30ea9166e73980ff00760eac74b819502ba1eea158c2b10e490a2607581bd092a02d20cfc19f01d6472c8c7807d0712474414491d6851b1f6443d4289833e47448e5807d0d3e0a24886828d02b6166c2278e4e8b3744342cd828723b1166e10c82bf04e221a43df861d215a392403d842f007e3912146d10d00aa03ac8d091bb050a02cc05b8193092647648d081cb043201a415f808902020a3401f80790ea2166c826884b0e6a421c25483c70792185c8e28cce851b0c4c7614289a3a6453c02b81f501d646ec14280b3016e12540e0419fa1fa039c8e5918f00fa477c3018cb51a0a3a2c3b48219057e0e240ae909f0ea21d5c82690b30f46093c843827104ee1bfc144828d05f20da43ee87d90faa21ec19485b5033e07341004603a1fa039c8ef91cb00fa180c34f47a58ea21d5c3ac884b0f461f3c87c46038432180c88691d50c06468488680cb019a0c4c70f8881063e46fa301c0cb23ba180c0ae815b20ee36da301c1cb043201a415f8089229e46dc14291e10c06271405389db0f4a07fc26c91288f4b01a415f80890f3a1e9426d884a8c07015c0c98195017637e4348867d0be6180c12451e1857e1b0489291c3a3861d628efc4bf1cb947760a68df4a3b73efc12450fda396463c03e838923a243f48ebcd0523ae1da66e2910d1c0e056c8d08768a3af086415f815d0076427c8d087510ea6399482690b3206e015c127908704e209dc37f828505120be4059836903261f7409187d501fa0ca287ed1d1239601f434f90fd0036015402b902f229e05740ad8db6a1fb086487e910d23ae47560ad91d523b30c4c70f51d5857e0a1c01e82710fca1efa89ac2850166064c8ea50fda3a6072c0fa821900d20afc044808d116e47644e290fd04e20a1489a50fd80d21efc84590ad220a427c87e51d9839602240468193032a02cc87e8285216d453e8d0914f032a37628ebd1a123760a140598193062632fc70f91d58b3644928e9c15d02b646cc6db51d180fa12fc8e6c3ab1cb9472e0a88e6aa28f14a40a4504590964112880c84b228d1a7e25f815100fa440434f80cd0196039410c82bf237e0c7c3de87b12116472a8dfd02b074d1a7e03e8151097e44048df81cb043201a415f8089239a46242548219050e21a483786170d3e34ec8e7c2e50d6147368689113239709c41439188a37f01547d950fd895237d425784b11bee37ec0f890fca203072c10c82bf237e032c0728ce7032a03fc878835d2202055c83b8cfaa203032c06683a7063e0ccc8808cfa8f4b0afc3d291c38f9e0bba8dfc1f504320afc8df91cb04e20a1414391c2a397086415f87bf2162093c18f918f19ce055c8d78cfaa37f086415f91bf04e20a1c14281f52387463c68b8057226a02ca8dfc1cb0f821e8c8c78ce7032a07f2852c3d1238940ae17e837c897f054410c8089097e429481551bb843246de15f914984e244b684887bea14b054410c807d0f2212fc1d58d968f230afc044828b0f2112fe8528ea1214a01f40a89149225a46dc25f8dd0a2fb0eb439244bfa2fa0a1c25f51b782b2385475091b3866646be0f68152a25b42948a4912d235e3a828d8c617238946be8d084bea1e305bc8788276a2970d740b7512da14a45248d08e9100ae054410c82bf00fa374407f909f00761d443a9904d216640dc127827104ee0c7c142812306ba064c80f80b2a14b45240a88219011201f485283ab2296379c0ac8e3703c644b419e8316a14b078c1d590a5235d44b688d8154a14b015c3aa90a51bce064c89651af8756)))) (q (q (ReplayFast.packedGroup 6 0x42cc39a90370f7a421c13b85e10dfe0d940b2812509f21b5c3a683289b2701f40b381031b2606f26fcc6910cf9364e6c98e771bf2368c3bf8ea89bf30b1c10c83631bf209dc3c587bf215a01e401c91591b2d39de1638e1f1d5222646f78055088202cc0c981fd21221e8270fc2c704320d8c89682769b270ed46c98f2704321f9c18f8d970f6636b614d8de69b270ed46c983bb21c60aac02b80b71b4f1a447d14d939e4e0b1c10c836304ee3af43df90ad224106f66d381bc86c30d841898dee837b0b1c10c81bd1c820d8c6fc87e704ee064c8d487bf076a42b470a91210efe387c8718d62837b0b1c81f83231e4e0ed41db8ea9113237bc3bf8da3037a110614282ab1dd23b020dec055016602dc0c981bd00ee1c9401f849b1eb1040e0b3807d0206110469ac3a91cf91106220853b87523492220c53b0881333e89e8270994f40bc3c6c01b1f6514ee1d782c7075213643b4853a8b1b1794306453b9fb63af226cc1971d4111068c783a91b2d0ec60e581d31c29040e0b382c704320224034807d020603bc07480f301ee34146978d0f19be3ae469b8363032e1e34878827704ea07fc001908b0eba441426c809a8207059c163807d02063a14682821b1cba462c6bb83b11c0e11040ce88611b890ec6191918b1aee0ec41638219051e41c2220c76907633f6c732421b876a39f2081c167058e0864044806900fa16341d88eb9043611046538d2f1a1e0d8c7ba901704ea1e3413b800302060a44149875d03fe1f04845809b0ad24144882887b0a7605ca220c2c70ed211047ed8ec088830b1c3b482190536445c22088611fb63762220cfdb1c3d086e04a82c70432065c3c58d0f1d520d8c13b87bf20ce086c4308e1487630b1c10c83b1088234bc1b1829b1cee09da220c2c70ed2333c2204d1f85b20bd2667c21905363f6c8778dd887630254163821903360ec4697904111870d8c13b8d1f0f810ec61d890ef1bdd0ec6163821906c609dc3e087e9076a0ec46f3458d82ce0b1c10c808900d201f44618dad1d72333c6978cdf1a1e0d8c88b808d0f1a09dc67d81ff0f82422c03785b120a244140b984a90a72163469c81ef1fa2038c69a82d9097634ea667c1670432333c6c94dad9186059c163821900fa36b469783631eea09dc07f8e778f82347c6734dad9186059c10c91911b27368c7ba911701fe358c4308d52918701f40b382c7043202240348d9311863ae46d68d2f19be0d8c0468e7704ee0abc3df908b20ce441410d84a919f601bc727c0e303de34e425e8caf1a7536b6163821923163a6c6d148c39b26059c1638219011201a44618d2f19be0d8c0ea808d04ee1efc8459067220a086c2548cfb1b5301bc8cd48c382ce0b1c10c808900d201b48c88da306c6075413b87bf2116419c882821b0952358c0f080e306f6230a6d3c1d503a639026c9c19302ce01f416c8e4f1b26337c7618e769b273ae416c82c7043202240348d931d96368c6d6836304ee422c88284bb0876369a6c9c2d9058e08640348ecb1b2636a2765c2d903261d14761c2af0cf53ae60ea81cb1d513a6e3c5836310c209dc6b187bf20ce086a73bc1930e8a02cc6878055032a339a727c07d05e20ed46cb87451a49364e0448da31b5a0d8c0ea84b12169059e03e816707523b4a3b2c2cb2105059e6c98d1b1d8e3b740b38d8b0eca00e473582750ea201e268fc7e907611d9673581671b1601f40cb8d1f1d290ec61da87cb063e1ecc8d5416780fa03a46c98d1b1cd63b1c6f18e9502ce37e476e8765007a00fc01d8eb31dbe3774871906d037a0ec43924e2d8b021c926fcc2750ea201e400180051ee909d61b182c9234a42cc6fc800f04ed059e0748065010e064c0ca90e31bba3acc02a8217007a02cc05a8079050a1d443a98ee921661ea4164827504723b740b481670e6a0abc1d887250b0215dc24c8b2507d63b7a6fcc36303aa05ba6f1cd1f00f936961d78edc9b2739ac03e8ccf1a3e3a547698d8b032e3b1c6c983a91db9364e16487691fb63aca68fc3b51da5333e8c5807c99930e740714cbf83e2067a65ac13502120c52657c6b110d317ac33e47dd8792107a3eacfb3138a013c0df409f8d260ae203ec09f00fa3c223ddc6ab0f4b1fb43dc408183da01bc04047918ebe1e7a03ec09f00fa3bc23bfc039032e01da34fc251002610822cdc4d3239d12fe160861b0d721aaa0cfc2e51f7905462f2867c829b17ac324407d813e39f40a88219058201f4145827122260224034809f097e072c0cb869f21a2166c0228d251e66111c7a384ad086a3cf203ec09f1cfa027c6cb84bf02a2027c03e918f1a4a05340ae815b0efe379a0a6c14d033e1dfe71b877183da1d06082814e8c0742bc0ff419f8396067c0758f47224a022416080690f49067e0a68055199244d48dd414d829a379a04fc07d033e027c7658e771dde364c16383ab1d36065c3b48eb90e82347c8a0860306c11d066c98ecb058e39dc74d81970ed23ae41898d931d960b1c73b8e9b032e1da475c8051010e01a46f180411f6603c4225843f1e363c5478b847f0e811da614790dc8b3700e48554361833603fc01c877e813f067c03e81510b36027c7398d7704321e4204fc09f06c2363c3b4815d02b6377c8868e268ed300e40cb8765839601da3aac0ff02450d86160821906c200e434f4361829a) (q (ReplayFast.packedGroup 6 0x3ae4163821900d21dfc0f98363194e09dc3e090510f46059c0ad8e4b0f7e38dc2568e491186032c1db8cfb0b4a14e40b98193032e358c02a80b5026a148c7f34cfb8b6216fc10087250326065c6b182af2045230e018810902164714216c6350c761b920b3c219058e0d8c13b87c10fd2059c70a41bd8e823ae4163821900d202243bf8363194e10b40de810102b60c8c19090571d5910b63bf8eb908591e2e29c85ae8eff3aa40ad8e40885b0b1c10c806906c6329c13b84a90f8241443f487cb064638542d785ad0a7216fc0ba81730ab203ec0c981970a0604d402a8d6286a30b1c10c806906a10d9616c80e286a334141b283a91d72230c1a88363194e1dfc13b80dd03de1f048288cfb095203dc75c8df7085a167c0b98caf0d261a440c980b90f1534166f3815d1d410d461b28eb911860d8c653877f03de0d4467dc0ff02ba0c842cf8eac86a30d446fa48c39bde0574754477f80de0d8c653827709521f043f487cb063e0554014801b01f6416c7ba80e90326038c17880b286cb0d9470a815d1b6d0d960ac815b1ba1086e03e821b00fa0a6c1b282c704320ebc3bf47bf9c9612c4728477f876a230c7934769876a03cc85f81b700aa0abc15580b5196a16043d9453b811a0712216cdef1bf637dc0ea84bd194d0d961d783b504323c9c1b283b51e4e0864163836304ee1f043f481d5072e0c7c8d48de703c2055407f801b21390d462578df6837b392c2578e4c824b0a6c10c807d06a206f46828d0f024a34946828d1b0a760b1c68b81cb043201a41b18ca7085a09dc67d87bf21621dfc3b44d2f8b061c923bfc219058e0414697806f095203dc046877f1c9d34be06e82d902aa34ec18f86a704ad14ee6928d370a76346e1d48d2e8ed3337c0cb87692311345e02a805b19be36b468b453b839608640348ca7095e34e42168cfb079f0414887416786461f2a092c1250a76059a0dec29b058e01f40de90cd1aed06f60778cc51fb60b1c10c8d1b1fb601b4818878b037a0ea41e74dad832e1da26bbcfdb1cba3714732918b1aee06743b44d1ba31e1e2c68d4da382020c8c82b832086a301f414d82c704320d448778d05075e230c6974d1b9b2e1da475e435180fa0ed4692807d076a39f403e829b076a463c1d78350879f368c3b48ec0837b3dd40de80ff0ed2354a14dc10300fa39ac14d8d1b00ca378c74a815d02b63b4c6ee8e23020a44348878edd1dce0f3c25784b91dca10dc7704da587ba0f6c37243cf9d2a072c653800f042e362c759819321c60f3a69ad0bf00aa0abc69a4d9381120b2465387730026201420f4d8b81120b24824429b80fa433414d4ca781120b241b190b4853701f40818fdb1d66085c0778e6b1bba03fc14d8e9502ae06547698e231eea329c76e429b80fa3f6c7598ddd1cd6085c8c88d8b053636926c3d03b04a135fe1da8ef09a6b0a243d94ce7864603f43de87810285226618f87bc8fab0ea475047b387761c923bfc2af22a91d561db872486a33c9c10c836482cf34bc1a88ce6824b339c0ca8d0e820701f4081812507523bc2092c1031de2040c0b381250eaa01f20b5c0e902d51d567398ef903aa0b348ae8e270faa363c01c88990eaa377c3bf831f1a691dfe3d9877f1d2d1d5603c8753206e1d5244cc197076a3a5a3eacef91ce607543ea88989a6b41e410a9121199740ec1274899876a3a5c03b8899007a41e46ef47d581d2064c87183b51d6a3a5c10a803d224206543a98ddf0f5201540598285046d0ec60cd81971bbe43bc74b436185f60c52092c10300fa34747788e73219a377c8c58d8f033603bc1da87d48207059c03e8103024a34d41b081cb03920b5c163821907620ebc6bf803900f21d4482690b30f7a09dc18f87e386ba0e9a36bc4cf23890ec61b083af01d202340eb81cb0182072416b82c707623ab4037838d033e133c7578eab0c3e1cdc84344f9832e07f21b0c361075e13e22f0c4af109513e61d48d970efe3a821b0c3af058e0d843a88219216609c414287570f460ea475084f91132379a27cc0e900aa02cc0c981fc871b01bc0f680e286c303a416b91210752446475e41258206059c163821900fa04947428361071a13e43a890b3072209da27ccd77092b00e403c438d8206049403e816706c235dc01c82c7043244b4138828f1cca39f41da8e5d00ee067424a43619d0a0d840e78e5d071a1d4489080791cca00ec87181b71b890e361638219209a42cc3de838d04ed0d8610d8e5d1cfa0d8487f912100f2399401d8495862637121b0c0e9058e0224034819321c639947749121050a1d4405c80b3209a212c00f90870c2e0edc1b08e8b092e12543924361895212b48e28e88824b040c0b3807d024a03a40798e1f1b460d8475444d9807211fc220c07907cf43ec04d43619e4e0b1c0cb876906c23b021e7c78b079e0c4c26c8d96879f361c0cb8e9086cb36b46cb41bd9b0e0a6c6ec416ba1c60aac02b80b70b0a0ed485c416583de0552092c10302ce0b1c10c808900d201f40de81371b26075475c8ccb0882368c01c80790ea21d4c82690b30ebe40dc3de908704ee09c418f86ff06ca05940b5828f0f66026c39a8ec11bde11dc1e385e1024a143c27c83e70fc63d641e7805f082a18743048f60888307546658eb9058e08640448069088242fc6f780ff007601e43a88753209a) (ReplayFast.packedGroup 6 0x3b04289470f8dce1c3a6bacdc3033a35d28abc195032e35328aac2db044a098a8a7d11d229340f40a1514185aa44b289ec059016d08b6115822d0dc944d641b88450b7144c604482bf21a144b610e8262a25316b406584f0a24f45c4231511781ee13c2886c08b096a212a87fc2cd03ba420a87ec215046d43e619e8154a1e303a415180b6a1cf07a41b98188a1cb1bdc39550df81e6078c07150dd81e6434e0f280e2a1730b4c85c50c5850a455a85cc2a1216b087c14150ab80623e9c7be8134a13f36740208deaa13b1a0c77f4f998cae18047cc870ca10b11ec23c8d4ea0fb1b1483cc749111541de3e0841ea0e3434c2a1506f8cfe1a4423a506581ea039c6aa505b895a34e42115057807211ec04d50498a7a1172820c63f04d140fe89984e2a077212443f503181220b7407150178d2219e2803c2e104c13fc607e81011a7d3f460898f8a8e731ce43a94fbd80ce41927dac05f00693e9e2f687070dc93dd6179869901520ada7b8c2bf042e0a1c1384f63897618642104f618d760bba7afc1e7021a05527aec3730ef53d6e1578f5981d202da78ec3c103721c9278dc39906060dda78bc38f1f023e243964f1585ae0e9a784c4d30b913c167c387289e071c6c2c98ef11e0237de1c48df69e031c6c8034eff8bb617ea77ec4f50a293bc627a8ef09df716e477cc84911553bc686385151ddf209c4544ee98e621c92773c57b0e493b962bd8de69dc3041c0c44edf8712431a76ec79710893b2e07584f09d8f03ac05b4ec38dc2184a760c82b10fd3af62c78eb98abe16e275ac82510a217e436885128a9316742a44eb38a06149a757c2fd06353ab62bb86ef0bca11b42a986770d3616243944eab8b12403a754c40d0c253a8617e8e9b84fa0df274bc5890aa93a5632b870c9d23179433b4e8f8e66083c1e04e8d87120de2745c57708da154a73bc5791ced3a263cc887e9d0b21142db4e7783021552739c5e9006939ae2c785449ccb20ac72ec88d1ff9394641385149c9f1bbc7fe4e4d8fea2062724c8870a2a1b3c7fe4e4389be390634284869c6f17a42f380349bbf140c2a9420d8ac2377a103c20d040e038a713c1310635388e13e86789c3f09f41bb4e1584fa382617e83769c0f022c04284df090d381687b8dfb9bde20e26fbc1f5078137be4438ffc9bcf1ccc3924de385f20e3c1b64ddf89ee151a6eec2dd06e643126ecc069100641fc8199083001609426e8c08b096e212a6e2c08d01ce038a6dbc5851fe2038c04681c29b5b15dc2ac479183fa1e4404c4da380b202d26c7cda303a6363a6d1cda31c0a076c7434da383b207540ee8e089b1f075c0ea8e429aff1d7c3fe4d77879a34ee2108d39a2fe01ea1b2c4cf03be0d942a7820d0b4d34760f280f52309226e033852911363f340a44d1b85860e5a68bc03f00f5343e2f5867699f743443f58396998715fc0e34899807e10843e0d17f00f11efe02680b48837079c086818887631a6425243658a9e106a1a8c0cf0bd6473a14dc6b70c321aaa10dc2d705e906f608982fd031105ae0ec83230285059e08381df035e06220a8c04508fe0272092c68f02a1040e0c4818d022a154a03ec287042e41ba023c07d0206049476380471a3a35fc74b815d02b63bc46ef8e27020a443c780910d1df20b3473981cb010e01a40b38d8f007205ac77f84371dfa12e48a1416b820a443c78084af2285059e082910f1e02443477c82cd1ce6072c043806902ce3bfc21b8efd0972212c3a8807b007a05ac75a416780aa03a4082910f1e0212bc2d98773109620843a8807b09c200f423b8eb5055602da023ce7302ce3a5c7788fdb1d6a03bc036808700d243348188ddf1f66363c0ab80470036014c713902f221e3bec228843f1df20edc77f82cd08fe42120b3c1671ce63f6c75a84471df6012c10a808700d243341d78ddf1df203fc229843b059a3c0c77e861d0792437c12841679ce63bfc077806d010e01a48c88fb51b1e0ebc00c803700a60ec477c8efb059a075423f809b0eba212c2548cc309623c0478281e506c9049614d82c7043201a4044810300fa049410d81671cba05740ad8e7d1b8a381c082910d221e3a1474681cf037a3a2c3a080dd086e3a2425c8cfa837b39f40ae8dc502b6381c8868e85039e04148878e8d058e08640348089095e4344819911304e20a143938e8f05b206f406582f4837b041444c815482cf086c092829b020601f41a881670ee206f2190c1ed029d05ce0f885ac82cf01f4081829b024a086c0b38351058e086403480891d7205cc19080dd0f7e3d7c3e08cfba1a2444c138828501ee0bd23e0c4b9086e3d6a3dfc16706a20c840f981050f7d1dfe01e807a86431d0475c821900d21dfc653832102b6393425c84371c910c861b182c70432022470a8da31d5905ce10d8eb900fa040c14d812502ce0d4466781ef0efe33ec0ad85c304320b1c1b182770f8241440f780d701a2169429c832102e603ec0c981971ac6015481182af0cfa34162f990e699f7086416383631c2a04041908539224d333e2e187d5898a16b20b3c1670faa07b40de47d582ce0d443a081bd8faa056c1d48e3682cf0d44163821900d2022475c81bd01ba032c0b3810503de1efc7ae8f5f095e43448898cce8f7f1f9c18f9092876f0edc25784b91ec50ede7b884ad1ec9059e1a881bd01be))) (q (ReplayFast.packedGroup 6 0x19f44d985d907da1fc448cc82b0a252306489899912e61bd4046808f038a046472b88c091ef15b46b548c18e2226a2010c8bd1166230447b891900412566049809112b124666df83810dce024c0488d8511ce157c48c49598d16232609288ea804322cc47b86e70126023c4ac80210aba159c2af88c9132e3dfc2ab8559110626542c484f3105a3fba010c02103ea0e043738093011a237c42485bd09ae3e04442885f0d021a344c689bf8b0a128a010c5b10702035406980d10042023404781bf1b6e04648dd868d1c92471a4acc8b311ee23942b3895892c30354069809301221c7c657495987021b9c0498091123304944df88ea91ef0e04373917f11c236144b5856710fe20ac4248567011a023c47b81f5038606fc2bc891891ef159c049808d0b7a16e42c489590b0a15e44b4897109ee23dc28949598ace024c046808f038a155c48cc119236e25c2460c8b312b225844b58dbf12e205a40c985b101a2031c04789191181258645988bd12b21b9c2b5838112c226fe34590da92eb1ac433f49618126024409285b101aa0344047899b1b7e26ac2d581690b1e3a024acc56b117a0e043738093012225244ac86f51ffa2214441885f1f0e1a04345867b12ea257634d872a92b345fc724811f118125560498091137e17ac33f869b071e1caa4a8c85f129b221486a49498126024409248df87021b9c446887f1f0245fa45ec8b3129222f44a8895511be15bc1c182f90dea1b9c04980911ffa221442f868112c225344ac8d7910f12566049808f09e613dc6d6895892ab1bd4489895d12aa13dc72d857912b125562b38093011a023c7fe8885111a20944248d910a2a144c0fa81190b7a07142c2894d11ef11fc23c8d96917b252445991591b7e256445e85830af6237c0b48cb2917b36fc4ac808f117a23dc46f81691c0604fc4aa4cb391be22f406880c7011e257448cc21103f6396247bc08d011e2462459d15906b625144598903196623da72dc093011e13cc27b855912b1380627584a29b831c743f090c092c3024c04889609b23023404781c3037e15e408c91b712b12586344812512c132ce47e8db1127a034c0158261076a0ea46ba8d910dea1b9c6e086810d3223741c18cb31bfa36fc700885f125e221474a4e018ae215944c44dc18dea024c0468091057208c41898ffd110a214465988eb0cae1a0c2fd8d798bb219f26bac08d01221a5c8d04cb39af235d41b18cb29b63023404891b49b2336c4189808d0122023c0df81c5076a1c8c15b48b39166240a6c2c08d011e24a62c1891982620712489c08d011e46fa485c86521a122ce1ad894522b20234048808f125222cc48988dd123235e46fe8dbf0b0224844858169012e35ba48cc8dd075624640b4892101a2031c2ba85731bfa08446bc47d78dce0e3c3eb4975871e25d2489c0d3050a031c17a89129ae31c743cd81aa996702340478cb31ae9244e459872101a603444898dc69ad737bc40a49138e460a1404683ab1ad60d8c6c889131b0935ae39182851ae235ac489c3131cb522ce8ac835b128a0a1445983b50756244c48c8d711b8235aa48cc0d300560984048808f1c02399c738832311f9244e4948093011e237447e88bb02d224842ac85571b7e246427985891cc6244a6c8c28f050e3642459d15906b6251449491ab11660a1406980c71b820bd472b80930122035406991cd1cc239b63488cae9cc3238c0b489889caf03540688093011e16b42ab4dc181260064048802b1b8122ce14280930032024401588b31d8235c46b58dc1824a0922459c0d3050a031c0468091011e35bc70088b31cc20a5c17a8e6c916702440478e57062635e46e08157116535c6046808f051e0a1c6b84d859b0a0a2c75b51ab8e660a1406980d1018e0bd46e3c3a7078535e604891ab1af2065c0cd8dc69af346ac04680911a8e06546bc51cd924223740468091011e05a404b8d6b1ae20a1c6b74ec1850a3b02494c08d011e24a48dfc57f041e070a494c0d3070203540688021011a023c8df91bb0b0a36dc0e283b9023204c43928681122624a4724c5671c9146fe1c086e70d1a46fc8e5c8152393221c7274e5b81260064048802b1cb53926373887f102a20ac72451c78dce25ac86dd0db1efd46fe046808f0aba15b42b481c5026226628ddc3810dce0234047896913163dfc443898d102a15742b381c50262261a4c6c09301221a2c4c651b789ee14526dfc093011e15d46df4ff98e023fe2731c56f0e0204fc08f852d1fe614526fec029003204d26b5c08d0122023c6b58e610516398a6dfc5030ab136c60468091011e0acc15c83b51adb1c8c0e14cb399660c8c6d88dfd033a3572659c08d011e39546df819d1ad921de43b87490d850a36048808f06d632cc14651ab811a02440478d6f1cae06746e051a9871e25c26bbc4b31aed468612282b8a2af03540698093012232be657867a9147228c395498d824a263272dc1250cfa09246e6c6e1063535f632b893c9aeb02340478d7d1ae9223e37a888e9afb455c6e6819b1af91d1e3a388a89aeb35d472d519b855a0bd2447c3291ffa1d344475191905622347c0517f81260244345917ea13316241c79098a317163c2a15189807201e487d8872a2ff04944ba51798d3619ea8bbc74b0a29456601480d102a93b0606980c705e9394672888149b87) (q (ReplayFast.packedGroup 6 0x26d44d2856709ea04fc72c4ea38e0a0d644644e958d2e1c92738c70506ae36da44cc3c91131384689582ea9b971fd41f74cfd8f0233f4672806f00da36d60ab8cf499fb01bc3c0806d1a151e063c0815b02ba36d23c0cdcb02b238420a4c2570f020522674ccfd02ae33a2689c0db01ae16b267fc15b1d4533ae037806d19fe344c0ab8cea9ccf22dc06b80db0b5a3a540378ec106b6399c738897702422692771c07106b63b5a760c0db01b201cc03886170d623ade75b8eeb1dc618647764eb79d6e3db430d8f6e9d6f187430f8f729d2b1c4c2278f4c9ceb3d0430f8f549ce301cc0388703029939b60398f409ccf1c144644e618af206040e04da19b423fba6dcc15b02ba36e272dc5790e4939662968ff30a25391e45b8915027e23e2700c697048a3b0c18a4db780e201bc17d834e9b4320b44214d918eae200420f800700f1361e33986750c85346e0e78d1a9af30b047ec4d738e6e09426b7c1e7029d359610a8d61859e09426aec4e119671f9440d49c38fee202a4e0c5eb0cfd26f6319912c93730b6c15282f493670f4c23a49b1858a420a4d7c54f1f15268680a8260933714f40ba499980ce076c868499787560dda4cac5510b81264e1638256931b01742918414930f04440aa4979836a3b824b9c1d90291242e48586aa92e3070c66181071f1525be037814f0052038a4b5c07104c600ac0714969910a21442fc49678de21c324b0c57f0bad25660f1903092ab1b4428a45118da214442ff49298ace3bc247ec1c30382015405b48f188da12923cdc5e30f3523ae180812b063523a62af858f0a81239e1fc840b0069238e02c80ba90d3024c048886891c30efc17386c48dff24f437f80150126023404881250d2619f449782b7057219ec2ec868305ce08c434d86c50bf621be429886e8dff22cc32788e10dfe232449e88e312891bfe49e88e10dfe238e32a89348dff1bfc4a248e191c21c0c49e89450126024432b8125125d238649e801511c2195c6ba892e91c322cc32788c91289237e38188c98e621c5200ac015120523066c3807a917b1b9c2b58d6a9163208c149c82d0a590056149853500291bfe06a80d30126024436c870312e9116e2b7811f1df90056149891311fa0054459896711e2116c29fc57d0e66447a22dc093011a02440478993012e049422d86ff1361116e4de899301a60344046802d003236fc4d08415074e0fb41c78da08527005414988b308b614fc6df89b112ce023404788b1125223c2458c993011a023c04b86ff82d235ca29fc093011a160434884010949116e00a829312ce0e044dc88fd05f22684375856708b614fc4e186870dfd1e6e32f860c8dff024c04886910cfa17642f58f9f0dfe270229fc093011e13cc27b8dad1361116e06a80c709e222cc00a82931372270c4c989a1012600b400c809109be04944de841507da3cd2149c7311166034c06880c7074e0bd41df428d8126023c2bc855684db09b46b284791ac109b623d847d1c8d048609f8e3a823b137c7f240478dc60c5a010d03b0b71005645991590126023c37388bd07020084460804722fe23844b9828d12d615bc00a89710ae6155c2ac896f0b1213cc36d86df0de6237c43d885f10663e1c442852b0e521c3420b86190d36193c3218978802b25ac2b7917f11620e04373808d0106024404781690e3a21ec3cd8835041a0a4c4b4809708b635bc6ae81ab035209b4090811d002a224a149c57d11d50a363998dbf0af625c40b4808d011e35cc04b911f12d1011e8ac88b3117a008446080471b7e14fc14682931dca26a2149c6e701a60234048802b011e15940b482f9070239bc6b98e0305261c743f0836906460984734428d917a00848ac88b31182011c29f82f907021b9c046808f0d021c7c464856502d21c741468d731c061f8414583691cea0e2419183c1233a39a2464c021008e36fc29889a88a7f36fc474896111ce3b9c4ac86f507021b9c04980910d22238c2b1885f110a1c34464895907021b9c2b1887b1f0e1bd432b865312a9011e45e802111662304023853f01aa034c0498091130e2634736898a931b26640498091024a26cc046802d003211dc04b8994930f22f401088b31182011c29f838101260234048808f131a0494475899b130e1a2c04b85711ae605a44cb90990aad263645e802111662304023853f0ade23ac4c686810ade0e044d5c6e721b5263617c86f507021b9c049808d0122023c33d867d0d361b7c2ec8559131a1a3404b8d7310f605a48d488ef9f0e1caa475c093011a23aa29fc8b30126023447488e50a7e238c475c6911c0114fe4ac83810dce15b440a885310fe20ac0498091024a23ac1f688ef0cae3f0c2fc82310da20c7408c8518808f22f401088b3118232cc2be85730aba1c8c17c86f507021b9c02380930122256447288e709ee19f42ec8f9e808f0be41c086f50dce034c049808d012200ac04781250cfa17642f58269008e26343468097102a3e7c6b988530a7e265c4d789ab0cae0fb42fc498d931a261c7cf84f7131132ce2ae872305f21bd41c086e7012602444cc8cb30aee26a427b81250cfa26cc2ec868b1f3d32ce45988e91316025c4cc8093011a00b400c8091024a26cc4cac41507da3652460cd85122626644b982f90dea1b9c46087230aba16142bc898b135213dc0498091024a) (ReplayFast.packedGroup 6 0x319e2af8c66a54f157c95352a9829e0d22953d0f70b163a126b5c6e71ad540b6169902ca54b02dc0e352a386f20dec048929ea543023c048837aa53f0c2418580348a77023c29d411d8ad2047283ac06720e94a762c992451a254a6e10583c2a53341f486a52978d3a195436152398d2a48e2729c4df1ca54a562c98e6ca527058c2a3524989f64922948c1f50381121e26f8097090d4a3e2c99010a51b07ec010528b907220c47f75289906220e2943c05501653b7e7c38edea487163c92152858e0e17bc37252838b3a163c6415281a502324c2b28ad0a503157c2b58ac8a4ff1604056840f094d49f62af8a5ea4f7167463e52798dc20dda86bd0d71ff949de1f28526a3971b9c8e543a386060e8c1bb5275a4ea2a9c2b48ad0a4eb15c42b58c4ea4e349c42b4856b154149ce2b88a60a4e331242b88acaa4df15d4281805f00b6149a936c58f107222a47358e8da01e058c746526b9fc24352934c68b10bd246648c8854a0271614809524da49a1c32620c5610ada3102933c68907da370a932c3ed1d69498e07380b2a4c314a46ab525f90ba200a861c5930e51215e42b88829ce7176c37890c28c2b185430784111ce54976383834ea2b30f948ac4dc38dd6370a92dc057017548062bc9200a4b30c0c1cc8378985f13cc28a47c78f8e0a7a556d259185e2a642b48aac985f15ac2b88c2ea4b315b42b3856f153d495e02b80b4956b2ad42b88c36a4ab0b9c15b52538a16061c2aa45118a22144a928c5930041493e1bb81e903153f067e085faa49b221441b8f78a4973de451e41218b260482924c59d0a81491e37c859d2135491677c85b6a487164c63a52418de635aa742c8371d0948fe27680e2a47b0e24396523b8a3248be41588549bf71bbc6fd922ea43b1954919921d1151259e32a8966a473100c3cd52378d3a195480c5235869a48c60f3810d03153fd67bc8ff5240d3a2632b86c48cbb19742f19230835b3a240d652338dee1a7439452318e06190a6f6cded0d7637a2917c4f711d131fe2ce8c7ea45b047c388522b83be0f0a914ce650a35489e17982ba9fbf3f7c86a474f8e9e3ff2912c5930b71488e7c3921aa44313b490fc405094d487644390d4a4371a74872521983be038a90bc6ef1f354856442870ca427113c21b864692e315fc4b84f178df63c5a756c6911d59362e0ea8d8a994f075465349698ca625a2310c6f70c41484604289b0a1ff01a487f5129898a44a244dc1db11350a6e25d829a99cf076467348c389a2230a0cfc08d033d069e1c181a6a37f1a4c8df4eed80863bb24cdc1d7133523c62bb88f0a1fb00f487e50df85ae437a731c4f51cc5152627d85489cd7157c7354e078d0a381a137c2c904dd483e25b8462a41b12cc44f48978072225a901c579240547de2ba91f6a3df089c8f751d18956474267ac1eb19e9482e0f590989ee701047b9520983c2053a6b7c10d1add4276328909ca0830b8c82052078ace3bf2449c06711253a463478e90935f07ac4d751bb8c5246ea144c05505111cee16d873aa40b187c6b952038302155a900c1810aaa1b8c1be51ff89a60b7c07151fd89be16da3a5c74b1f0947ee349868f12bd47e61078960a3ef06048ea51f5843a09828f9cf87101d47c616a82668fff1ffc000800d20ed47be1978264a3db087413251eb8d0617e2129c97704a547a62f2868f0c1d41be8378678a3cf056c32551e5a07a01e28f1c2fd06f102e607580b8a3c30a1c7ea4d7392ee35ca8efc4d303e216aa4c9c219132547762b0856f0ada2a728ecc7070bc6190a4d7c115135d067e03680e5033d1efe07287bea3af087c12451d58a061552770c1eb1dc1069e2b281a6a3a717bc01a4e6d8dde39b28e8c3cb08f211728e6c37d074d012e02585f707e133d62658cf4a05f043481751c78d2217c4235867687c3024c0378347067e405437283e1006946fe13e82b4a3771b6436f901505aa098a8d5c059016546a66f38210a3431a242fc49698de2176c4b4870ca33b1a247cd4d618c3e35823d5c585038d08e63b087ab047145fe2c08526a2bb06c405a515989e6144a895c56109ee144a7c4c7291f123ff281dd03b0b79436e29c85a6a13315440c550878b8616b23c8c19d0f21411e28686e49fe70e2469b4fc383b63e7e29481449eff1d643e782e89cbb1bcc29588331cb93dce0ce809a9edb0a9c0594f058dbe149a2e8c5d10b9a1c92778c32311013bb614b809c9dd71ff4404845e9dcf085412746218d3a1882771c2191fb13b0616390869a6f1d3c86a4ce19a6e11f46704e718ac246da736c70d1e0a220a733c5e30c1d39666e887508c970b348ae46478c961b643234e55839a34f269dc1cd1ca9344e377872899fb11b433b4cf58aa216aa4cec3cd08b922c638084f51162145a4bbc013000a34ea39ac03f00f20fae1f887f50ea5018e45b8e7100c5092e037806d19f9046e2af909a80c714cc4bb80630e2601bc0368e4719e9018e4bb899d0cc6018c3308915121e13d449285671a2600fc45788f9125624c403d8fef07d6092c3a8882f0e6a209408d8efc9a2713d42b38513104620b47f788f8827304ec09c9046936b1d443fd841e934b1a0c010499d92ee01c4389806f1c8e38824bbc7311cce135c039806d1d4614cc22b83e506b61c5437687031a2639b477189770c3a3d4a4bbc977133a))))) (q (q (q (ReplayFast.packedGroup 6 0x4f6e0098fd8a7b312f425885b6a7431a3c9d0432b80ce01a419553d788da36b29eac6a30b2e1ca29e9c2e304cd3846708807a9d73162c75c53d18956138a9e7c11f0a354bae27a92eaa79b1ba438786cd1f814f2e098900ca793132c23a53c78d3a19543eb53c58d223ba284bc69d1dfe425c42888e1871221b447053c3983e0e3c5ef53c18b02129a9dfc4730aa54ef60ee83932769425e90d909721394eee1aa900ca7730e0c42f49518dce0e0c2b88950a76f0d541b053b5895e409a9d9c05f26953b2e2458eca90cf211445385b70d6e1ca23efc7df0a85204e2b6886710263f729c2d3851c9d4ec629e8e68a75f187c30d8f42a75b0b046b947478df61d1c801506983be023c07a9068a757077c0c4514380ca450a9d4d3510ef54d8601d80ff032a05c49b08078809711e4025518581e201b40f89184a74f12cc1e6841ea74b043490553a387661c928a3c1db228d3a7607584c1091602d400f84749b6705740ad8db29d333a7474c85291c1d4e862f28678a3ab15d48ea539f8fee0fc26eac5eb1c4533ae0378ceb273e37540ad8dbaa73f05640ae8e18a73b1be43a390c6a73740cc12b539983021b8c1bc53979c6214a479253958ad2217a27fc0fd09fe14b267fce3b19fe34a29c9cf2f0c3e3c929c8c4590ced47f62b491fca71f05a487b538d8d363e22857d0af00f1268e49285930b1e268a86bc56721ad4bce2c792f2a0f341e43864d1582b2055c68a4d239a32187c691538b8892149a39cc73900f545de8bb870ca7131b9428f831aa70f15b47ee5385910a4e0e4128fdc86a701cc038806f0e0e4cfc3708352a4f3388c13e92789c471a4c7115381880e1e6a9bfc63f266136462568d909ec30b147b043b181620ec2984c579261147e639991f89d531a54754419f83e2067a478c69111e1381e2b48e06a62b15e498a537d820a4822855c033215504e603381389b2707546c9506186120dda4d2c6e9134912860339060893f1284391849ea0ef01e400282509113056c6c88fcb111200440019076a4d31ba4934537b8b6e3be4396537985e60bc407153778ac620529bac6f30e194dce1808316a6e303d485e536f8462180286ec2d921b94db62c79002a44f0294913536b811a024c2525369896a14f44ce53678db61b7408b536581ca02da679c15d02ae33ca9b1c6e10db20d329b0d04b0ea54d7e31e86e49987083c661533f8e0e1922996c41326594cae0ef8f8a9fcb0c1c7c54c93a5064cac6494fa7806a05f49514db58b263f92685c247267d339617d8fa68f031e046858db519c94d761ff85050a4d4d6e047809106f94d667918f370e4e3cea9a5c09326954d5e0f88378a6ab05f409381c4a6a72c042b68b02a62b05fc98a4485808a12129a8c2fd062d4d3e1d591e2a69b07a47c5534b87a600d29a4c3df08e90c861a78321069540de091903710314bf606592fca68f0b8413152afa55e15620bbc1770382078408b53458dce25429a1c38121814d061b189d8a67f3e9499a933ea6671c1c99986e4a67f049c18b533d81fe362a99dc34f267304443725325a64a3d3299bc12700694cd617f830100694cb61ff932ca6670c1499950ed80b243b2999c30700694cc617182629f131bbc7c4532f8d9e144a996c131264d4cae2c98c7aa65305fc2ac532791d60c6c17f8034a64b3d443938f28a6472bd4990c58f15ed4c7e2c48e6c937f02c44df52dba5b628ec2ce8a30a63b164c2c78b308fff01ac3ff531b8e121b9298ccc010b3a300a98bc705262d0426084810b0dc94c0e3779302a62f0c1c1a543b18b0a0ec2923c563248d4c562858554a6271a1438748f78dce23da664c39b19914c46349930f8afe379a986c0a505e60ada985c27d048a0bf47048315075246fa984c1810ab14c1e2ce930698f313dc27a8c78a60f13ec7f652c9a59221ea982c6f9219e1ca2981c6f90df62f4a980c35b07814bfe4048818a0e31be42ce84fb20e21ca297ec0cf0b5d22c62c488b0a3a71b0482f45ed8bda474a942d28500694bee0c08378a5f316745c752f78b3a3a3297ac3fb0a4d433e867852ca5e713dc746c885110620dc7c38e8d0a854bc697190f6a5df0e4c880474f8dde1d3a976c5671649472686391c911510a4e1498882a1d343a427052eba2ee4352974c653169123be94d80e290d723bc43552e7815a1eaa972c6eb21354b8e0b181c09df73bec39652e18bb621e289ac55f226a3de296fc6cf1f1d40ee26f903a8bff0f942ff52dd8b1e164c63c51a78b1e469a96dc58f0b2628ba96cc5670abe3192426c5670abe31823c4c78910994b5e21383e2a47f139c91f515180e6454296acbc5145204fc62d528b89f6162c94590f6a5a748bc30049a185c62682968c82b111a393a702c6f31c094b3e08890929b4336842db52cd81be13c2944d2891ef14b2e0ab85b89053157c414500f8b1e159c3778def107222a48c5900f02c60e248f152c9906a150a7ffcfff22554b1e2c9923290eb212443a52c580b20712961c4fb0b163fba960c8e70c194afe2058610a57b1c7c1e2515f90be457a95dd29720f2259a95cc4d70b1216da948c16325214ade2f186109d0b162468948299d0a23a2409c81310513f867f08ffca56b07040e280e7016d462e27b918aa567159c2b08c92a5631314232849ca55f132c2d652ad8ace146a955d29f06ed) (ReplayFast.packedGroup 6 0x1394a4886aaa9c707c4a70c67328ab51542d754df9a96414c6a154dd88aa3562a6dc6170d61536603680ef01c5535e2e18d54a9ab073c161884aa9a702241649082a2e70b041638d4922e6351aa68c4c7210d533e832948f895a12bc6a8948f1aad53366a583371a893ed61eb8fb4a9970764a64cd4b298f0cdc69e54c588423d8c30b861d1ab635148c19330a98704340a754c1821a443aa5fc1cd039634f4a5ecd6f1a7d52ee06680cf0d61521e0ed81d7290e34f2a5ccd49058a1aec8aa82eb050e351aa5bc0ed0efe336aa5ac03d1aed52ce1d48d4aa963055469e54af843a089c18d5261997e49823ddc4b90f76355aa53c5831d6539361e484ad128a52bca5685f71a921b0492f861d1a8a0b8ca53841f296213346a993d11c9a012aa58c0ed00da36a40718d3d03ca4982a53c5f707921ff43fa804b1aa6200c42e94af295a13346a486c10cb218646ad861d1a8a0b8c03888050eb641fc4a284ad00d6345ca538cdb01da038c0e481e321060b0c6a6525fa4be1082a57cd5b05363524a56c3b51a9552ae36084e4a953112c6a754a78116354c0448d47053619cc6ad54a5866e352a7b0cf6110f9497e92f8658a9474fa4a50c3311a95527e1e683cb1aa210d46a7549980d21dcc7ec880d0026118a771c0891dc5333e0e481d1199e355a431c4531ab21ae416784bb0c3e526443186aaa93b0a6c6ac94952937115466d54998c3e12ec83f90b10842525e0098d60a92b0b3c902518583a21e923ddc4b3095a354c6aa80932309152e2a58d470f763b022a5c4cf03e201b416e903106e603b44d78d41039a34f40c8841b1ebe152c1a294810459196e3a7865a8f4b1ae430d82c12926002c3d25493858201a4485546d8c362304a36548d8182355414d8d5129265254a468d4ca92b07740ea8d570aa234faa49c6b90b8211dc27184bf2923219440f548d9aaa0a6c6a883d900e607244a2948d1a7e074c0eb8d3d1aae15349f2814f02a6006c2f59332a91b15446ab81db1a7a40be8178d4a8c6b355430b82c11182251403a82e722da12b425884af1aa2356c6ab8073291e350407c8cbf1a9a3bc469e81ef0c692306000800b1181504604584ab22d918d621489450c6a185c039948d063e5044826875100f600dc0a781112665523e26791c0a91b05544c3810f0859522e1a081548f4b1aac3d282509ec30f246a7829b08923562403d1551a8d0a6e7b082c50f92201c14d54898392054aa43cf5f1a7d52163938d56a907251435b86b91aaa352416b8890a90302940e3547f862a4034a3ec05b026951ee2c2849c9be742146f94df5a8f637d423e8d54a8f711fc23c8d52a8f30d8c13b54778586450a659ccb327a151d60ad8146a8e713449bf863f00664712a38c0fd094151be02f8414a7a311e49e8546d859e45b2a35d15522820ae2a34c011083d519e1be81e906ed51962b3856b14b5339e0ac8ce6a8c716ac72b80e2a8c3044c0c4503b8ade15c461948f78de623da6bec569207526a626f85bc928b25244a2498b8d2a1604206936a931326a44c5855f131126a62b18569135125164978d7d1289517e34988689f471a647d149c1812602444e0545d8dba1b843214de582b237924a2c9450c9e3a8ca2c545b89f6150aa2cd02b0dfd515e6a185f71a9d51562d685730ab125d606a80d3012602444ba5453832e07faa28d07f084140ae048808f2055185634a8614a89f1b7418a45ff89e61b442ff9414a89b1a5430654298bc650a2782c581081a3c147544db3806214246d68db30aa5512e2b58567155d4a8e01a81872545512613e91bf288f0ae407480b4a88b3f1c9a8805b2861510e1c2856b10bd3a263418e88a8833f6c1e2543f85ca19e2a1ec4cd239d50ee2a88fb69f331a0c7cc48efa6f223ba81ad0350bf150e63fd87f28927124c6d154378caa292aa1ac693286717ac33c543184fa0a04124542f9db238f41918f2ca85b077c8b5542b85c240741308227062950a69f4864ca84f0d2c1a781ed2676053a770cdad1dc2154a75aceb524290cee372864d202a0b8419d8260a84b015405d542385fe0c52a10c697048a399a307c6970c1d437626990dca83f11b4901541d89a6132c687535783d64d5a67cc06500ce01ac67c42018b660802a0dc30f06f950667bf91209a27163c6894fe38de6162c7f150cf8df2433c39649c38796117c4e183f0a6cb01349b2541780ae3b1a790c66528163c821b3c38f05f20d9aa0ac5830a4d504e792861d1d9950461668254a40b12ec90243eb807e0f2c23e83eb00f5503e0e78772a5bf163c7c3883525be1ca2a06c6eb0ade217a0a6c14d0d61502e11c8b5316b219445ab5079a0f21b1a11cc23916a219545a742398ca6195c5aa404380860a5c11c8eeca81300e404c540782020512a02c10102e108b61168282a8071a4c6f35401899615444d953ff83d20dcc08153fd839a056c03b53fb8a72062a9fcc22d0ef54fde166884aa7eb0f342598420a7e70be41b453f1a2de38226d9c1eb031133ce0f7815299c736cc6798ce2a32f0b148cb508f9a92350c8478d46a1e707349f890f302854fc60ab8d4aa7df022415f93ed850e409a9f5c2bf05dd1fe63fc8766a7d3089416d8260a7cf07840e053e589920f648e253e3a3324f8617d835500b60c5a420c61b1aca1ee44208658a7bf376421093dd801a)) (q (ReplayFast.packedGroup 6 0x12a09bcd3d019603740a2826304c2051c9bf86170c5a0c7c6a8822719b6056c6a08d4b03be07940f18d3f1fe2355c6a68137228d089e6ac8fb3068e01440298d491a9e515c22883c91aaa1b04256925e828b032c00e8fb3028a009469e4145843a08946a382271a82077c0f18d3f06fe35346a58363076a0512137c4af228505166a38d431a920acc1438ad8826f1df43c2908b100a04dc109821d044a350c6a3826f050e0ed46a4413784c64dfc30b8d51013f12e44de404b9a82078c6a681e51aae012c0a39500809735040f18d4d03be34fc113822523ea351a012ccdb02b604dc6ad8147043a08946a18d47007a01e43a8875920b21f3c0128d4d0096478404f4025839207a40128ff1028904de66d815b0392453c4ac8fcd0002000c01e84a11a860b1416581371a920e946a34fcd82b625640e48fcd00f200248a44fcd9faa01940e489592052415469f82d103d235320a3c0dd04c618b46ac937f1aa2098418f86170392032c9a094191aae12e4a528d3d0a5226f47e68146a83307bc0f881e51a7a012c6a053419ab23ecc2258051256e515c4f251f586fe4d0204fcd59013e35227eacfd502b634f40f68d4d03de52128a7c4bb09623544847c4371aa93f566a081e31a9a0794a4249bd8a52108a4acc31f0fff0374a578260813f032c3168d1f22aa027a09bc04b1ab2336c6a680dd043a26f48968d510c5a356c16884bb2a1a453a025cfd5026e356c66d8d4d03920374032804b063e406c6a1803d27a609849f480790c7e084c6a38751215a354416494d3216612e46ab81eb28f234fa025c1371ab6336c0e487ff1a8600f481480791a7e1d443a981eb20b21fd46ab9475028614a40088d510c7e10c49f284371a9e354c0258d548fff04dc6ad8cdb1a9a25646a887ff224a355c3a881eb20b241ce8278d3e9fab04dc6ad8cdb1a9a072406f80dd1a92454c18f90730fd61f3c68d8fd506ba0a1439d86b11a8e18fc1b18d51211e34fc3ff81eb1aad454e66d8d4d058647d46a1803d28320a1c6a3876b018a354430b86731aee354a09bcd4d026e453e69f81eb29093dee9f480891a8d256606e863f22591ffe0e480cb01ba14a425c87ff05860b246a48d4704530a8417a413792b2072466d8087026e354430c81f389761cf209bc1f5026e058c0f9808712b2037c34d8cdb229e00cc114821d044a350c8e286411ef6405425b82171aa5453e080895901ba336ca8684b11aaa454c0e480dd19b647d418f914f085e353aa86c101010e072406e876c92b3037c06580dd01ae336c16582d1058a351c6a68d49044a25640f681e91a8234f469f815b074a454e6a1803d20521fb618f8260874b406c1d290b8897f01cc4a280e320620af417082d71a8e35146a4821922a609443dc87ed097d522e16784a9099e130c2648d571aaa354ca08859909c9498601781ed2915085e2a6906e804b08946a3821d1a8600ac012950d0c7e085c9308d50aa1b08946a3821d1a8600cc01580252a0e35442948d5709a632fc0f894f32382534407c550b844a351c10e8d43006600ac01282cb1ab6531465f8d570a523544a84c63f2a0f13448e254c58596356c15f8d49042e53caa51d4a30c2e4f4aa5ac1ed02a9528ea518d49203652d46a154a3857e153a830c94520c23534a6294a31a8d418616182d120c1531615f82cb20c335246ad80f7098e459a129c61d04a5153e9f48d46868f03bc16a82631f661c1c69e8e4d1a8252fc6ac803700a2014ca2b8d4b066235342288d4f1ab2355403380ef087e354425683c9298a1ff483f87f529a60fc46a38d871be90d068dd84ad05aa0d0403d803d2a0d0d060358751215a1fec210861722aa098c1338d47005e089c1a083470dca3534a6981c903ba07546ab8d3f0a9e41847c555079a86352c19b901aaa0b03cc6d4550389560f2c22f55018e4e356aa7fc7271a9952a636093d09083350ca2b88409c9b11546ac8451231a355421f8d431aa23934a545153928a187430d8d5122a6356aa7ec617029235541718d5b1217038406e8727210e355a0a4c2db1a8e022416a8d4905c6356c03382bd09621aec485400f83b2019c19181492106428c858800f04ad0526004800b029153de35d9100a97f07340e7905b9a7a0d046a64217811218fc6a8806b0c5a356406780cb019a031c10b8cdb01e203b4a6c8d551a82352425686c1057e0a1ca5f905e842f00f403d87512166085c7b88d48842f03dc6aa8217095a12c46a8863f1ab5085e0798d4101ee355406780cb007a185c04482171aa2416c03d87570f4653dc05f82c9059635346ad86370c7a53e469e815b0a52355c2d685b1040553e61a081552673043c99c54f780ca3dec4258d3d0396073c69f8d4d06823d7a10bc0f71aaa00f403d861704621d443ac904d10ba085c6a2863f0c66356c6ac86b70cb210c4a2b4217842e0b1c12854f381ee3554a7b80ef19b603cc6a094f31a8a0334a7e8d5129f2098aa7ec0f31a8203bc66d815b039a022403288890a5244846ab8751215a212ca6982cb1a9a53ee2cd8d5aa2c345842d654f98066033c8e254f7895612b4a7acd5327ca3542a79c15b039a53c632594ef9a9653b61d48d4ca9d7056ca5854e98a5252c2a73c7fb29421dac0628d5129cb185c2115103895e440aa48cf8d292212c46aa5491858a16c47c68d550d76) (q (ReplayFast.packedGroup 6 0x17ac3724641a94a43ca31cc6390c821b92881c00f02a5118615e802f08c2440c13051739aaa41940788d4119b6056c8925103a2e6356c8818d5108c2030c07d800f063e0c1c8f086170d5a419c088850b1a7a16bc6ab91470f0a20144de51e188c20af48c1c02f04c545ce23082bd005e098416891731a9945d60189508a2071184881814708c200c416895091ab545cea508460a207118415e90f3805e09824cdc99b1aa5226e44d8d3ca0e7098c833c63726bd11866a282c71a8e0b346a6907306e6419c1678d5b001e11846ab8ff1a9c6142c2d744619a8a0b1c6a382cf1ab619cc6a982cd1a9a41cc1b98d3f06ba008c7f88d55018603ec29e899b0f2a20342318461079a421485ec4311aa141ce6a282c11a92003c01482bd20ce0b346a6802301c60b1c6a3802f05e61dea833c0231a8a3fc46aa82c71a8e0b046a482cd1a9a0b3c6ad82bd01f6003c2698d5720ce0e9c1d7831f060e35041d486710b664cec1a290f31a79419e1678d5b099a354c2688d51079a134c6ab82c71a8e0b346a680c301f60d741b98d3f0a7a266c3ca902f901a118a7f8c2cf1ab6003c26391728fc71f8c4cd4fd58ce6351a7e6c1dd29120ccc6a64f0983b6075c0ee8d3d1a7e40bc6a64da5829e34f2165c033238a4f94a8384cf1aa6356c0458da51a8a08946a382cb043a350c6ab843f19b600f413781db03ba34f49308d4c9b4b022c2678d57042601a4167843d1ab21adc1288cdb1c9a35044acc1d12205094630d82cf04a21ee4410948a900f0c8ca774631896212ec25b8d551aa2354c049889080230764033815b0c6201e43a890ad0ff641640a18009002218946ad94731aa212b443e94d30c2e201a318c1d900ce00040038003007a050c6a1878520ce4504402861710fa354431f8d5b0c4b12c4168908287c335341acc1d91a7a0754a5e4341801e053a19dc4bb0c3e1082113cd51044e1864a6e42738d3a2292113cd51079212b4210907f1036229435b94dc842f353c6a883c9095a01ac049800f0996089c6ad94ad1a82085c03680ef29b2459c8b782d71a8a351c6a6861f039e5144a6942178126132c1138d5b295a35046a88d4f09ae003c66d845704e6185c30f8d4522820b548b391bb1a8601848aa91f104c6351c017803329e6085c1f08d3c84e70f24256806b113210840ad88051a9634f41a08cf31ade35141998d3f059e3534043940e844f132c6a88d4f09ae003c16c94d908ae089c12bd4ad1a81089e00784cb05b2536466d84ad044e185c44c815b1a7a01bc8878cf3003600c408886252665089e01f84ad0ce6166c6a38d4d0112073c164914283e70b6485e416d82da0774a77416d897601ac165808910961d440b681f30c3e35148a0822683e7022416581f282db01ac86890330ee62014007861710fa26f40098d3d02a60c7c12b94cc82d70b5417a82850d3646ec20b84cb028a354c8a687fd211620240b5863106b2351c165920d0e8609cc1ae839102da353469f89af06750d662658d53229a20143ad82a1044f1dfc6a1416ba2aa098c6a38213059609c20a2c617028a351416a91f105ea51ac34b866506b2352a0a2c6170c3e3c246ad4025801e0af416294d91a91003e0a28d55004a12bc6ab800f044e336a012c02519b6003e0078137887e3542012cda51a8200946a28137010e00040048d3f03ce07a469e8d4d02b647940b541379b4a35040a28d55026e00946a281c9044e45b46ab82cd0b6635344ac8f9fa24a1d5c3d182029b4b04dc0128d45039239340ef81e319b634fc6a68087059a45b209bc00f1aa204dc126c43f19b504de7cf80251a8a0b341268d4d12b2369409b4f9f801e35440128d45039210f42188d591a9e1ffc01f8d5b22860ace044808b0566351a007c0251a8a003c69e81ed1a9a0b340a28d551f3e336c2568d730c3e356c06f80dd29b53e7e0a28d55095a003c69e81e71a7e021c0e480251a8a01a40f68d4d059a3746841907f1f3d003e0a28d55095a00946a28069039237446a0800f0a52355c0f881eb1a9a34fc7f882cd0646021c84184a120fe056c66d8f9f88aa112c6ac91751a9d003e0a28d55095a00946a280690392003c6a681e91a7e021c7cf8fcd210641fc2114fcd9f3e05146aa8dd11a82003c6a681f11aae16cc256888919b600946a282cf058e356c6a3844b0846353c83f881b09c219cc6fa4f9f828a35546e88d41095a222466d80251f3e3512007c1451aaa37446a084ad1112336c0128d45059a003c7cfc61d29b937460a28d55095a00946a281df03ca078c69f8d571a9a14a444e4145828a114466d4145828a1f262278d58828b1f240128d45039210dc6a8861d27be0b346a68959028a369681e912492b3078c0f68d4102b634f23ffc2cf28d91f2611383a59aae12e41bfc4371aa1089e0128d45039207bc0f881e51a7a089c6a642b38ce6354a113d1e71a8105160e481ed03d207c469e8ff11f3e355a09bc1e303da07a46a090731a79009601294a50ffd009601284550ffe04dc6ad80cb1ab20acc6a88619028a089a159cd590ffe04dc6ad8d3d00ce0374a578263068e1c1c31c8d490d72352c6ad82c50392037c198832f1a9a369437288a10f9237446a987271aae085c2a6843b0cda16942e084351f5d051ea508d4c828b032c8c1404b8c66098a012c1371ab634f466d8fd5004a) (ReplayFast.packedGroup 6 0x3c327863905c6196425484ad01c63554832917301ee03c46a087511a92336c82c904f02b60c7c8a94659868a09340b1864f0c720b8c31b8d3d03a6021c6a8806708c203ec018801b004600a4017800f0ede3f2c32c91471aae134c2d7850b2666098231cd36728ba190c36f811686cb130c6aa424d86ca0d1469e86391a8a0c8c6a68d4b049a0734420c3ab1a81093631c824d1a891ee61d48d48849b10fc66d824d0f72185c23088c122d918e612687b906ca0c7c1a28d3d00ce00bc31f86330f264fa41308d5b1ab235246a382e10d7235340ec91310f9e4faa126c24d09520d9418f83451a7a008c014802f001e18e40ad914f1a82356c8208d450646353417294cf01c518e6892807509520d941a28d3d0ea2413421b8d55291e18e46a28323108235346a583a901f121063dc861706ca0d1469e8023001e0c8c7608d4d2062351a3dcc0310f7247123ffc75722491ee61b2831f068a34f401780e10952133c26882691aae356c6a281db087e336c3ff86ab887a35621b2c3451a7a019c23083650952133c26484c309a2355c6a98d551ab6076c0458773104210c421e8d4f1ab21adc9e8436586ca3f2c3ab843f19b610c4337cd171a9d18e625891751ab512fe03d8005049d0d961a28d3d0062003c3378d4d0d5603040ed81cd03a6355c6a08d3f022604541b28d45238a18e42168d5520ca356c21c84bf1ab118e631c8d4908c200c400791c50c2e10b412a8d5b0f721aec410916086cb0b841b246ab8cde35341a28d3d08c203ec01880230052050c21f91c519b6185c0ad8431086e10f46a08d4b1a9e35546ac90df007e523c6a486410d8235148a1833112f519be1a28d3d08c203ec0ec8143087e336c0ad8431086e10f46a08d4f1aaa3564a47803f0c723524360893b228519064608fa08c730d1469e806708c200c431c82d505ae0b4c6a28d4d1a8e07640448641210518e61a28d3d08c203ec0118029001e038ca6c80f319b635040ad81cd028612847e580010eae01e21b2c0290046003c07183451a7a00bc0ed81cd03a6355c6a08d3f06ca044c31c82628cb300bc3f64641a16246c44c94631863e0992229c78f21620864191824e868b0d142298d5b05c6351431882df1a8e1ef418f91028c630d142298d5b05c635140868d3f05ca353416f8d4706c60864230925e88a70d142298d4905a60b546a38d450c621ec432086171d81190631887b1068a114c6a482d51a8a0b4c6a382190c8235846a84641868a038401891c48c63043469f834508a6352416b8d4d05a6351c1b182d51a8a086423091f488a7114c6a28d4b066e440a317d49d10c63552229c461003600bc22984b1097647846aa8d510c2e10bc21d84391a9e336c6ac86b91a2e21043ac87cf10ba0bac862865888a701a43188345021a34fc0438111021e118401890d10f9e40cc3178d4d0c82336c45086b90d7635642298d548c8318c40868d3f010e11841a280e10062003c3208d510c3e3e8418f81528c83471430b916c8c5f038406682dd1a8e08646b0862f1aa118c61a280e1019a043469f8111021e11840188023005203040eb81cb03aa355c6a08d4d197e39341708d5b19b6351431792051aa118be00784bf1ab23f248e243458222043c01880230052003c3208d4524c2038c1a28d5b0cde354c9a08d510c5e350407a95051a9218c48e2948d1f923562318c0290046003c93080e30c5e350483283451ab654146a486bb096219046a2810d1a7e021c35594928c5f0d146ad80290046003c355862f097a12c43188d571aaa3524a48923f22511aae9a08d510cde1aac6a9462f821a34fc0e593411aa219bc6a9862f0d57185c9f2462f8c823514034810d1a7e021c230800f24c2434443293411aa219bc6a983451ab643cc6a68111021e00c47718d470cea1aac37294831ab218bc8e25341868a356c8798d4d0c8235140868d3f08c2187c25d935f1a82072c9a0535f9c9a1f8e9028cda8cdf19bc6a883451ab612dc22c800f24c243cc6a686411a8a043469f811108c203ec01891c50c2e1f8ca2a8d568cdf0d146ad86411a8a187c9af4345a4c21ac4007810d021e04448798d4d068a354c30b842d26be35421a2c66f0ce60d14372535fa1e635343208d45021a34fc23084b32682072c6a08e4d1ae6336a9a0c0871f420c7c8d747e380d2021c0eb8fa10ede0c7c82887e2868b0d148e6502f879a40bc3b9533b875e3502930d0f31a9a49846a583332911498625486411a8a01a40868d3f010e118486890830ee640cc83f880d113e356c93084c91aa2187ca4b84a9084149860868d3f010e118425486411a8a01a43b9880d113e354c6ad84a9010e11840348773101a420c83f92610a7a355c2678d510c3e0f3421052618952118c1e683cb1aa247962188d4e913f12a426884d3099a35446ab889f1aa543ce3208d4500d2043469f808708c2075487991e50952134426984cd0ee635446ab8d53101a227e29e889ea3cb43cc0868d3f03aa19046a280870222043c230800f23ca185c2168d5124c2351ca7086731aae354c25c853d29314986230821906c63b0492fc7b123eb422c13b51e58d6243ce6ad90f323c9479e9ed8424a3cb52148f080310dae354467986411a8a187c0868d3f010e11840ea831f1f41478625d84b729e943ce00790f30e0e054a879c111021e)))) (q (q (ReplayFast.packedGroup 6 0x3b8c7ec8d47042a0dcc7ae8d4321720a148138d488567185c30f94fa828f09346a883451a7a04546a2806708c20c8c0a38d5b0566420c85690b1084a18746ac84a1897e526a212c461022a3e846a24147828e04546a2824d1aa2118430f8fa1068f0d0c6ab84531a7e008c014800f0116354c265855125fa038a0a3c3431aae114c69f800f01c2051c0458d5304ab15442d74147822a35141a28d3d00ce118484190b1028e356c16f87bd1a8d051e1268d5108c2187c12a41158686355c08a82db1a8e022423083451a7a019c1708d4d03b21dcc406814701c2003c2d7414788a634fc1268d510a7215449068d52822b04541268d51068a34f407d802f2306185c21188011f96098418f8973028d045621283431aae114c69f824d1aa20d1469e8461005e128409e81151ab60d1c66d815b1a82171c31c8d530f761d0a08ac4531a7e0454089802f20e5128621284531a7e045408983451a7a118407d802f0c5e336c7268d41039a0d1c6ad9067056609a418f84a0868f114c69f8115049a35441a280310036008c014802f04c2098c99986291ab20d1c14d8d488c5f0d1469e842508c203ec017862f0eda07646a6802f0cb119d626991c08c73132ca1d462f8686355c2298d3f0062003c04580011aa601e4265855108ea1d6c2d38477104216c427044258686355c2298d3f068a34f423080fb004600a4017800f1aaa34742628d4101c607340788cdb02b6170c2d385511aa6022c3b64343805e18bc6a2863905c21fb43178d450c720b841a28d3d03b609346a8852908a634fc08a811308c203ec01791470f0a20148518089011600346a38d53084a185c134867506861b923ddc61704c518e66a6824d1aa203ec1a28d3d0c72076c294846121460acca8046398c5e351418f83451a7a076c017826529fa0982318cd41075e3532317c3451a7a076c1268d5100ce11843188cdb0c5e356c1598dd08c5f0d1469e81db049a354429484610c3e18ba318c3451a7a076c1268d510a521184317861f1ab60acc1a28d3d08c2076c6a5824d1aa214a407d8fbd2146056c1918d4107563532317cdd927ba1092229c24d1aa20d1469e806708c2021c0e986311a8a242c44e861708a6355c29484b90ee620148f344538c723534014890b1a92114c011800f113e038c3178d5b0c6235141a28163049a354469e80310036201c25984ad0f76354c8328cdb1a82220418f8cfa900f18e46a6802908a6008c007889f01c60d1469e81d3010e019c23080fb220a412c4cd831f074e0d7440381749337021c3188d45068a34f40e9890b113a185c2308fa08c73242c6a486311a8a0d1469e83230c71242e3178d5b0c6235141a28d3d03a6021c1268d5108c203ec0118029001e0b6444f80e329b203cc07b8cdb1a8235540ad84ad1a96242c250489f8c5e356c1a28d3d03a6021c1268d5100ce118425484cd09a61dcc6a98d57100a227a44ec62f1ab60d1469e81d3010e09346a8806708c23bc43b98805113a13342698d531aae227e1e68529083d22761a28d3d0c62351444e83231a9a0c7c22981630062006c0118029001e227c1a28d3d001e058c3178d5b08a6227418f86311a8a0c8c6a68fc91aae074c230808700ce3bc4882904b01f6003c1d3867306ba266a7e4c029004600c400d83a7253e3fc41be4ef1868a34f43188d45113a0c8c6a6831f08a618bc6ad8163049a3544018801b004600a400784b31aa633ee339889f874e4a7c8e6489d9a92114c3188d45049a35441a28d3d004600a400786391a9a227425484ad0f76038c8328cdb1102350244ecd490c7235343178d5b068a34f40e98087049a354423080fb214614a43e5c59b1aad18e6229862f1ab618c46a283451a7a074c043824d1aa2019c23080230052003c31c9105113a1f2c40485291a8e355c44f80e30ce6354c1e68463100f14e497e4639849a35441a28d3d004600a400784a9095a038c6aa80f120ca336c7788d4088a718bc6ad86311a8a0d1469e81d3049a354423080fb001e0b9416f8d4d1a8e0c8c1b184530f9605d425c84ad0a72355c6aa85c3217518be1268d51097618c46a2861f068a34f40e9808700ce118486887732066201431c88071a9218bc6b08cdb00260014212813f20a9201e1a28d3d0c623514403863892170c8ca764865a29a354a31cc24d1aa212ec1a28d3d03a6118404386311a8a187c7d0463182c618e4432802f12160b6c1708d471a9a18c43e5490b8c72460a432c24d1aa20d140118029005e003c25484bb0972356c6ab82e304d2038c18381170a164bf231cc02f0c72218e1708659a942098231cc6171a9a18e46ac86290c5a19641268d511ab612ec1a28d3d03a6021c033846101f6008c014800f0ee6428c40285291aae218c4328d49230e11546aa8cdb229a354c224821690cb0d1469e86171a9a18e46ac862d1ab618a432c824d1aa212ec0e98461010e03ec85188630a52355c01787cb1a8e21941ae8283050a1a4ca0e824d1aa212ec1a28d3d03a6021c0338461001e417c35d94d70b5921961a28d3d010e074c230806719f51f2e1a28d3d010e074c230806721a21fac3e5486383a605244858d548cb309346a88d5b09760d1469e81d3010e019c23080fb006200bc18f826127d244140708d4720960d8c0ba853920dd18e60b1824d1aa20d1469e80230052) (q (ReplayFast.packedGroup 6 0x185c0298d450cb245046a1803d044e354430c8d5b00f6133426987511aa6355c3fd93a71a9614a4a6394e8844f0b540068cdb066e0d92029c025128a003c30d861d1ab6354416c9150804b00944988d4b004a0ea40068cdb00e235140378d3d0c9e04540078d4d06a6076432594eb04ad00960128d5b128a003466d800f044e3514167805301c60b5c6a683411a7a0764191914f0c81089e1138025128a193c0079167095210ac6a8945d04a6355426084c520c2354c6ab8287203608a46a14287801a336c04587bb0e79094e0068cdb128a04541148d43203608743838fb51a9e220401f8d38844f25140068cdb001e089c6a2865905aa45046a182291aa2224419b8d5484a340541314229801a336c01e84a9022a003c6bb807b1aa61d4426587fb1aae108c4de94c929d1089e0128d5b001a336c00782cf00a645bc6a38ec1209a1d441138d51097635ca113c00d19b601ec01f90a51a9d014e1678945001a336c00780e1095235cc6a88891099e13246aa8d571aa61adca08825103ae077410c8d3f1a9a351c1b990b9042a350a012c945001a336c00781f305b2355407184a909a213342698d511aa6355c8a6808b100641fc40290330eb6014c6bb803d1a8645040128d4480a7003c4a281f31aaa003466d84cd1aa613446a8914d100a1d6c401903320fe022c2698d57095200946a2863d00f6003466d8115000600fc01e8d4f1a86406c10e8fb5063e0cfc44d4025801a336c08a800f21fe094c8928d4d063e53ac99d400d8452185c0068025050e3522012c227001a08a430b843f1aa200946ad84551ab22514036800f095a1b0421d82e301c613344038d5310360f34a28400d845200946ad83d11a8a18f431b84551ab203bc6a480f11aaa1b0421f8d51095a003c0068d3d113e52ac40f87cf114253e46a6400d87a2351422a8d5901de35240788d550d8210fc6a884ad0452185c0358e4d1a8201b408a81cd0a9652ac40d881f102e41fc3e784211102108c450800d079a353c6a6884b1aa6014ca85934a8a9703c46aa80cf1c9a350400785b10b6616b46ab43d1887e354422a8d5901e2355425680ef1a9208a430b8e4d1a820b042a5869e845310fc6a884551ab239346a082291a8a18741e880ef01e235246aa869f058212b42a5c89f1caa4f7a1e8c43f1aa211546ac82291a8a18740128d5b128a39346a0806d001e0f4421d8d4903e60b644858d5501c6354c25684d3079a355c2108fab114910ee6a2843f004a356c22a8d59128a01b4007843b01c6131c2508d54887711546ac843f1aa218740128d5b05be0b946a38d4d1d823f5c45043d1887e354422a8d590452351430e82871a921b041134287887e35440128d5b08aa35644a28e4d1a8201b400781f305b2242c6aa80e31aa612b426983cd1aae10842d9907f103613842259084845300946ad8e4d1a820b8c9e99155266244b4a5f8d47003a350c7d98089087e354403584551ab203bc0788d491aaa0afc14384ad23a504de01a83d107b210ec6a7402588aa35640128619026d0096012822788a2355210bc2d3045100960128d5108aa356414d8d490d6e39346a0844b1a9e2204113907f1aae206c10b843ba7a2354a012c0250986355422a8d590d6e10ac5aa402588aa35644a2800f004a351421d8d4901de459a21dc0251a8a52bc7268d4110c635340e7843b1aaa12c422a8d590d72355449d8937232d00960128d5729fe12f422a8d59128a39346a0800f230a352416b94d8804b11546ac8945004a39346a0800f0f4a03040e781cb1a9a34fca41854a8f4b11546ac87b11a92453c3d247b188aa35644a2802500da003c077916f29b2351c16b8d4d0f620c8c40047b19d821ed43f487b11012045400787e7072e34fc1ae8f8b0a7215446a984b7293e118a31ac63503111a7e16084ad0c3a52ac40d907f21621a7a485c4cd05b2536244fce4d1a8204542d9889da21e355a440c4ad22b5201e7268d41095a134c6ab84550b6652ac6ac44a19aa23514160806b09520454007949d1ab613342698d531aae022c1e68f0927be434442590830c3a40cc3a8907f1ab2107ca74831f094120061a08d3c8fdb356c2668d5309a6355c045806b095208741128d431a8e0afc9f687bb290d01f66a486c104c608741128d4300fa351a3ddc1db03ba416a19bd1411a8600f419b84d10992356c6a982cb1ab21adc65991e485970b2c0254337866e003c4b5476d899e10c46a791c527ca10f401f802d1aa6356432c8d490d8232ca32cc00f066e459a31ac35d1a350cde8f880f31a8203dc6aa83319a960c7c19b83311a7a00446a6462f89ae0b0403286171182212c31a84b11ab218ac6ad462981ee17ac07084c105ea343c152867e88c317943094453828e355a212c5291b490e96171862d12d50d0608a8340868f0b5432c43458d260aea1a1c4b700d6022c08a800f109607646d242b383a24432126c147074907ce07b81f2828f12a40079086822b00c41268d5108a634fc08a84a9097212cc2568d571aa635542a8847509d633d208ac24d1aa20d1469e81151a8a0d0c6ab8147039a3504726867519b652546ad4147822a35141268d51028e353415982d705ba0b946a48d471ab6022410c861f1af10ace1a381151a8a051c6a6824d1aa20d0c6ab82b3022a35142298d3f068a34f40338461005e) (ReplayFast.packedGroup 6 0x3c246ab4025828e05246aa81371aa201cc0298d45004a003466d800f068234f40ec81d303b6353469f8d572062023c65f8d471ab61aec0a0813b1f05050609b8d5100a635140a383411a7a07646a6800f00e640c46a382270ea241343de814113bd089e006912519b5051e0a381371aa201cc01280531a8a0b040068cdb022a003c12b8d4704a6353c01f8d1722861d44045800b209a354c12784c9063e40c4113425384ae351c0488147026e3544039802500a63514160800d19b6019400782532106022c6a984c901c60b7c6ad82770c2e230213bc1371aa2014c6a284331266186c6ac4257828e00940298d450582003466d80650112420c129c00d19b642b468b8d4f026e42f20a4c13706fd051e09b8d51028e355c257908e828f04dc6a884311a9e05240a38d548293003466d803f018204dc6a8802500a63514255807b1aa61d4431793e482770c7c08a800f027652c209bc1371aaa052408a800f199e35040a78d3d03b6355c0b5c4c52381052609b8d55004a014c6a282c1001a336c0a486171ae612e42294149826e355401280531a8a003466d87c90c3a24cc9d68f9108a504de20b802500a63514160800d19b6003ca4a84a1095a356c6b98617026e351c04882df01c601bc69e8149115e0016032884b2106450c8b4875121620014892813f049d05260ec816b1a9904de0298d45001a336c01282c1095a35cc30b94951ab6105c2508115026e3534172814902d634f41c6808f1a7e075c44e416b83b61f2a0a4c0531a8a086404484ad001a336c01282c100ca0454007884b210645a43a890b1224a093c09f8da4826f014c6a28219011212b40068cdb004a0b040328115001e0d6484190b104ae093a029c05305c6356c01282771aaa1aec25882db1a8e02241708d4d057a034c038800d19b6045400782871a8608740b58d51026e355c3b6861704be055469e81d9029104de0068cdb00ca04540ee826f109600dc40b813682d712c40068cdb053635640b5861723da094c0068cdb007e11246a7416b853605ac6ac427780a6009416d8d4701120b846a682e31ab60af40068cdb04ee1ae46ac8439088a35446a784bb007e01ec8a1875103ba07540e783431aae34fc6a08d530b9618e213bc2bd05c6356c16d8d4705c2353407082cb232a02240068cdb00ca003c85987ef109653540ee81d51a820e446ab8d3f0b9616ac13b8cf50a72004c9078d5285970af41718d5b001a336c25d8d51085e353c8e18d16850f00f403d875121663dc2129d4cb228501f61868fb480a701c400780531aaa41ac6a9825300fa3542129c0531aaa01c400784c301c6251421c8d5880fb014c6aa8071001e01f46ab84c501c625143e4414588ee117a03ec0531aaa01c43e48025001a336c007894501c6131c6ad8619058a3c247ce405380e20094173800f00a635644a280e300fa35640a2842b1aa10516012829b0d5a356a029c02500a635440a286170c5a356c162816b8d7605ac0068cdb00f600dc003803f007a21f46a78d431006182410e87cf04920a14175416b801a336c3a887fb1ec105160298d51004a0b9c0068cdb001e44b46a1803d00f61d643e794b904c61fb44b540538c660b2a012c00d19b635240128d5902d605146aa80531a8a0b543198336844f094c6a640539a9205ac0398053001e352c143916f044e12a426784c909a2350c6ab8d531ab608540458d65059e40cc19f8fd8850f352c0a28d551a9205ac0398053004a35640068cdb00ca003c6a38089058e3b04858903306620a1c07184a9099e43446ab833f9f9a266469e428781260a1c49a43319a8e02240068cdb00ca0b6416b8d5b1a9a0f8431242878c4e18ac33f4227842e35220b6c03f196505160a28d4882d700946ac844f02d63544029800f1aaa089c6a9816d1a8e02448b791671a8a01bc69e800d19b60a1c3a182cd29dd0a1e0e681d90c6105b66a88053001a336c6aa82271aa645344019033050e3514163899302da1d0c18f94891a790a1e135822702d600946ac800f23760e9433f4227844e355212bc31f04a70c8ca58422782d6003c04991671a8a354402982531ab60b64071806f1a7a3f540b6c4ad001a336c0328d4b075235341f0832329a642c44c9416b9aa2089c2548053004a05ac6a282531ab6134c266816d1aae354c83f808b21fe53ba129c2cf001a1f8a0b6c00d19b61f2426688651aa905ae8b18723004a3564a35862d1ab605ac3148d5482d700946ac800d19b605ac6ab816d1a8e4fa4a56822986623502113c0531aa2003466d81451aaa089c68f84cd1aa64534402875b00f600f46a182ad0451089e2548d51001a336c02981451aaa1cdc4bb8d5b1ac235141138d530996355c0b68d47137208a63aa8d4a844f12a46a88053001a336c0a28d5512ee1cdc6ad8d611a8a00946ac845902d613520a2c0250f91014e0298d45028a347c6ad861f1aa200943554145804a35640a2843d1aa1051601280531a8a1f246aa82851ab2003466d8115001e187c25681451ab6355c1138d470ce60a846a98d43007a01ec3a887fb084a4e9a113cd57001a336c0328089058e0864a598d4d03ba42da029c0251ab2014c2278d5480a7185c0128d5922aa351c00780531ab60b544b582271aa2003466d816d028a355a029cd1f0d2651aa012c00d19b604540078945004a))) (q (ReplayFast.packedGroup 6 0x1a34a2147c788da3b84285813500ba015447847bd8cfa19dc16f86b08f7721ac36142cb8d3a0b2a3dcc26705c20dda3dac5931fdd08be140822e84a30d341a782e104a11ec616b82f501963c523d2ce931c42056c68c41a7834e3b7475c4795a446213a230c68f08c11db617c88788e7b12b42714737808a0fbc3fc809a8e5f1764366895d0cf11c4e0a386df27ad0d467588ebb064638720a6c2e503e21cf40e184d30f06053439b873d03860e644d7859b0e0e0d4417d86e4829b1cf40e1814d0eda032439e85891dd2018c39786931a3e1c4c1e2414d80e601c40f882e509a6166c0a687070f0716bc0c083a68edb0e2434d864f203225023b5c4ad11111d8e0e681fe8e7b15e42bf91de8e6f07c465f808f0386244c2bc90ba8e2b05749b046ab8a0611b47708526816717940a3869508c223c402b82a701651a7e39893008ceb0e141c18b768cdf06240c781eb0aa51966699847b1a61192e1368e448c83007401781348c7f04b409385ec8c7b130423a4639896a412231bc07b095a26d231ac1c300aa0702319c05b00ae0712318c6931dd118be17d8ce5250918b671b824504ed18a6083818a8c4f041c0ef818a8c23039c304c05501690a6e391829b1d860c6a2dac5b50e29172e28585091f4916ae3488cfc8a9f00cc14182df238d152e2f981468a4b195c80c44d586e626ba25fc02f00360922250c3831ad5114e349827d0571111626f86c28877091c7574347825a0d1a212c12d1d5d108e99a831a881f373430843e187da46821e8c40f22fd0e962f1865f257d0e469f093b6871b04b418d437f8d9e15bc7284365a1aa057c3c3888c86b315c4342881486a73cb477a83631d050d1e1218eae868715bc08f8e5086832ea45d084df17050cfe04984cb21a50ce62c59134866f38e46f481591a4d0cc66228689192d0bbe63b8593191d0bae96e8c9085c70c0c7f242dba66219e216ac0dd04c50b2e34186510bb61b0c43785f88543133c0b9429b87fe104c2929326850f0e1434680970ae21f1a13bc6970c25095e27d92f684a70e3c17c813f111d093e9a1838f02c63a5c3a7424d8dba1b6c098941506360f949b7422988865052113c4f507da15b428942258036049c95a41498d2609f433e414788da37e20a1c24302660c6a059c0b301d63f9a008c0ad00223df41fd941482774acc6338c6c826f1c8438f849d094a045607580b281871a644df40538dc21b641a5404b895e07744254007895e11ec29e81710f2a4144406876308ba001c04d403d80b24d2a012c6b1099a19f2008c08d015a3e9a007c467001b1a44687400b891a44f2002c00f063e014c6a283411a7a0014012800b2036350ca62854e8017003c18f80531a8a003466d804b000a00946a480f9058a0afc0058d5b1a8e35443e480c52946193c31e8d871aa5003e0298d45068234f40068cdb009635040ad8005004a045400780111a920afc1618d471a9a089489280c10ea23c4c69f401180a6351400283411a7a00940088d4d007a351ca628d43043a0d1a01ec0111a9a014c6a283411a7a003466d804b1a82056c0128115001e08940608d3f205200f46a1905305424ea2008c02501ee35540298d45068234f40068cdb009600446a040c186e6439c7ae8f8b0af25202029cd4b000a0b346a682c10f71012e002802501e635241618d4d057e351c1628d5b0582351406183411a7a002c6a8804b0ea2539c29486751aad012e01280f31a9200141618d4d05823514a5b94de801700141618d4d057e351c1628d5b05823514a50876a800b009400294cf000a00340058025049a03e2005c00501820d0469e8025001a336c07b80f31aaa3504005815b29e23512005c00b1aa2003466d84af0962355c6ad863f0ed9002e25684b908a63552002c005001a336c1a08d3d0016352c0ad8840801700141a08d3d001a336c0328cab0016352411387510eae1d6402587a30f9e350417482ef039a429c1018687109615ac1c280871ae1012e1d58d4a801752cc002c00d19b601941a08d3d1a9a076400590832162212c3a880051a8a0c8c25f4005800a003466d804b007a350c10e8025019a0982025c3411a7a35340ec800d19b60194005884b0ea204ea005c005068234f46a6800b1a8a0c8c47d400b9ef600161a08d3d1a9a076401280c9001a336c08a831f000a35140298089011600246a38d53044a012c6a793b31a86002c8328d4102b604da005c08b1aa600940438d3f0012000418f83411a7a003426b800b01f204ec3a89059086235448a38d570283171c31c413b801a01ec66d4137828640f4890404b80a60024000831f068234f40ec8025001a336c0258d4901e635040ad914900f1012e02980871a7e02246a38009063e0d0469e81d9004a003466d8115001e012c8328d4102b6050c87a878303261fac31a404b82761fec0a087590f9e012c6ac86c105dd012e1128025019a455402581368283003468b8cda8277003466d87511a2d014e1a08d3d03b2003466d806510961d44029866e826f354430b888080a70d0469e81d9001a336c01280c9018e04546a5832f0672014c6a1803d2285014e10e8fb4801700940068cdb01e608a2002c31f068234f46a681d9001a336c0298d4f0862354400280010016332c03d4053807e345c8a18751001641341274025826e35440a38025099e) (q (ReplayFast.packedGroup 6 0x1cc4a0802709ae02d41aa88f90dea3e044468849088614dc49285130ad6157c19b4513922a24944a088b70b7a3f840fd858b066f236448e9015294d02d60398925004e035c0648443016a011c48a8211209e0ef476f8842816b14dc039c941004e245445b8f85110a209427589070e66032400b85cd0ba614c4487856d08b6089c77e88d91256046474a92a4804f01cc0368941066e1ccc01384570a620f94487891509ea3e1444288250a263f7c28b855d0ada236408c8725120e083c24d87aa804f0cdc06d8027016a24ac32f859511ea1c8c2b984750bca1ef247ac733115f1a3c39245958d2a3e5205ac941066e14fc49c86830c9e1ccc37389070b2a0d544b68ffd110a221c05a820f12c20f0c2c48ff2816b241c064801711b202d42b893b9103e23fc72888f48b2b22bc824859511b23e647fe8571046222146b98fc711fd22be1f686ed8a62243a2cac6ed1b6e25b219bc941066e0d5447c88b70b233e04441888d1f0e20b442490530a6d0cde2c8892500de01b445b85370802148c483833709be24e22c8c06d00e6115c3278925128214dc45b891526ea2234424904f06aa23e472385910262505428189a31d7224722c8c8b726ea223442488af124a035c064807100de01b446c8211202207ec6ff8e0d0b2216541b28e1319de0b040249142a0a7245449280db01ae16b46a18c770b2623fc48e901123ee2362827c8b7124a011c94788d8a09b1a249bb50498e6642226d5c47908fe36aa7f8cff1063541060988e270dc650524d1c0d701b6140c2d381f513453f2e06c80c90e4a466c1e24d919f96364281ec6fb071e3bea819cf871a8140c61c48fd4a05b04649dd5029855e0bd2759c6930cf133ae2ba8eb29347268c67550058202401280dc4ad083d40560988536a01314e423a50058a7205c27f8c6e30a4d3a6634987249c5f02c434c82ba9bff01cc03785891d3216cc6ff8e2e9fcb08c475749738d1225ca7efc56f1fb921ae2b0886a9faf07440ff4fd585fa4bea023c131008e50527e6c91511b2243c2b78efc9f9350c47044fab8aca4ee27d0c5ab0dbe3a2a7cec5db0ca217e27c9c6e319ca3e46140837c86eb0174962422d8dca0dd4116496d8de61bd44b64f7b87020e0c53b49a18dc21b743718649134251727b0c0e1074d3d7623d88729e3f2b042ce8ab89e33023c90c4f1588fe01141e4888128720fc2789c55105c53c2604390749def1534265934885c70b8c1bb8f8a9de3023c7c98d630c51390e2d98e429dc73a8c29b4edd8d1e1e6a3bec77d0fea0fc2638c6e90dd631c2765c70b0a6d3b0e7be85269c9701ac25d90809ac71b94672c50b0a1200d2325c3df19c909b6136864b1ac611fc7254a9995322a9c54d91dd19653b0625886bb09c935863318d609d77179475acd570f793a5e0a484cd1c453a0e0fd8a969cab15a493942c7993a164c642421984320b1c1384dff9e3e14a478c4d3b9a76072c0e98e0c9a7734ec6ff4de58d2617cc13d86789a4337946904e5184fa46d26aacd55154a15ac6264d7f9a3a35fc0a84e4d812247fa722c08720c5390e25582b3225d0dc60f4837128c138767f392b91d15386e7ab93af1db12ad655a856f0ada2a9a6f4c38516d535a604b8d689bbf140c28581349bb312c4a7b4dd78076057403c4dd181120afc84147c18fba00fc3e04db3933a45c49d34da5894646ac24e4d939b2631543468ba49b271a2c3448b829b0f1a2c6bcc68915b535de236800c9ae71ba434193b886d31f6c41b83690daa3e3a6b2c4df0d8d3586201858c9ab7133423a4d5997fa1a246134d578d5e343a3efc7df27e535562b48571159d354e34e84449aa33e1c8724d4f9bae345470d4d4d8dc20c1c9604d4b96361a0c58f4d4994421a0c51242c9859a0b247624d47821e52d2337c66f0ab1351627d859d0a55350e1c790c69a830e3c8014d3f8396514a432c68910c91c560e587149a7b07c4a684d398df2430a234c4691b6534ce0e690a69a6312c48c0499d89662672693c4792a05347625687dc9a370a8c8164cfd854e401267dc58125e9336e01c807a999f13047654ccb8aea377a308c1b70c21189e0d786268b1b1a3c2c6419183ce0642249c0eb092500b601690aa99671bac9204cab80d6364a243c56b090d31de37c930698db15a47214c678aee4ac25bbc5612315028e0519220937f039c6d149bd81ce45724dcc05b201126d60e99406935312d423c85b323a24bfc270499b85165022170c2e104cd201e2ed8653100d25ce2b483ed1d6925ae7ef901092bb16dc2a084d708b251ea49dc569135124de2ed82270ca248bc1f049358b264dea1b2c13f06c924c62c9838f2135227609f889c8f771a743dd490b8d364762403c8071fb923ee87b81991d7113fe27a86f30ace3ff486b8885110620944168efd1fba14b427f8049039a055c81c40a5814a03e2460c66111bd227e0f291bc913b0e3c17c939c8ef31de43b744458d0a111244dc2f91ff122463758e5085270a4c38648898aca05a4964486fa0fa1c32435c4f7236e150c08c92e290cb15b493243438dd60d0a431c11f22ed21061f2879a903f0e143438814900f48bc2fc474b8ade047c3a58efc900315b49c247f98a0649bc8ed47ed9dee367c1458f108fd73a9c71f815b1a591f9e95481548fc707440e78d368f9715e40c092b48f93) (ReplayFast.packedGroup 6 0x43ae2b68c68a1cf4df41a450e5840a0f0286fc4430a4d196632c874ea1bb0bec1aa93b727c60d2a869c5030aea432633781070ab10d3e199834e9557159c2b68b1892df158c555425f819646e20a5c70706960d3412f814b12dd431628186e480c3102403050c392563df285ed383114d42de2c4938c805b007c01650b39ade478a199c2fb066644540a7508982664222855c5ad214707ac2ac43438dde157c2c78fe0847307c407141a78e16502c11c8657034e377c11c86570e0e0d0c587897186060e6492c8d6f21d50d0e11c8657167213d40d389e9128a25c453283830ade0d0c93386811f2a352a6efc5311659069e38581a7281517b626982d901c5069e38382390cae2514851819316962ce44f4856b0de607ec17d8355276e0e449dd81190bda164c5878efb034e0e245a1834d1bbe041401689b8a14f0c0c1cc923524b1428e11c86571696299459c84ff165a425e1aa93ca89ff164c27f5089825600d2433c4f5068508e659a90890472298c4f2874b8e96219a847c81f15c94226385940b047225144b8c20f0e661c1c17d8355276e0e449dd83c1078a049c31f83990742053c1a7825d27c6358c155897090cf14c4594423984722d1a163c25d267d08e64338239032632141aa82c7279613fc63750878bd63df2842c3892391219e11c835527764f2c08c86ef16522cd42b385931dfa20944335081825200d2359c5930dce1aca83ec5690ace30c26cac2c3009508e61aa8d95047225147e393510bdb016c38383030732496478d834d020e087c91885ed1ac541d6672862e8d67219c359885e8d7b04141a746b38d7a1acc94e4e498742038a6cace49168e08e46ca8a62a0e7164c7c44d9585f61c1c2f586e50a063652724d073168e41d49dd811915ca2ca458583810d0e392283ad44b184e2b4c6378ba30dde128472793bb0d1a2214446811918a6209442485151ce24ab42798c9707ca3872839cb47128a0bec9db83910472298c11f87070bd6358c6cacb0b166a365459f506b820e04d209bc46b026d1cbe1c4872ea0d311cc0a45067a032119c8bc506583f624ea831c3891c290da61c1838f26da163c0b48369114d41862b98de6a0b70e149345053870249a2827c4730ced1d1e09f82f9071e1d1c7fc5015871e3e1c3ec90152005412609f939c8e8f1f4c3a387db202b162480a93f28237163c08d5029827e16743a3501582c647527f9c195218137060b485651b813f8e2bd94029fbf163c8fe4f358e664322389c7db21820d9c0b1826b0e2523e62c288f89b671ab435780e29b3315ac3874d9582d23812670c5271fe2141c2828243047e00d266fc53d1b651eae3d58cdf08f611e46ca4cdf9e6611fc6cb406380c6338423c847f19bd1eae6cc8f4708fa3cd205ac0b50389004617e81311c12389c3d5821f00213f3609893509f97157c7f14fb58c820c6a7c9c18b0c5212fc7574017802e3e4a761c0171d85393600b8e4c9e33005c78c4ef1802e3bc26b1c0171ac5339600b8ce49373005c4dc4d4d802e3532211c0170845172e00b85ca8c5b005c316433f802e0cfa2f6c0170bd918fe00b863e8537005c14d462f802e18ba008c01700213e9e00b906a807b005c01e4fa5802e3ed203ec01700f93e3600b93b283e7005c0f948ef802e23ba7bec01726653b7e00b92a29c6f005c71b4eb9802e518a74ac01727e1394600b92aa9c8f005c9bc4e0d802e4dc26ffc01720d137be00b90dc9b8b005c7d34dc3802e4d2a685c0171a15332600b8cc89b6f005c99a4d05802e4cb2677c017264d337600b923e997f005c94f4615802e1852473c01711cd268e00b916e805b005c016496d802e3712103c017040d258600b8cbe929b005c8cf4941802e3e92071c01701c524e600b8f8c806b005c01a492b802e3df2492c6f31bdd201e1f688068207040c2ab491d895e138248cc6570e360fb447f86cd0d9e24648f549159b861b3c6b5490f8d323ba2483c56d07da25cc36686cf1232468247fc865242923e605883b1038a116494948f58b0a4f1246cc69901620ae245bc865129921d604b81aa8ddb135c32cc58923f102ee05d88e300ae11822e6d399261116f605d805500ae3aba2c8c51306e64f5a28bc4d30b59144e348846d028e19ec2f5859a87533a2ca0f86df0751092e2bc80170302092c73b812d1f250ea62bb846d028e4ffc2ab4337802e33949df803484973abc17e8181283e18cc74d92b481b7480c72d866d2401036637280d7802e3412064c875088902d699581c680e30dcc0c6406f802e04b499b406da672053a031c65919b9005e00b8914804f194484b4017804e249400b859300c5009e29a801680470f241f74017928222dc05a8119002e249401188f91f02221444688250f0e2454723920702be243c0fd813111b1008e013807100de008c1da83af0691008e00b8925116e036c06b806f00da0d542d689150b2633fa00bc6ed016a046445b8941004e008c00b850f026a03241d4835511f21bd4388891d1faa23fc12989148193008c05a80170a1e04d4107857f12821ccc7478fcb07120c549db82f711f2391c44740b5916e02d4064824b0a62083c06c890e819302d40138531121e032406cc8d9128222dc287811f277623e48c88fcc81930364064857f198640a43aa40b5916e25049dd859111f101ce27a8890804f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21c48a083bea46b36dc91a52b78b02129230cc6190c3618747a246199da2186476d52b39e9e3ce423f8d9ca367475c9524025804a19e2859d1b321654ac616f8282a5574a942e480250be23f12952c6790cf6024c06b52a38d0e128294fc35b0e620f1294ec35b2527513c46450078f26401c1e1528580ba242a93dc6dd22dd0a3e7588d89051e3b1293bcf2b1c760c8c76b527387062222933c031003e04d2932c607268930be08c830f185d498606680dd0421497e303870ea0ef0b0417487cd215a42c483b434f85f61c1c1a583a105f61c1c1a75137a26e084292bc03b00720012459c355205622ca921cc870b3a3262920c5291e890bae96e82eaa47f1b841f15235a1120c5a917caff027e2cea640c699235128e651c8c8303f62afa175cc810b3a0baa850c0e121413d860f88f6102e548a607a84f0a4470c5418b805b1f613236203865f20764e0495b872306263232448c4f51e062242715ce3f1c721aec71547b1878a1ec41e0516987da31a2625c845251d215e42b870c988745a4621855f189548862b485630ae22b02103c2070c69486690c85710ac62a3a90ccbf50aca2a2290aca5f0ac2296a907cad302d2325a906c5650ac62a7a902ca610aca2cf21bfc37f0e1d410e379870e99df08c42fe4c8d84823b0a634c851104a17e436885188d8f137c3428445127647f436393d9058a074482148f99ce244ac08c88f892df1c5c4b7484d98d221342b08c8c88274d747f8841319dd26266df89889aeb32342b28aca881709146ba8e01062a0fe42058db6a0f708fc211461586fa519c31443fd87fa250430a43ff8aa207ac83d43d1848a101c1e84047808e36141ff8d0aa4072774900c8ff13b546165f884df1809407680e93e91c113c162b593449d531bc48ff462d82a63d7c84a93e684a33aa44c582511e090f46475862d04ee1b840a1428d8dc60f42125c28d0495351637c8d448c2b0ff430a4d059a0a3d666c28f58a0ab36148c2407183d201c27cec6831f3911a62bb846887fb179c1fe4c718dce31c26a3c33d1a8d33ee2828cfa92bb157c4ae4e9599923a523e3c06520a91ce603287388d9315dc3e3437f8d920dfa8ffc5670e1d03060f480c0a3ef0beca3f51f589a6538a6ecc2c51bb11aae2bb86aa8bc307442f0400783ae001a76fd2a11dbd3b8634994489ca315dc770420183a20802243c68d090d18b66ba862c9bd34a847284d0b9a164602536ca6d070637a2536ca8b070229b28f5d09526e6424a682cd851a09479e02e8414a3cb4b542b68bb9187204fc51051e19b0a477e82091831c4d4776118831324ee18028ecc55f0ad62b0a5e0cbc10ade158453e4bc19782159453d51c3950215945eb476d89f61db28decbc50ace2f7a1e8c2ff21120f446db4c69909a31a244dc38f113535f60fd8d7ca37714148444ad795da0e0456b51b993b22bb458392c3160946de22d8adea36b296c1c28adc8c0f181c52b838515b146c68c69440a3571c6c9144ddf9f0a2214412845b1bbd23e61f288f8a33f2a941c28b80a3171c6c9794b8995960e145cd4b7397122a441c28b7297130e041c18a72955f2e241c28aae8f5f39c475e87af16ed30be61786e498eb39c463a5161880233827acc13120825054123916085570aac7ac512f82a646bc0f083c0911313ec2ce88889343251432789a0a077091c1d249a1934210a46db496fa3ba25bc2b8856518592a668c5903b225d25be38d91dd12de2a628cdc3831b81465e0d38afca32b2abc77e8abaa3231bcc37a8bd0a2e7100425350f3a48643ca87ad1e31c1205e413f80e29883061462085570dc64d5a620c1850ab130c66208c310ac631825fccc070ada2fe263fd17321e92f3e3788bce85df0bbc2c78c7ea1d72c2c3298b0ca0fb41f48758c48a1eb43d4557518ba0762ac28c3ca55070a2b5a8c2c131008e0c5c8c1c40907ee36da8c0c315063a04b46db517980de0c6a8bbc06f1b6e0c5a8b6d16d0ad615c45db51759caa2c642b58a58a2e715bc2b68aa0a2e313f4725516f862a0c5c25f947c9f6b0bfc7da516d94f215a453f5151a2a22ed42b88a7aa2a315bc2b68a78a26345442b79130a29f453ca328b26979f1bcc37a8bcea2d3158c2b48c8ea26b44d415a516781ce0ada8b1c69b1a254586120892aa2bb1a64716515b94ca0e14574515396ce0e14542514f8ade159c530466f8ae619ba0c1cce5030636b2303c3830702294a28ec6070a39399e08293629adb3b1c6b643fd87fa5132485c109026902a605484a29003015c02d81c68d6715ac35941a7a29e14c448581a70c9e454c2c683e50806399c32a8b3710022c72733cb3910022c7a485c90b0d1e069a485c1a70bc61c1c17d89450c9e399c12082471ac6456c5918b250b3a13ec72e8f89082e242a8adc1a70c9e399c123824124721c1c17d89450bc6358c30683e525a244ac5989387162d454e595865516594546589857114b544c62b68a5884a3179c89840538db21b8436f8251020a053c06e81ed00a5453e0d3864f1d96101c2c651498f66175a555d0890a4d0b6e8aa82da84c7098c2b385691625098e5558b2680a717a41318052a28f4f9424f451d8a3a1b9289ad257056d44c62f4908898cf319c2d6512f8ada2a8a890c25f1b4944563449394a21b00cc00f8248a207164c7f050f58ae230c2879d27b1919) (ReplayFast.packedGroup 6 0x35a2403c6ef28161c344428b7f2262201c2508a56a4771c241eb831b250a25be099923a87af0c6ca1283d72712424c4b753c5957e305c1b48bd2a7130c6c099870901ae4e221ebc70907ae4f06203846092df1994a058d6928161bbc4b752cd824e0bec11f806f1f4a192c1d847f981964b32023ce27008e1fe29dfc1310b06389c0239337897e4cb405a8057266d4ece571856715b90f5e34785e507ad0a4e3798292a75b337425352858bca4a1423053a98d26035c0489330a11b25244a08460856f463c7ed82b68433423410c539d94ce2c8404b8aeaa73327a426f89da90eb45d45718a6116320e1443a53959a123aba99cc46701c538165a18b391c0a2d2a7c9c2fd06fa519c7c9463d8b8218f422b532d8c664ad2112c57902fe08928dccd850262338420483f720f741ec01a50eb961e2c0c5858b09265a2c02682cf5f044a424a5e1c0b7227a3412155c05705552466593891916312ede5e188ff176d410699c8af89a0b015c8204c6f897e23aa5bdcb7b16f24b0c4f64bcfa3722c223b6cbcf18de1db45e44807a6a6201a576cae907023aa228ed0eb15da2c2c37a8972808f34140238f59061a14724b9cb03161225cc58052e1a5c2352c5a8538d95f62bdc57c86f10d0647fa9c3c88514b635cc5944ad3a6fe2ab438784a123222a94559890715a54e1686a9345110a0e0c9b78a7910ca2a029c1cc23152a25ac50a537f98462ff4613890718154dee5318a6114b6241c52c53799aaa2c3c57e8a6516a20e0c97089aaa6ef29841c18b089d532d545a58ea91659352e3428d4a988f311c5648563154d311e2b88565188d2fce600891917e54dd632f9420a323308c1c18ace982330441c18ab890270fb44094a2ba322289451588ff14954dce343868315c94dc67c08af8a3db2f4c543845b1409201e4038b0a84cb09948f69422a6732bc457b8aef26722bea9b7cbc514f635cc5e453678d1230d2901c6df0ced281e5088865140d30165f88c0b180a480c49d536399ba127a92fc40308c1315e57888ff15dd1db641286e718ae31943b68c5c900f2c0c5868b0525c2201c5804879a6be1b9c386888524be13dc47f88790bb62fea92fcc0924be30029b0c6890d062ef29afcc0311fe2fd260ac143062a08fc91a48fb91f6282c5f9906518294d265068bf5151e419460e52e18d12352a92fc4fb25c11db62ed876c92df25bc5bf925e987b2e5404b8c3ca5d343bca204c9d993a2ba43468b1ea54b3c146b5856914d5383e7078c99185205a456a5215a42a15942b78b249ad348bc5908aeb1ad2299a52bca6314a6414c52b51d9968e2c6459392e911fd46ce25f91b299cf3bd46f58e3d1db234ac6738f2c98b3193c2c64ba998b22e0c3428ba89aeb47646ba40c9819224ea64ec6870d0a2b6a5cfcb9f1939434e13e86149b7329dc2b58ba098f731ec09f8a4287af0f5c3094ce99b7233a2823c8eb02664d227d0ceaf05fa40ac7d04e0f993e32646438a4d25162faa62cc68d0d0e31626e4c2fd1d5e3a6c0da84529a133b8402a845299c7338c6e48d0902b2383a1ebc3d7208d153e06b854f0069413e952809101ae413c01a4c759dfa31d2639d0d32111315e62b8c89044e31ca9aec0dd25514d2e0d39344a69336fc91d53418bb6188a99fcb7f155a217a64ecc9d0d0e2e6a99dc5030aea04c486453398ca6241a548ca11180e306c9168a90a64f48b450352d9978a15b45dc48638cae23fc5448863140d307e2b38c1e98d74b64648856118d54bce815813321121a4499352d5a5aa4bca96ec747157d4b069ec85971f1148ee06b90c49f4323ac09992c101b1353e20093c08827162434d8fa084db0fb491d83e080c7104c031815904d934062c4824a974b4b745d48683174933b66a78d0119d92e7e3458683173d199e2f98666a5ab4b5434189f4a2431f548904a758d061a2c53a466781ae199c04892a4a66f4cdc05a4d6d8ba635b299bc0b701963e2a999c1810af214242398558a47f1b8c91f532ba6564ccc6524fc58be2153e2a792f48ccf035c338866701a63f1299ac3d9084e1ef2999c6830d123162998d447056919be018866ea65b195c48352b18d2237e495886769f5f1a447d74a518ca22942995c6850d0631526a4cd490d0a1a245254c3f8ad630fa7e0c6e91f814c9e1fd8137826e38b2869c47321a54c1e2c4921ca60336cc323477b8ef60e7c01252aba1724aaa337c4730cdd4bde5ca8ba116d21c0449a50e7a1ce0ef23ddc6f70f753f162f892a51f8a1ac297ac46b1bf14abe957855498a705e41ce4ba38e420eec0e14b819a563a940ad8e3c96ff2e0434386850d062dfa5c0cb8117461a346294b818d121a2c5c0439d873a478a979d2d513f14b8e3408024a5bb1a1c3458ca4a5ab1a1c3458a4aa303460411f824322ed480e50481fb15153dee593858f164919d67bd8675152d38e656a8c991852466c5f54df59c723ca41918ed49be711cc6db4df18a4611826dec68f261d353e6a7815d02b636f268ac9e5240627aa209cdf51be637c214dc29b08250e9e9db8fc7074d014e2f18052869f0d549f1834e9a033454680522fa45e27aa968c38526894b266138a4b17d2094c6424fab94ca1b9c5a18fab161d4b162b8905aa5831b8c2829089063540a61c782f920514afe92c83991ade0d2295bc691256d4ae68158014a283)) (q (ReplayFast.packedGroup 6 0x36e32b856d07da35ac8d5838102323abc58740178d9604e44a2816116fe1bbc00b91df0a6249c46b5838514c5005e37786cb0272036c4a2816116fe07e483e8d6b1c9e0e041c28b29168e2c2c53182fd2316314c59f8579002d07e637789450d962c6c594856d1ad6393c1c08385110a2c2c53188250c7d0586572865715d104e606d813902c24ae48ef870b074a08cc37786e721aa2214127868b053a510c52c90d5110a1b9c3459443110620b475781190c2e15a49a289c5230e297446d8365027e41cc2c991c903f20a4c29782d122e10a7658c92c514c1093e86a888d10924ae438591df074a2b8c12789ed14d64a3c5bc424fa1aa22344248883105a0d7430b86890ad24a949608235138e29a45378387027e164c401852d0a5e13f42104235a1aa223442482350b264a3c8fe89f8846b27bc8328b9284671bbc36586e70e1a22144468849046608d412587c914c5092e5108aa1251e30e211ad27118922e245024233973627d4539928f1721058609c816104c61b2c5bf86ef21aa121c28e8885111a0e0432c884912e63abc1198b13164e2cb48fe858904963dea119c119104a098c77e8c6907da2c520b0c13904c61b2c5a38b1b16522b949b88487111a0e041c288491616298c0b0900f23fa340459f4017884a060400b92ae82c3435444288250d963abc08c8efd190904e629886cb0dde4354441882d049e147432c813916262bbc4ed8b1518ee13d4129813f162e2c04680852c82731b2c32c90d5110620b43e8888510a21bbc5bf816120a604e48ce86010da60fb457889dd16062c8c63b8ff920622c920b0c56d0ac62bc44ee8b251646094c9a98fd52016092a09cc233046a1b2c32c90d5111a1e1c441882d11161d24442881110a21bbc5bf848720a60a7414a871107d20fb44888af113ba2cb458190790d8a136c75786a502322c8c09c836502c21f8c8a147118e16468424486d109ae47e42c48d1511fe2bc47f68b228cb3435444286ef2262121c82d91b511fe296228ecadb116e2b72127c6cb15ca43546068883105a1b2c1278bc51452147462d8c7704a6318460390611faa060421283891ada196228ecaaf18fe4d12127cc0d25721b2c28e824f186215b496c9061144230e48f2825309ea2fe41498425030216246b691f8849f036c95c90d5110a2094606851d0d964d141c0863f140e2ec4609813f09ea4bac14981190b1217a4127463f8afe3f1c7578de7023218fc6178c750db60604984866d2835147686a8885104a1b2c38583a518fe3abc9a28119070a465206dc0db0d964ae48ef870b074a3abc17e870b0e123e8482382811f25036e365870b28161c4437786cb23b21c745bf826321aa222c3a488850dce2844a21905326f614747e38eaf0232036c5898b2b1aa62cb206dc2fd21aa2214432900f01b62c5c1d692fa94232b6c47f8adc8e3b1b2c86a888b0e922d3c58d8d5316a11c463658b7f21aa221444587490e3a30943888865163e284458e47119656284459640dba1aa22144328711163e2c5c58e930701b530965a78b511423487437692968e3b435444388850d962dfc95c870b0dce0e948988eaf268a04648da915b0e3a45a4500ca59103e2b6a38ed08f14c5093e2bf820f21aa22143ed87330d960c6c66181c10dc61c749b28f5f19da27d4500824f142130363658b7e97bb0b941e14ad5811e024c2ab4ac99b7e140c7be4ab58d364e42502c68d2689183e78d925922aa281213bc60f04ed2a9e2c1801b025e02d252bc20f0afe23f2502d2310691274e0f0834884b3096401249c9969615a458f4889871e4db2407c0cb1b8d201e1b392188e9b2a7454d8f79153d040e23685ab0aee05243de84d301be040a229cee100b2114a3a3c46d0b561ef4a5d84c71b49183e224860e8bd3113c8fc45e78dc2179c2f491788e3b0c0410787b1061e07047e8934d01ba032c17a8f348d97118422491e8890f1bbc86a870f110a201c9348d7887af32749a243a5890e0f5c3a383a50cea31c46c98ab510fe20ac40786e10dc619d46388d93156a21fc415871d0fc21d3498186cb14ae47b41c783672182426c451826b02c6162434d85550e4619e2407ca97181a305c22d8a168e8f0f5c24385311b2619d440786e9149a2fac6438c290e8e383a407d27510f621fc42488890d9640544078bd3140a4a3c5f24889952e285c60b928f1849201e572868d1635121e1eb8487100d209e5858b351a862d1a243c9c907af0e9418082ff11ce11821d2c3a5090e0c6c1eb8826890f0e9418d880707af4a148f4865f0e110e9647583d70636121c4448135074a209e6c98c71156a19d440a882713a5295e5168c5f11362f2a4e9ca6716762cbc22d89ea9113121c18d83d7026a40ec403d13116fe181c8e544878636201c6f88a571622364c33a933b08b214c493a880f1112121c1c7834125ed203e4e992dd150d121e4449015101e21ec3748c9f18aa121c652488997de2efc5f58a0517ca1ba46be4807900e295c33a8d9316221b2e62386cb15aa2b245438abf154e1ba41c792468d974c0c36586e910f61f4463d8bd311122f7263dc2f9071e370463d83288d9738e45f58c9924861b2c1c781690fbd295e40389c98c0e2dfc8e5853122e925be4e48a8d18ee2a3a403c3d7191a0c521ebc31b0e120f5c4b7923b284a424c40386652816) (q (ReplayFast.packedGroup 6 0x465c344915b13551ace298801704621a2435986f50e1a221442886010e9a4f341f68883105a46742ec91b50d264184407882785fa09f474d813928ce00c40c5480f901e0e0c6058a09180631dc5f9480f939a2a2c1298aa8900f2ac41c18c088e9b14c489846b38d12005c1188807279a203c7f186b28c2b4d44a2282fd0c291ace12186930d1208c437790d5233a221444188511f0e18041f6874d04fa1cbc359480f8462454c3778f9907da14c45ae838514f5201e29891508f273bfc6a8884e845f0c241174787803e04e228cc3ed0a311db632b8b1e8e9b1c6c9b78bac8e3b29fc1c18bae8e231a2472a870e8d6709147e4422f8be608ba32cc2fb1341060e00d8182866707b419943e98d1e0fa231fc55f241918f62f892f48b231b8c77843078df21aca0a5c307029514be3999148823b1a1408e44fd8dd240d223ac6f91261009e3418026830703440c140119b0a0042199c333235d0cde56a833688a716441d4442383a63c221f4c0e11d750c1637c8934856b0c146a641f984fa3b842298d090036007c67581390dc2493c74d413982923a5c23a4017802e04e40fc8657056a064c8f09311165a0d965a582b989fe2ce215ac6cb0cae4edc9ca9379053b1a4c3739061232e4b845328b0f23362d0a119d3570b5907e609c90d511161d249db86ef002e1b2c11981f90d360a748f08dc9056a0b9c744937f0fae2edc5e4890717790ad600b869302720a749138dc923c207e434d9019071239b42c48233276e0d146d882b5015609ec1b282b91b6608141e18721066e108c3eb932285731b2c87587d720810a760fc869b0466005c34990d511161d249db86ef0d964e541f482e705e23a2414e93310572007c02a831b063a1b843aa80250cfa1ab423a857515a64dfc3eb9360853b1a6c736858921aa22143ed86ef04d619cc14e8ad31996136a1f4d3950d3639b42c490190d26435444287db11061b2c15a826b0ce60a741f48ccb09b613f43eb916d268a35cc1af8a7f25be29f227ed0d50d3619cc73685891996220c4168bce87d31bbc1f484238d9643aa0fcc2330e1607e48f0853686cb00c40938422849f2cb447f8b1e83f3005c34981f926620ae433c80551b9907e63658017046607e46f293b705ce4e5434990d5110a1f6c1358091053a093c47584fd0c7e1bbc26d907921aa222c3a48885106e21442978d7306ca343c22c863d0e9a11fc6b291a115823c7c368854086cb435444587491d121a741b28d65159914be9a284db21aa22344248883105a222c3a48885106e1964687851d08b235942974659a1aa222c3a48e890d3a0d946b28c2089b743544418f87110a1b9c6aa934523220cac9dc8a8511122b1a195cc1d0b1e4e0a127d0d5110a1f6c14e88830fa2222c3a486ef155a2b4c74486a50d46093c6b99385071e0be478b888f06da0cac0ed808702021dbc82881710a72163c78f424f8dde41e45569345230a2fcc27a886283f3005c9ca8de504661a4c86a88850fb64edc37786cb0e160d146d882b5012a09ac9f4829d049e23ac26d84fd03f2050c9d4867708b218f431fc71b100e45b231ed0d5111a2124441882d110a20dc40893450c7a35cc3a68c6d1582304453f8c77139d18f628e8c6d0a5f4d2447d874c8a3b30646088baf18ee283a27ec57518e6413c2048ff089b71b2c9bc424f8d962ab456990eb1ae64dea119c0170d2643544458749276e1bbc7f1931120c24e54119869b20320e2412782e71d120e1c1f4c7d718ad0e1e3778c1d18162a549168a14849f1a4c3999107078508ce00b869320c24c449db86cb0e16379411982f30f26093c30481f90635093e00b93b70e161b2c11982e70d26379c2ae9311272a41847f190d5110a1f6c37382b904d6093c14e83a506ca343c22c83871ae64e144e5825315350e1e86a8883105a1bbc5d5935f12de4c9c1c343a5954a4ee45fe4365a1aa2214377886f0d3a2fec6b98aa2853b1c649b0868306ce3562127c0170d2637949db870b0d9608cc6f3855d26224e548308fe321aa220c41688850dde093c933829d1a1e116447f8365070e35cc9b78aa904a627321c3d0d5110a20dc3778c0126323ddc9af436594562f246328c7718b90a7636591e705ce1c2c332829d219a18f214ec68910a219dc2ec91a11b5641e47d5424fa76e1e4c2ae90610d960c6c17b86dd0dc219dc2e0864d110a23fc43c93870ed908ce6f29311272a1a4c8308733276e0d1415a93e904f207e418d8611101e18220fcc7bf0dba1b8418086770b8200f474e864d0cca115a09cc0170d9604e40d381f92622393c4418f871b92209c57c41f9834e1bbc00b86cb272a07e47f1927125922c2c6a5823283f31b2c58d86cb18fe005c9ca86ef03f21a1458582338942298a0fcc1a7259104e69db86cb16361b2c09c801703f2372486a888d1092220c7c3888b0e924b845858b470466093c87991fc849f2fa44448c9684671a4c9648d65088a47f4173869b0b120d146f293150156413a0fcd3950d964b8411986cb161504e609c86cb163504e629880172622005c36581390d264e5483081f90467254453141f98dde2a4209cc6850d024c3c34090610e32435444287db0d962fa49ca8c27241e430206dc56d07da4cbc47f4017a76e1b2c09c894516fe058400b8657163e1bbc06d8b2d23be456c53285711ad5) (ReplayFast.packedGroup 6 0x21a41d286f50b1e19644b584fb14151bd63488869074a0e0c86a888d1092303c9478a0c86571acc194835f070608d438c853f051a0a7486a88831f0e25d41d2832b160e344c2c7869d12d6284a359c32906be0e0c11a87190a7e0a3414e90d5110a214435985d90dc217ec118831b21a62c22359c32906be0e0c11a87190a7e0a3414e871b0d224354442883708ee1acc43483a51832308c38e898112fe167c34d8d0f08b24924608459fa1aa222c3a490191cda1b0c1c981dd0b3e3ea2359c53f12ea2c241d2c2fd07490d7e11a83290e3214fc146829d21aa220c7c38885104a2144388835f0bb21b842f885f30bd617ec52f82311a260c5418d88b3023242247388ab30d3a2ac21afc711046a0ca438c853f051a0a7434890d511063e1c44288370d660d7c43486f486bf1bbc689858f0cb21a6c39684fb1a1e375422c8e6b06be2a3237ad0d511063e1c5638a7d0dea2a3c6a18ab68d6708d434886ef14be344c2c7869b0e5a19dc71184590d6639ac34e835f15291c4611a853f14c10a7686a888510a211b42bb8e57075211a431f8db7053a1b7c2ec90c921c217ea14ec147053a09ec672463f815e1014478428d846a14fc194871b0d224354446884911063e1c4428837257218fc146838507061c443a685eb0eda163c32c896b09f627ba3b6c9f1251e2e323a6c23521aa0ca438d863f0a7e4ae4146838507061c444418f8715c2344c2c7896b13ee1a744fc47118a7e2e5c5b882fd04ae2e3a146c2350d2243544418f87110a20dc530828d0bd6297c32c84fb14b90a3638d871911063e1c4428837104a2144443823514be344c2c7869b238e0a342ec86e10be617ec118831b0232422473887111d1a29b2146cd130d36471c348870b0cb21db4279828d263518fe95c82350a7e0ca438d90d5111a2124442885108da15dc3e8838507062b8c3a685ab0d3641cc5b68c410c7d1f4629f90d5111a2124442885114c21d342d5869b20e629723b6cd130d36196433b84f708b229b417e926c8e2313dc52d46f584fa18f434883a51c4632fc34d80af24aa4a6232ccd13156a23a231fc5770d2218fa1d2c27d1c3e3a5c7ba8cc886530ca41d2851d046a453c289c46d0d22140c2008ccb27ae07ac63343a5865208d434890d5110a49a49a286830a260e945a586f50e220cac81586588e2343544418f87071e4db45a146f58d0617d453a8b990b1e25ac96a465984fa38547ba838920ce33221d2d3450d060e92289d3450d0608d432c871107522d2c9a2868321aa2234424888510a22c3c37a826a875309f470a851307511c4611a90d5111a2124442885117c61c443a6c4530de91c462d5869b20e62f4237ac46d0dbe17643708e511c3a0c6c1f28cee8cb34d1434190d5110a49a4574463f8e8e051c14e85ab050233940518db288a71b7c2f885f31c3a114c2028ede8a3b48142b5927c89b7136c2af8565159d136e648856b158d0da61b48b0e874b2f6c5428be30b1e25ac5014367972e2dbc6a18b8c865314fc11a43278a060a762d58e8b0d364c7a135d0d5110a1f6c3eb83670d3609ac80b42358bea08d43b68329002e08c428e87191ce61c6c2fa823f046a0a7437486ef21aa3e6c4428883111a214441b8f871092180419383e50e9a517c31f83a50da6203c9dc86f4874b1ba42fa829d046a147486a88850652005c11887190dde3e6c4418f87064e18fc38d83a50da2136c9dc886317e1136e86a8883105a1b4426d463f8e361c6454f93b917ed14762fa8017065208fc1188235053a14749e6863f155a262437790d51aaa3e6c4418f991f0e0f9419386d3187e203a28ec5f525c10ca62fa82350eda17d411a829d0651136e4e58a790f6a2a6a194ca5922ea2b6c6c392d0846b08d432b829d0e16005c194824328162d2c9bc86591c3e421459c4329846a195c8ad829d22ea1a248e54235846a0a74194801704621a2486a888510a218041f2888d1092220c4168f87106e1bbc8ce85d9047e39cc19384db0ae225449a289030da6147437ac8fb2691136e86a888d1092220c4168f870dde005c11f86f528be1b4c26d87d124421c4498947d189be47f41a18593156d1c4638e8c110a3a094c4e746f592ea1acc369cc7319d5177e2c991fc86531a2414e80170462435444288510c020fb44418f870dde467411a832721aa22344248a5b12a23012193c69305fa387c13e872e846b1a2414e90d5111a21241939221268a0ca417e85df0da60e1411a46d3a2b63f7c52f45df910620b42ef838513e62d8c5c78c77172d177e560825715710ca6344922124c90c9e14e86ef0e22005c118868921aa2214428860107ca0a7473986ef233a177c1f686f519d6046493791d70492220c3e888110f2e1b4c30382211c12058c1c490191a6e12f48c3832706520b3c0ed915b10ea381c7ec46f5a1aa221437391b5267d1ace5668a83158a2224549429d853a1db4298829d002e08c437a86b30dde3e6c86a85d9110a1bbc39986e70d261c94830855d104e203c9dc8bf5264e2fc2407d0d511063e1c53c8a9d15120e3c801859d15351d3655193b917f51bd6359829d0d021a0c8308aa50dde31147f18c35245a2892359c531053a1b9c86a88870d661c6c500919e8d67005c1188b7f22624f3214ec70b0d66195ca0585eb0dea1a4c14e9061104d1bd632b8a650ae2)))) (q (q (ReplayFast.packedGroup 6 0x1f460fd8a3c8f6b2d643438aea8f631794012479587ca25723a6c6f71df51cbe2f285aa8e23164c37ec5b71df248ca37ac21d05b51446398851107811b362f8906921a50ca638383288d7b0d249be83c08cd7299c1c18b108c7b27ac5a68a67251e2cea307c6e9222917fe3078707214d17e65a68567165d0c668b583be85ab0bec18c900d05aa08fc1b0459f8b3e2c9c2b08b3c8b3f157c97645138dee1be459b434d8b261be49288df721350c862a58b7e86330bec2928513063212fc1908871225a0d3406e814e8a4b0bec1b0900d025a049c8cc83208a27190416ac2d5268e1af419042d5869a0d2c16a87408a23274c251450d93b60fb44ee4375974227ec0fd8a76825f160c097837528291296233947a881304bc204941487ef11bc1fb92d689474c5c95444879ade4aba234c405015a23c2229c3a121c90fee518855f145d0ed636f86e3284d0e1e3ca8f9c86cf1ba4341836686d342f469c43678dfa1a742c9915e822b02340478585038900762368fe711e24ac400e811486534974082832085d71a442368fe709ce1ef436f93d71d1607ac3ea42b987ea018a14ac23f052a48d214cc3f50c7a11ac153827926c502ae0558aa6852b160431e83fb08d60a9c252428d8d2249fc11a869107f611aca3d426b81ae16aa127c585015a487a126c6911f7219dc6fc80a71c99088e235803481b743ec66d406f8a2e1b7c23440638d2216149b583b108d64602008c70b02c217d4008853f262201bc00b40118022195c0b085f513d2465c5a58e4f110a220c4288825105a018c00b92e1163e272411880db165a04c42ff87b51671036e1f685112559018e008865702c2161488f806320aa04c414e83b90382058c70240638cae2d2c0c982b9165900460b080632622004400b8063048608fc11881611d9641546c28583026224ac76183e50dde3e643868885110621447c391dd0d121d32051c579262a0cda031c70b0022005c0b085f500c601be03792b9221a15fc10788011b6e475c1be818118a609241118531097e08d41cd89390a1a47e48ed93c90b5e1c24356867e80df15fc10788010e661ec41898cc3016e0aac3884063802217d45bf8017046239cc0b092b9242e43542ec888511062234428882d109218041f2806f20aa04c4126830d19d64efc80e806301460bac736869b0c8a32246508c9b149e4b0c5f640a38b0604c42fa870b002e169482a830d277e4cb45bf82311ce6036c1dc8997076a06c4697866b0c8a199462182ef268a3c8414c8dae80c7005c80e8161026233ac2c1932d0bea341482a830d16fe08c473992b906d2028c06d81f5231a0ee44cb81b1127634bc33689f3173a19ac909806281b704c42c185f5221a20040e391d7046a2f0c1c480cf0a4a1a6c83740a3870e2df2037c011002e08c42fa816116fe485c366819300de4354442882501b617d4131824f090e246427f8b1480df004486a888d10922c9c5968b230bbe2c4a008c1610e16004420c85370b0a36140989160802314fc2fa81610b0a435444288830fb620dc4168691223e01bc82a813108020a748f0917d077245fc00886f5038213cc36f91b323ae058c34d867d08b2028c7368bcf26864c8a051ce6d20320a348d3838f16e101be34890d511063e1c4428851257205842c283290d1609ac629806f052a144c06680a709da028c25193ad26aa11ac1f28dc3046a114c2fc429582c211a486a847706ce0bf434582951d522d2c8c58b42852b1a2c14a8b491246249c59e869d0b3e2bda14ac68b0dde403c8ff8b411ce61a7414a406f8bb217c42f9921700de3f921b3c68b165a2cac4b492bb243a0f9426b8fe71ef509ae19483670bd61cbc2f590d5110a05843e890530702159c1358af68fa3064c584876d89fe2c12397caf116060e04135436786521a2c1b3876d21aa22142fa872f20a60e042b38b49278e4e32397c68b0dde2c345848e730d3a47fc14ac29510dd0d9e345876d15e22c0c9e38b2a86534354446884906ce0ca2229c2810e5d0d9e56e8ae302c2159c8078ae108a611a2194d0d511063e1c0b081930fa21f5c1948b6309fe2d7a194c38f1e2e0ca41b391a725f11f5e5b884ff16d91f465c38b5d16d63c5c1c7858f06522e12326c4ed20251916326843d0c891db65768b0e8e9b2ef46268c3b239241cc6a183890d3649e45fe471d8d22119c263947a8e23407c94d442988524cd237ac12f25cd1ace49580d88a2736cc289463f88ce332228bc46d2611144e34890170cee09fc99c44698b0a11b42d5941f1882145a0bdc69108da16ac0bd8db30f7905ee2c2846d02f6155a209d30d19910e96446884911161d2444288111c0e1b1a1c3cb7b16b50da64fc8b67173231dc5c94235846a37121afcf5f02aa0c2c1bc432b82d22dda194d019082634da14ec5310a250a365b188e916c108d61408de882c308d438585f5051a251432b853f0dde465c532940b169617ac2b58ffd110a416c0b080a9074a0da45a140a98bd61a442bb83a90c7e11b42348d57001a051c13d8035030636cc66e80a8851b43544418f87110a2094428823506521c6429f828d053a0d7c1c186b30656176437085f10be617ac2fd8231062a0c6c45981192112434c1c38b071a2639c434e880686571acc194835f070608d438c853f051a0a7434890d511063e1c44288370656) (q (ReplayFast.packedGroup 6 0x12bc40b87710f8d01c676b897100e23b4c21a8d890ee303a43b844359dae25c40388ed3086a346407787719d920b1415f862b9db619cc7624435817e03d476a84af0c563b240798e93086a376c0ae819d0c07180c24a462b8c56206c389d0ad19b510d607a8ed5095e0fd43ad88210e250fd603a80cb086a1252038c0f51daa12bc06589251036206485688090ebe01c476480e901e603bc6c48e931a3211ec7b983f5092910d63a087a480e303d476a82c3057e3b3476287711b1201c47678cdb086a3462038d1d1090a14e429e819300e239a23b8c0e501ce346474991251bae1e943b88dda924b03d476a84e108f611e46c48ecf01d22494764497181ea3b5476b84af0e36362407280e901ce3b243158d1900ca3a4c07a8ed5095e205c3e3c7c71c8a1e944a6cd6f1cd11f1e032881b102e42b42f0800100f118ae07a8ed51d8252ac76d8ed90c5652ea38dc0f51daa3b5c25780850f8e388403381db10961c6a3e3c0f51daa3b5c25780cf019a031c3e38e9301da541468c8ec9007201ec6ae875b08fe20847678925a95610cc76c48d99a3200e407a8ed5095e11ec6ae47c7810a03d476a8ed7095e1f1c2f08065109b10fc68c47c781ea3b5438dc8170e271384338c47f04d517e66ed80f71da5167e3f78d2684d710c476740f581d603c46c48d190b3e03d424a40f78326065c7348107213103d60758d8901ea3a4c1358edb0b3e13e42fc8ddb086e03da2fcc7570f4606740fe44f983a2073c76b8d3d1d9903de76887570f46167c1358edb01e2346403280f51d2603ac6c480f71d92032c2fc84b310de3b4c2e18cf509f239a22fcc751010a53547668d3d1dae23ec3a08e208bcf19cc769459f81e2346407a8e93019611a21a2c7a502ba0f3c6ed426b84d60d1476780f71d9203c468c806501d6362407a8e93097a074490890ad1a2d153e68c8e9309771254234c7a506c305741b04345885e3b4425d80f71d920b140788d1900ca03ac6c48039010a03d474980cb068a484485687c71bae0fd63d283618e82376a1a2c0f51d260744135ced70b86097a131cf731bb5005600a8262818711b4092401584d600542ae859f1cae453c061828500de1c6c234854b276d09ae8a7859f01860a14037846d024a497a00ac345002246f48a7859f01860a14037801506c2453c135859e86c3453c2cf806f0e26153a135c69b0e3611a413543458bf2098c47a914e82f751148e6413b8e624422061d14f04c625c49d983b107ea030c09d884d06aa0d8411886ef18d63e641f280628187453c1fa8263276602c434c855d08da1c6c47880c31cae09e42638e5b068a051c3de817b04f6017c83a43f584c64ecc8a7855d12ea11b40618e5704f2131c05888f10e361a6472d8345028e09ec0bd805f07ea24920bdc69908da3ad406180b11c5e489c5d1894d02f50d1637086d90be619c47d288d884f302c4478871b08da1a642d58de50cf61b7c37086d904f24f5c2f38fa5068925d68a7826327660ec44b8813b002221322a7cc1f180d152e2a7821f0a9525c64b893b292e70d6c460497184c61f5c2cf492599ca4ca401a471b82fe142c9eb47138df61c6c1c7872b0e26229a41dc9410d95104692980b30bca051c1408411066d184e6728f7c8bcf1614061894d0aa50ec62f3809308060ec22f3c697048a179c20186129053502c7e047b18b0604c467043578d2e09f43d8411b8df60e3c08d40218b16157c43f8021107607d497842d586ae1c14460853305a918c65a38b350b262d444148a6313ca404442288471086209441b88871f0e116c69c92c716521a6c5a786931a1e11647bc8b3f0aea18c2414cb51168e2cd44148845108e210c41b88871f0e34e4963869b169e1a4c68784591ef22cfc2bc86318c623e145a9482996a22d1c59a85930df225c48fe8b531636249469c92c70d362d3c006845908da2cfc27d88290d6e4932492cb53166a2494454497196a22d1c59a859311ea47f458d496f9eaa490471f47658b26491469c4239898a08e20cfc0890ec905360cf814c92d71adc271495d9c6e5132431c5390b4917fe5d2915e8417082c07143039e360a0418185ff10c625722ffc70712e10e661cc83550bfd25a689c922a92bb0d5495f4935a7423a442e094288d930ea43644893848a1b2a3bed25700f11d1e6af83231b11056e0ad911c8d3f01ac04584b3210514ae1608ee68a2f07d434f44619a4a34a429e8d0287d318cc8eb424d849a01ba081c5770d22040c3a3424d8af21a442368517283e310436f85a90499049609283e92169015e20184610bca48e434a87bd024a3a4406784e70e3a127c02b8f6c86d313d437b85670b2634e41b49305114e22a4455882510622124903852b0b720124449841d0ef924c62c9856709ea34e498288a71156209442492cb1df9248e2038f589233240c97f91d08cb3015c158824885b7221444188371f0e196212cd15504b20b6a487c0db10e5241e218858c920712ac23c84e091f741643fd8529097251a47e148e9938a15bc4ee48b795ee04fc59948b3819606f2447cdd31a22056470b48899bda378243cc4c70d6121d62258ec290e3113c24f43b58db60ed2437ced109723b5a432c1a72031218e8aa934706ed0c6618c83c0901f0ebc40748278cc63a8a407d1672269200682192950d6a49aa3ebc577121d) (ReplayFast.packedGroup 6 0x401473440ef81de11341de414d807a3b3c22680f51daa064c24080ef01ca3b246c4847f090a1d9c4108d311db605341de4483887e3b42240c193007a3b3c001844d1d26064468c806d054f00fc03b427182e20404710403d807a112c68c41bd832e06f47344191839e07347668d471c41027e0ce809e81831c54734403d889a3a4c2408e21039a01d40368065000603d476a84311da212b415380e91d9209c48568dd11d8a08ac060808b010e3b4c7348113007903060018075089a3a4c2188ed1054e03a47648065090238840e680f51daa12b40368271215a3744762822b0dc6032c0c88ecd13623b6c1b791f5022625e4060427180ea000c03c877f007609c20c8c075089a3a4c2188ed1054e03a476480f51daa12b42408e21039a01b403294d50f3a064410144818006032c22ec10f05f60552036c44d00061b8436e80cb00da1e92226c0cf23810fd629c83f4845b000c37086dd0dc60334142828b04590fd68e88ed286c300fc1e48636845b08b47624291a24a3462138c3111bb503de2558ed2813f03dc6ed40718c5239a2001c071013e3b441388d8906c20a4476780f51daa11fc001429188960d82001c0ed1d2603d476a84ad0196097c97e85b10a72138440c904b10121d7c148899d1ee6000c7698ddb0aa203dc1e78e691a7605c21b0c07104e2033c04f8ed1054e470474942a79b12346401c80f51daa12b40fa836101461d843d0880b1036068c76782a709c234fc23b847b068b39a4a008ed2854f03d476a85b11fa614e4148847b1da615447348197039607f2148c0cb1ee6026c4ce85f8834712543a987f50ea21fec01c84ad08fe13640a88d1d1ee6138c01181a103461a1c039427180e203940738d190146449407a8ed500e2027c76880e91d9212b406787590eb61f3c410827109ca16c445081731d9909c6038809f01ca039c05180f91d9e03a476480f51daa1b040b6c4491db103e60738e9301d23b240728d1901ea3b5476884ad00d600fc44c80790c2e1d443ad90ad0fde208407c86bb1db6166c76681cf29a6349c2f38ec481f303d476a80e71d2603a476484ad00d64f442728ed30b6233d47348087039626c46e8862a81473a4c1a28d18813f01c42c480f51daa10c4767843d1db2027c6c480e501d234647648d170d821d640b687cf10ba3b4c45093e50c2e196a04fc0cf087a3b642188ecf01ea3b5423f809f1d9203cc0778d1901f2098c76d80a30b91098e258896a81473b3c07a8ed508fe0254038842d01463b4c25584e1032316c412f40f99d26206c40c90ad0ebe0fd413140a38a9a3bdc7d78fd2813f01c42188ecf01ea3b5423f8095019e10f476c82e70d8210fc68c80f90322171c7db816d09623b4c76d93e50a9a10b2038c0f51daa033c06580cd1dae12bc03885b31d2603b44b680f31a323624764809f1da2028c21e819181ea3b5476c8cdb0d8240fa051c071013e3b4406580cd019e03d476a8ed70b663a4c4b686711b11027e06580cd019e03d476a8ed70b663a4c4b68d8901da346401c80f31d92027c769819108ee137c23f82711d9e3b6c4d982c51c223b5423f8ecf1d920a5c14580971d623b1402f821f014629920c8c09f1da6032c06680cf01ea3b542d98e9312da362404280ed1a3201940798ec903220a2c76286731db616646ec41918196033406780f51daa16cc749896d1b1203b44878d18813f03d476a85b31d26032c06680cf12da36240768d19095e0f3407a8ed508f6117c389880a80e33b5c0388ed1054e36240c88e9301da027c46c8ed2813f03b468c8039013e03d476a84af1aba09c60798ec901da3464042806b01ea3b5425780cb08fe19cc7678ec5057e09c48459113220a26640eb8e21298639a2138c28b057e01ac1388f7104263ac47c687131ba2075c0ed8e69021a38820c8c08500d603d476a84af03a206444ac85e12106205c1b084e11a3211fc0778ecf1d921b042268ed88323027c07a8ed5095e0a4468c80ef1d920b0c15f8ecd1d8a120440d881920fe20243398ed3079a11ec9d3863908ba14a473485391c420dcc0c8448181ea3b54270847b0bcd0a460e8809f0d3603d476a84af019e330401c83610ec2206c41e84e108ee11ec240848308fe3b4c76789b30ce614e476282c90b421be44518291034202621b0c07503ea032c85684ba813f3b6c24c8ec901de34640798e9300d603d476a854f0d4a229440d86a9019641fc856809f092a0d84710454f9d26021407a8ed5019617843a8854e8933021403580f51daa12bc1628ec1102e212c72281db086b39a41fccd6f1c410a9e0388ed100d63b5c07a8ed501d2039c7648e93086a3b4c04582a71db60b1435d8958854f3b4c0738e9301d23b240728d1900d603d476a8ed7095e0fe476782a708ee029c24c84e11c86206416182bf10123b34762936927fe39a21fcc4af007e11e46ae42a79da6039c74981d101d23b240728d1901ea3b541538ec5057e1dc43a142a780b23b4c0728d19018e21f43bf82a7043e238c8eb83f922ed1dfe68c877f1d6121f607a8ed50ea21fec3b8914c8f8f19cc76d443581ce3a4c0e880e91d9201ac07a8ed5095e10d4a558ec11db23b6c3398ec51ba221f483f87c690fb0f242248ece8f8f03d476a80e91d923b0476d80e51a3221f43b8c617297510d60738e9301ca346403580f51daa))) (q (ReplayFast.packedGroup 6 0x6bc78e8e690202043c76b84af000e362c769866d1d89043e042800308623b442568d8b1d8a0b4c726833f1db63b4c168905d20ad014608780511a31043e01e8e9303c2053c00d80ee80a3044c01e8e931b12036c0f0814f005201c40a980191d9e000c2248ed9034e0144769810f0c32191c5ab83af0945014623d805082270064135410f85b213346d440db81b6064c6c480191d9e112c68c80391d92043c75891a321f601ea087c0db0326362400c8ecf08963464764805f02263b4c04983d319b61d4c3af899b021e3b12089c03d1d26044c71081e11b12000c00c8ecf0896346423d84ab00a1044e06d81931b120064767844b1a3200e476481591bb601742248ed9128a01ec3a9875f2346415c4cd8eb11da63b141e9810f843e45da06dc0191d9e05b400c8ecf08963b2400c8ecf1b12021401e8e930006346401c807b0eb6432c218882110de52ac2d882110392078c8a182c31d99014601c807b0ea61d7c04d8d5d032616c410840199b1211fc1f284d7007a3a4c00c805101b60ebc08740db9a32044c14280db02a1044e01e8e93075e3b340388d1900ca02140018113032612143ae87ef05ea44e415e82d31096012c0ec81d51dae349c7108e691da604347898f5e822700f474983af1d9a01c468c806508fe021400181131032205c40482f5057a212c02581d903aa3b5c6938e211cd24e94769411389c216c489b410f9d9a023c0488093254239a4762849f06c625f2028c0191a323b246c48713008711fc3b0880b103621cc698828b1db63b1433995031da500666c4847f008a03bc00c801b00a23ac422a8ed90bee043c7648eed00861d84009939e821f120c23f8045007a3a4c20b83c91e2a0fc430c87f31bde1fec76b8d1d0a5203d69048e2080e312c42578edb1bde3b5a01ec003007a34640388e2102ae33146ed40ef80063eca076c47f0e6d01c66b78070813b114476a4071807a346400180710139028e001809d8f1a112c7678e691bb606548878ed708a210fc76a886f0b6603e403bd18f1b1101c601e8d190006218201ec1f500ea05743d28ddb020a028c76b803d00e2424c0a78d6f0652037c73490a527ca3b3c76984370a7a26a476a4071807a01d40fa80a31dae05746ed87a510de01c403b809d2446148c767803f03da3b34734808703a201948f1831501da438c89c90b91b120a141648197228903b601f808703a2027ea3b8ec8813b07b408281311d1e424c29b8705069501de03a81f508d101c603a81f51ade1e92036c3c9083e20143ad8cda807b01d40fa815d1bb61e9417d90948007032c001807700da362407280ef00da36240728d19007a3b5c03b8e9303a203d476a85b31f3d01b601e8ed700ee3a4c07a8ed50b6612bc04e84e1103a1e8c100809f1bb601dc749806d0196064c0cb8070813b03d476a847f013a3b3a04fc0f51daa00f476b80771d2616cc2578041033a03e4767809d21d2026a04ec06d01ea3b54067847708f626cc7694077807a3b5c00180cf019603344b680f31b123b2403b8ddb013e1e3c04e8285051608b47628e6903ae08ac141819b01fe452a04ec09f0ec2032c06680cf12da36240768d19007201b407a8ed502a23d7404e8ecf1da611dc4d9409f80ee376c06580cd019e25b46c480ed1a32000c856849502b2043a03bc06d007a3b5c00186271cd2075c18880cb019a033c4b68d89010a03b468c803901e63b2407a8ed5007a3b5c2578eb119b6450c14b8753058a0afc3af8edb1d8a3d742f3406d807a000c37180f51daa14e403680771cd215543918577013e36240cb819b1d26376c0798ec90226016c02e8eb105763b3c14b847f15b5044e001853900da01dc734809f1b12066c6ed803d23aa064c37086dd1215027e01e80030dc614e403b855b1cd201b406380e71d2606546ed80551be501de001806d032622ca036c0f51daa00f476b800300da362404280771d2603b40798d191d92019401c8113013e38840c894051cd208b40a680991d9a36543ae41918e261e3a0a6c0f31d9203b468c800306e208b40d7889702b2376a089c03d1dae000c0eb81db03ba39a47108ecd067a3d7a087ce21013f043c904407780da362407a8ed5007a3b5c2578003019607d42d981d1013e3b3403b8e2101f23b3c08985a1107e1e9c0ff844b0f49044e01e8ed70a5210c476840f988fe43a4242409f807a3b5c07a8ed500da362404f820081df11743d2409f807a3b5c0e880f51daa16cc04284af0f3a1e9c41084e10e4e11ec76d8ed30ce60b2438d884b00d63b42036c0f51daa00f476b84af0006032c07280e901ce34647648e9300ca01b403b8ecd058608043ce8e45129901de08790f880db03d476a803d1dae039c74985b301ca38843d287630f4242b4148403d800611347498191007a3b3c0778d1900da00fc03b92fd013e36242268e93022639a40ca8ddb00aa000c01e8ecf01de01b407c80f51a3244743a887ef1daa031c29c91d11da60f646db4113807a3b3c07a80ef00da346488e87510fde05340018ed50196044c0c5920b07e9027e01e8ecf01ea1134077806d1a3244743a887ef029a3a4c0018ed50196065c04f8e691da6044c0c5853923a103be0a6844d1d26000c06580e51b1206f401e8ecf01ea3b540728d89029a000c2268e93032212143ae91a501de351c1b892fd1c42) (q (ReplayFast.packedGroup 6 0x65c7688e69099e07ac2d64023803237f493380071d9e44743ac87cf002a04640018055250e182409a906b1b6e0a147008477021639a418a8cfd004606648718ec500e63b2435f82bf05d9036e003911d0ea2469400c8119139a273c26c8d8900aa04d483580fb1cd205c42cf8ff480eb001c0888ecf00ea3a4c0c984d91b1206d473481cb01b5044674980070222044c7108105221e3b5c2d989e28227112c68c80070ffe064c3d18d32822310c4768844b1a3201747498019000604d483580fb021604147348d3b1c421dac2948ed70b4a14e4088905102e2065c6c48da3091a36b2088cd19000e1ffa087ced50032001c001810f1d9e01742258431089234647688111219604d47d88ed701f638842948d911f85044676c89451daa34640038193036e362401c84950ea61d7c04d905708ee3b4c1e98d0b1319043e08790ef1a31043e003800300ca44743a89059234a043c86582111dae07240f081df03c612bc7108e69073a3b344da81010f6e39141c58a0f0b1605d2087c007032606dc26c8d8881b7001c1538d18807b0f3c710401980323b5428780030a46147c767803d08ee008c05fccc51a3102360369437149901b63298a508047001c01f911d0ea61d6c3fa882100460fbc1f98ed1078e0f2c21e8ed31db2024c9f282630bee3b6c75888c30c7626e201ec5231d9e006476a850f000e01b476883c9011a02fc68c803f007a447205fc003198902362918ecf000611fc6c4861100aa18247498193036a39a40468fb31a3102360e58007054d01b629985231d9e147c2878007000610fc21e8d191db200fc88e89450ea21d4c8d287f500da11fc23c8d891da6184402a86090b820f649f28e93032606d40948539210e39a48ea8165039609c2036c007144e0fcc32b8a24807b372c3a94019807a147c290801900da332a01ec03d00f7000c03d4019800e169400c407b898213c2036d0a30fa900f623b850f0a463b3c2288d19007e001c21b80791da21d4c3fa802280334b6c76b40078032362403d8d19000e3b5401e8e930006174c04682112196078476b8e21086e110c768886f1d9e14a4036409d8fde117a046c0071daa110c76784371da20f242278ed9032600f474985d30032362403d8d1919b600646c4807b1a3200e40038ed500061d443a987fb0ebe3d8c04d8edb08ee131c278405188a2346200cc0071daa00f47498019036e376c03d8d19086e3b442218ecf0792113c76c81bb02b23884028810f10de06c4734811103c200ec04380ff011a1ce48a18977057a383430c407b800e0272028c03d1d26001c2e98ed48033001c76a803d1d26000c8c9918f1a3201940038ed509263b3c01e8e930392077c0f281e303c239a476b8ecd1c42021c0ac8ddb1a6a1844764847709160b0c76983cb096a45ec31c4007800e00648c78d1880330064028803d1d26000c03d85cf042101ee00c8007007a3a4c0f181e11c4205648d687691bb500660288007007a3a4c001807b0296044c68c80db0006014401e8e9300f6052c00c80bf0e66001c089828523520ac41578ec91efe1dfa0a5c007231e00f474981e11c42001c68c81590baa376c3088f97217d006603d8051000e00f474980030412044c68c801901b742fc9318ddb003605640a78e208033000c01e8e93000e014403d82090e66006476884ad00d60ac48d48eb105520abc06d41138f7e32043a2407b800e463c00c8ed1007a3a4c00180510422078471081e51dae14a40ef8e69010e078c76681c91f9e4984256806b000e34640ac8ddb0c221da423b8ec91bb20b0c76d90830d6241fca72405180323b44256806b000e00f474981b7036206ec6ed8e6900a234640ac803b1c42078403d8111013e0ccc0a983b50a22149c29b410f83c2043a088c03d1d2607840eb8ed7021f443c08884870b49027e68c8087021e4e8c3d9809f1d99043e02c800320da126c758913d1eb60aa406dcec927de3b1203dc007007a3a4c02881b11cd206ec00c8ed1095a01ac00185c70baa3b5c39281d700f63b3c02c906d09363d6c05b877f1d920aa48568dd11d8901ee003803d1d2606c473481b71bb6014468c85c71dae075c2d881591c42078401d801901fe021c76883c9095a01ec8a18d5d0e721d6c15e847912ee20844b68ed309ca13343508eda80a3463c0034019800e463c003803d1d2600646ed8055036e000c02881e11f6214c41084051800e00f474980191bb6184485f8699050a06dc68c84311d9e00fc03284d700063884865843d1dae3b6425781db00a2123c8d481df03c639a4766808701b63b2416191d281b70a8c164826e80a342fc02a81b70c220c94290889521c632d200ccd1908623b3c01e8e9302b238849048d6f006239a421e8ed900321b5c9f295071dae3b4c76d853d08f2474497f8262803300f47498d1902b238840f081532412001c04680030856052c1cf8da8800f006476784311b1200f4749800703be39a40f28ed71da20144710852902263b4c0f18ecd01b60344038810f1d9a39a43398cab1d8905362258ece822711ec66f410f8e4e3b6a003c03d1d26006476780db09ae0144710844b1a3205646ed83af0a46017400385cf0b8e3a3c2978135196a182c15684be800f036c01e8e9307760144710800300323b3c2258d1902b2376c1d78ecd03b2019c6c482110326) (ReplayFast.packedGroup 6 0x42e04381cb032a411207dc0711d2601dc76a80071dae07442d9820301eb048c76780070f4242b488e8d1909061e7400381231d9e1e84856911d1a3241fc76b80711d26004c68e80f911f6028e0518e2080ef01c47498437017101c6001810f1b1201c4260848b021501c60918ecf0126001c0018ed500ee3464032911d0ea203d476884c900e2038c19f8f1903c63b5c7348ecd095e391406dc2d10f8e0b22038c00701263b5403b80f51da213249f2843d1db2036c71081231d9e346488e90ad01ba3b5468c8065000603ec76681d9021a01c44d194d31d89043676c8ed5000e3b2436089e881f73b6476a800705ca3b6c35b89e881b707840a988c101b503d600381231d9e01dc68c911d0eb620843a887fb215a01940878d89110203d47109209021a078400d8e69010e03ec0eb8ed70996470207dc4ad0126000c84182bd01c6133476d819f0d420b14762873d1d9211dc87840f5895a03d400381231d9e01dc68c911d0ea24164856806500063f0c76b85c719ea0cfc73482bd010e074c84140f58026376c07d80fd01e901de03b810f8026048c6ed81111cd2066c02084511a323b3c0248007088211dc0874111810a004c6ed8007021a388407e81411dae076c0888dff057a10dc768886f0a523ef2088c10d1c42050476b81db0026376c07e8067010a048c7678049000e000c76a814d095e3b442648f19087e0af48128110829b12b40a5cfc30a521e1440287dc8247004c6ed8007029636242188ed1088601040ce819b1d2639a42258d190efa1d440868e2111f6050476b410d821a4822089c4cf0b8211dc0098ddb0b5e03dc0f581e503e21e7c3ce87a71cd23a4c766875f1042065408982751daa3b1433984e109623b6a060c0131bb607840f380c11d2501060098ddb029a048c68c80131bb6010404a80070eea1df2091c44b1daa3b3c24287610eee001c0098ddb0082048c0098ddb029b03f407f84348297000c2468da301260f4c8c0913c821f004c6ed8e690336346400380031d9e136476a84c10217174c27840b980a2042c76880131bb6001c001810f0ea21d5c3d1814b032606746c48e9d0172154476b88fb1c42079c20d8f5f1f4e09f41d1414b8982000c27880070b62170c0ff81d11dad043e0098ddb0076043a085c0131bb6001c2288d19007642bc0098ddb1cd2065408541138026376c23b848b1ee63622085c1cb000e07f207cc52907f103de0098ddb000e07bc0f281eb1c423a4c73481950ec5036e0d389ea80f72024693405da23a44cc4814043899e0952011c13500b63f1a009c07b0006008c6628d190026362401c805d000e10dc21e843100f23b5476c8ecf0eb642b406d88210086098c7648d1f1db501ee0098d8900ba000c6628d19000e0a1403d8ed50862462423f8ece80f710dc02e40138006004c01192870c121a6403d85d11da901ee0098003004618242be9287198a346407b8ecf00f612bc76b85c51f5903de218805c811b00f440d405d9da2000c0098cc51a32001c29a805d1daa110c2e1844f1d9e21bc76c88990b1a023202ec0130a62008c9338003198a34642d884ad00f63b3c02e84491db200f440d84e109ca52ac23b86b71d92105476d82d901df102c17a407b8046004c2d8800701b6447489984e08047004c2d880070326008c6c48055036e06d47498e69039601ec76781ff0f4242b488e80ef1a31026e2238d1880f7008c6c481b71d2606d473481cb0326004c2d8800703fe1e84856844b0521011623b848d01ee1382011c013032616c40118ecf008a346403d8e9301f23b54003849501361d5c76b87a31fad03e601184431d9d01ee1078012808b0534011c193002616c40228e210046114421f8ed51da212b407c4023832616c40038d1909b23b542e98e9300461d8a022c013032616c40038003020a443c76b88611a32136476a85d31d26074430140238f4242b424a4013800e008c0858ecf0226004c0c9807b08ee122c6c48045017f1104028407b804601ec08940138226008c001801309161822009c003017e004c22780228027362401181130982004c0a5801b005e001c08580230226130400184f108ee4624142858d0491004e76c80131b11052e6c48007092a1d4c3af80031d6213c423b91891dda0a141478ec92272268a009c007092a1d4c3d4810b1d9e011400c813500b63ac44e285f7047a08ec04b80130e69044e0858ecf004600640018ed3022604144308d19089e3b640a7813500aa016c0a58d88829f042c76780030226218468c803f1da6001c0c9814f1b12125423e83e6829f044c082910f1dae3b4c0118007051206d473485570a7a2782089ce2102263b4a0a5ceb10bee0faa089c10b1d9e008c0038451086e346476884b30f82008c21b8ed10a52044c76b4145807e4ff2089c023098a10dc76884b302163b3c2288d19007e0f2c00181110ea21fbc0a284f082233464087c00700f1042e22180228137001c01c84950ea61d5c3af87a30136415c69f8477068901d60039091103500f668c80072121008e76a8003021e02fc0888ecf1d26001c88e875b104201d406d80231dae16cc48e4023804600f206dc00308ee11fc3048d888047006493380071d9e44743a887fb0a6e008c68e8ed111821b5a011c1cd1d9e036c08580231b11042e003911d0eb620843a9875f0346))))) (q (q (q (ReplayFast.packedGroup 6 0x164c9a288cb034202fa07aca45146628842ef8a4a81b73f2c87b858b09f61374211829281830c0c00840bf8ad20e9205cd0a9235e0f0a051c0a3096a12f47b340a39eca12dc7b7409f8ae21a3440a409d8c32386a04dccc906ed023684a92cf22fd02060138bc880ef1be42c984f50dd649440398db510fe457c84d81cf106612c416894710a5901d60f8878280e3154c7c5406d87ca316202ec4f705b50166379840d18b23f2c92684d708b23fa2028c53328dd01269b992e10d062ca402487171c9e2214412883700a20174442882501621c5c02c81190a360f944784059910a2094058871711e245642c2853b04f242dc745405189ee23e2024c04900b20144377805d0d0648b4531405d8d062cfa02cc68316510126341805100922ca2028c68313c9012638b80511c9e221441285150d9e0122028c68300a101267fe8885104a1a0c38b804907ca146c028c11f14c5012627a84f30d06012408f8aba80933ff4341888d109222143cb87170d021c6474593d71fce23c470e85a902c602540d58aca808b1bc442b862280870cec30f939b100501066918d2c807b0994001403b9ebe33cc967855480271c7c95e821b0781001ea098f2c8007004c68c800300863b4c003843708623b54767911d0b3e1d42009c43f000700f474980030026446c90440039da200f474980031c4200ec02285291dae432c0c9918f1b121144020404580863b4c7688045274e010c76983cd09663baa01dcd19008a004c6ed803b00863b4c76883cd0966001c0388078808b004c6ed8e2101fa010c7698ed1096600f47498007008a3b540248ecf029605ac76b40499c4201142218ed4808b11dc0218ed3007a3a4c23d84791b123b3c02c89bf137a06ec73481d30026376c0218ed31da212cc035803d1d26112c68c803b013d00f603680491daa16cc0218ed3000e0114768803d1d9e01744264045808a00f4767404580863b4c1e6806d00923b542d984b5000e11e402e84e11a32206c046907f203500f602480751b1201b476a85b303a2001c001844b007a1e8440d804503fd012603681d100863b4c0098ddb000e01dc767804900a2114421b8d191da201e4856869e80a30204028408d80da004c07c8529014502060098ddb00ee3b3c02480431da601b425a800700f21d4421b8ed1113223ec710844f0102023476c8ec9128a07cc30c408d80863b4c0f393b10181020600182c3057e0b147668ec51db60244040407780ee0274734808f011a079c04d80431da601b425a81d10026376c003800300ca00ec03c87510eae1fec3f782b30f460af40ff80e309863b441e693a70b16118a046c06d0026376c0038e21088e346401d80790ea223ec046409d80da010c76980131bb614f438a809a811b10bc76840778026376c0c9819d09263622022c193008a368a036c06d1dad01d60098ddb033a0102036c08d00ee004c6ed808d1d9e01240218ed300ea3b441e684b3000e16c42e185351daa11e402e84e11a32206c22a907f0fee3b64440806d07e102360218ed300ea3b441e684b300d6004c6ed80070006112c2248d191db200ec03c8945007a1d443fd84210c32258476681cf29a63b1472681eb03de39a4710819527f901de0218ed300ea3b44259806b0116004c6ed800700063b3c03b84c508a2113c68c8ed9113244744a286190ea213e442582bd01c607ac0f78e691c4206540a240779d9e010c7698075000e3b5403b84551a3244743a887ef10c6474203bcecf00863b4c76a84791da23b6403b8e6903d6023439e881b103241fc404888123a2186429c90ba811b251400186c10d6e3b242f68eda80ef010c7698ed508f2004c6ed80490966001c0ca80411b12023403b8eb10bee270a046c19501fe012481b407780863b4c23c80032952098c7648edb05b2446203ac0431da6001c2188ecf079610dc76a84ab08f210fc68c911d00e302743a8404da1561692021c0131bb601c474980431b1206740208437008636240388e930026376c0ce804102463b3c0248007017211dc05f4043809a122c76a80711d26010c76b85b3095e01d4768847709c210fc046404380ea3b440388e930026376c021843f1cd2346438a85392246044a021c1eb008501d60388e93009a122c76a80131bb6048c767800701ea39a404380ff0396065407b807700ea024c00182bd01c607c406d8ecc81ef12b403580490ef103d603b804d0922123c39285c519e901de026848b1daa048c76784ad00e23a4c23b80131bb6001c76b80f503a216cc0ff84e1032a206c734907f01f2347203ac04d09163b5425680711d2611dc0098ddb000e132c2328ed701ea07442d981ff09c2064c0ca88171cd223ec9188e20809b01c474981231d9e001c03b8ed5009a12a426484cb099a3b4476b80f51db607442d981ff03261efc68c889900ea09ca026c0fb00e23a4c0098ddb009a3b442e089950a7210fc73487151a31013607d80f71a324d9402685c50b7e3a62026c0f71a324d9414287bf0326013403b8ed5095a01ac07d80711d26004c6ed8cf51cd2070404380ff039615e42d381f11d9a362c762867321e23b6c76482d10d76417a07bc0fb00e23a4c0098ddb01ee16c467a87c31cd103de00380771daa048c767911d0eae1e8c256806b01f601c474980930026376c00180f701c60af408582551cd1) (ReplayFast.packedGroup 6 0x4dc00688e9033e14d44f5419f828227943418165033b195c9a2416582ca00344ee416582ca05044f2819d13ce194409b419d82ca06744b989ea833b05044f28657026d05960a089e502ca27ac377920102ca27ac0a089e5002206744ea8381060627620cec16513d605044f28011117606744ec8383138a0d5415c9180833b05944f58141018227920b2c50f0e3205044f2873105aa25cc1ad89df13ae279c28984f50bb605944ec838107060be44ea89c509fa3e8c2864165828227942ed84f526a20464781816513c614fc4ed4141833a050444989d5070a36f44e2419d93be06744f58141026e067c4ed868511ee068629889dc833f16540a0419d8a6a05060a086630282358409b89e32732067400a814113be1c443b289e70d361634218865c833b14cc0a0414b9f8a04320a0c9df13d6278c45c88b5001a00540a084772472100c4f38c590de61c34446884911063e1c9129295258e164c3f186a90d4e44042db414193d60034379814b07ca39940a0414b93d6276c4f186f318b21c3444688490bbe04da0a0c9dd002a3f7209bc13716b2052c57e89e9028214cc596414b826e2d640a2c82705a904de3858137022622144128b3902962d2c9dd8119240e2cb484b8144826f06740088b5101ee248c37781370e1906760ce8193165a052c1b2419d8e16051204dd35b0135066e28283f6833315b428c41978b0646e20cac5090cdd06462f782c68307074ca024175805e060a007c6ad001d05c64c4801482db1a146b2416b8be210a20b2c56d04d9053e2f58666829b40ac87a4145828a27a20a5c53516b2052c10787330a622cb44f48b3909ea3e14441882d029a069c1aa93bb276e114c74792e90e820e245c0874f0b1217a20a6c6ef127a2bf4008813f04a631dc5a8852d161e2d0c36585890b9639da0a5c9e90a6a05165ac8a650dde0514596811f0ade48b40a68e4f1686221441293cf07ca052c5a8905b07da2ba43648b1e828b2d64532814f16a20584089888d10922ce494781451695053e5ac81371f0a2ce209bc89315d21b2c12082470dce299449e8887013e2c7c34a840d026e04320a6c6ef14ca047c2b7922d1c9e2d0c4428825279e0f940a58b51277605820a5ca650ade224c62c915b06fe02cc64e414596b22ce46ef8a6482831bac1ad8b3909ea04fc380814b028a2d0c63b8e71106604640a0831705ee1fc20a5c4f5104620b429685930a6a2d2a0a2cb390e62116c5328e5b028a1a3c5a84145844e1a4458f4141828217642b08b3918ee20bc4128efd0e620d6c4b98119063a0c5c5aa86e30dba176c2da866316a105064468f8116b1048e08c87ca8223435444587490d3a406490e80f5252e36640884113834e4352088c1dd095e0b0c7d4410f9cb617340c0866d06f50436206858112562aaa085c13125e503ee1c893b706aa24ac10e83b4813f0e1404f40f99f3a2144436884f1f0e1a0c34e921b059648cc9de86c481eb1a7432a929881b730f455f40af982e285c09f8bb280b34a24961400d801a14cc4f5400d801a02bc02c8303140501660068a370de6016406d8a4b01ee1c344468849110e234446986e712461b2c12289d113f2164c7368d370ad60e1404f926b27b20e5497740db818202be00680af01b6292a057c923015d036e05780bfa12e0042057c00d142a28dc02c89d1070602bc5258161034e435478288851a9220dc20086ab271e2902057c00d142a274402c8a370de6235420380f70e1a221441b938f14821b2c12086d280b300342988a46801b14c44f1800d080e1bbc07c870d11063e1c07a858d0cbe02bc2f29295258e1a6c51185ab00b228fa057c531143628d414e92db2439003637780f90e1a220c7c393d5111a2124442883701ea14c400680af119a286c4658011053a1a4496d83fb145e39b491985b90d361a9451a87e31a1e1dbc22c83030f4639ac505816903f902be00680af053a02fc00840af8dde03e438688831f0e431c1c492950d4a1a6c9638593001a221441b80f50a62169407d8011063e036c0578a3e81f74a543528a1d01b60c7c00840af938217ac2c091c70d220044383864504ba430c07d844f22e602bc86e40fb8e0e3d4c321832f082e1b942798e5c801b1bbc07c870d11063e1c442883701ea28845199295258e1a6c524800d053a116492540f981ea1bbc32a865701ee28845248691053a17ac51e8ffd05b613ec51940f7880e316207ac6ef0a6215a426f80f501ee195c8818a3281ef137c2b486850dde1c349a2926b110a222c446858925b6164c40887491092332c46688cb1276116472081a10d8d03d634284df257615a42038c5924d6164c76e8a34817f14c407d80bf143e1a141818a0f034e03e205fc0fb0a62069c86a888d1092220c7c380bf14364b1c51180f701ea03fe2038edc817f03ec2988685017d03ee29881a721aa22344248885063e1b9c51b8a2511a6234452391c920e615a416893d9244a1f8c3b787a30fd207f41cb87c912a227e44498d4881ef0c0c29881a70bea352407d80f7144a28544a8909713a103ee18181a7143e283c07cc951212e273a07bc1a721aa220c7c38885106e0c7c29880bf143641cc96386a51446036c38385eb143a0bec86240bf834e43544468849110a20448fe856909be162496d8ccb08b239042b481a721aa2234424893b23fa)) (q (ReplayFast.packedGroup 6 0x79e04380891bc5062e44980010022062c4af91fb0d96221441b80870116079c4ab820d129e07c44a58e2d0e6639ac4ad41f18116021c4428837041a253c4088e071dca256a0f3c8831f0e221440881e71296381c830895a83cf1794000872f0aee051c34d82df216a0934742841083170004008888510221f14443808b010a0224343818b04620a7c49683850702236c4808dbd05fa249c636926d121201bc48f418b80020044365892c824b221442881250d06062c0dac001034e020c043808b010a0e441aa82fb276e4eec11f82311dfe17ec49985d90e0e1b940f38e7d1b2e06d42c841e78e0e04243258034831717d40008087010a0224060839106aa4edc9dd91d71b1a39bc4bc81b520450496442883710221f14043808b125a224c9db823103ce47ec181812512a615244ab90610316256a0f3c08501121a1c14f8381060624020c5ce0708da252a078c69d026d02f635d8136803b0bfc18d4001800214d44a140099d2e1a4c13e84128003250c000835b0a664d4408c8917124e03c448840018012000405e818b12e605142998933002a24040f388bf118e233446780f10b2600741c790390e99079e493891103ce245a0c5c9b71306062c0a2897a8317021c04482f9071e0db43f088ad218e269a093c083010a02c41d881a70e160e449dd8355024e36743178664827316941778f52805300a40188c15097d02ae36f85070a0614140c58139015600d2021c011034e0c7c37781f10d160a142fa81fd276e4eec1aa839105f608c49f182491ce63e6c194800304262af456686d10bba41cc2c980431cb907f6008909700220a142fa93b727760d541c8823127c6475c78d811905f6069c00a868b0dde044c9a28f9b1ce622141c086d1104a14541948c0883c31614348947b094e02b40f041f1832605840f881f384624eda0f8c193050a17d40f88161034e0e1434593cd002e435444288510bf6176400a81a7064e14720f8c3850d1605840d393cd1ce6443486a856b0d16221442885fb0bb2005428e8b4924de2b220f7d1bb24ce3eea0f6c39f1c91079e34e8930823b1a7408e41e599d2223a0c5c0330d2617cc0f240918122062a0f2c27b031507860498222831719e46ad867c80bf006c02f926f282a062a0ebcb9500222e420e9ccc906f106f621c9146821f043c1d58e6083430f84368819882eb01a49fb40c5818a47bc3dc411d9146217c470410387da4b4c0cc40f1a40e209442285670b2624a4075c5b90712145a054c4fb1b4101de17091f1077d010e16780428047041c0b381af004500b617d900d005a3052035ce131a1a05646e7406596ca00445b4401d8706164c00e811d003a11dc26f80770d4a1a8c2d880650b4a44a429c80a903f607dc03581730b5a33340f581ef071e32dc2118cb080d7132c2678cd519a2022c035902e815316c4032801d08ee44a426f8193113e32ea032c01d08ee137c03b86a50d461a742d885930ad633640328cbd0b7648a442284c3098220dc6698cd7271e0f3489393f480cb16c40fd81f700ca130c2608cd319ae0f340458e4a80cb13c488b80f101d6331c6548cad00ca1254856921080ef15ac3b2401d837a068403b819303a600740eb86910b6215dc23682eb0206101436f814f1d1605d43eb9120803b074c330870300ee1a4443485eb03260d740f080a9028e1cec00e84310c9107860e986610e0617ac0d0856b03c205a49c7907110721a6c4188643082e35120f0c6610ad6164c37c8ea303c22f5c1c787d11df507861c1856b0b261ba434189a508ea07ec4ff41d783ae21149478a490dd21a0c9398a3e83af06f40d083830ad620dc0b2938f1929074e03b81bd0706072c5ab81a10ad6064c2c986f903a6075c422928f149a1ba434192731485075e1c181cb0ad620dc0b2938f1931074e34888691aee0a74054869b18e217fa0dec1a100ee0e0c2b5869d258e0d9c45388ab0fb6209441b8849271e4a3c0de8a3d053a28a20d0c0771ac201dc91c85f50706072c5ab869d258e229c45587db104a21240de92390706072c5ab92c711562124947800d145901de03b81d3070615ac0c985930342075c6a088a711560594424824a83af15ac2c981d703f626946288bb90cc23a8a0ebca230cc23a8c4fe407783a6164c0d080770a6630cc4138a231cc62eea03bc1d3070615ac0f0807703ae211494788c483c314cc0f090c7115621249478a1883c314cc1c788271769074e1c181cb1322074c0d08b5700ee03fc61b4077870615ac2c986f903ae2114453928f0b6e1ca435a8d4100ed075e412940d1fba1a0442041d38706072c2b58c5502ca21149478a26839715ac2c98307100106861c192c7115222ac443884903424a3c513869d0ad60e0c1b392c7114e1f6c41288ab109206f49478533143106f61c1856b0b2613d41b485151fe616e20d1c7031269068637c83070e19067e6c287b082cb1ba489d4125824a1b2a0a0c19d0282059447a89ea82cb05940cf813682cb05944f1819d028200542af813113c2100467541658a7e05064ed8165026e06740a089e506b625cc82a89df13ce24dc4ee41658282279409b868302ca1ba44f5865721aa2214307885f13c615b40d0419d801a23a40b2814113ca1ba409b8683033a068c4f1835b0e620d344ef419d82822794341800d11d205940ce89ea8347) (q (ReplayFast.packedGroup 6 0x39cc2fe868b07ca2e641aa800100c60cc2111cb45043600442fa8001168208745a2821b00221c1c49081a70dde000484b93bb276e4b3459288ff162d087638383550a49086e0008b3f0436248c592421b967e2d140008dbd03262cf427f8b3082cb089c7778d42823b139c25240fd8d361a7407e40ffa25e38ea000c00112e603fc000821b06b61cc409b85330a6a00540b28845023a2b1451f8c8f05de404208ec6830dd21bdc328811c81ff03fc59f41f1a63a2cf2000c001168903fe0008b451ac214cc39885350b0e22ba000c1f1000203fa0f8c21d0a3900060f8821903e2086c9a58001043b14c490a41f1912607c2000c893000207c60b08b3e8003224c00086e7022622140f88c1b158635d410c93b883e3069c449870b043608649a584db002a01141aa8139005b1a4c8ab802c8273199409c400180020e640b040ff800205840898885043605949348b98800304dc59f889315c21a1c52f891b0dde1b9c10d80ff168219544b381f1000103fe10d80ff164a48546598b308437086c59f821d04462d1210ec21d043618541aa81608447087410d835b0c29087652f8383160d086e10d8893043a29c41c18b6e843b0e041c28a8e8437297c985838515c1086634093b7048a0b549dd8219025614dc7ca92e084331a040f793b7047e0e848ab8391006a0a6412292e083df0c0c8ab93b7047e0d549dd839103de086412c834921ce041417892aa8433399c06b41efa7760e4417d85eb0e0e1b946b181ee828f17cc01782810612080c0a3924e841b1a745f441d98d3a1bdc40a88a302ca21dc8af885910da07749a086c5059a0762104c4f70b1e1e54895401d803a0982101c3091f2107de5e08b5d103e29ea0f8c88706b1079e16c8bdc80cb2a0403291c3103d06ee06880d50b59044610c8992808b1a7432885db0d060c7c0898045243a03d47398865111614ac42d87492162188494b84ad037504261aa810880030004088404b8002012a0f1c0010c49076600093b48377000487f41b580021dca0d5c0010edd066e000910483230004425418b8002420a0bac00121a105460009026824f134c0b94109824e197c2f181910e0e1a3c4a4858d056a239c0848316824f197c48340998972026207ed43316ad039e39891b12539015e2358056807b0d6c4b9803c8133026425e84af1ed502667b484b11edd00e604c8140804b00e446486d91d46237c3988025077e04dc1c485350282026432886310d2e18340c58443009d026657d8b37169204fc82485930daa433a012c8df11924a4c15686d905e20bcc10b8024809f013c78886c11ea1013e35b86b91e1500e60008ea311be1cc4142912f1c7a019c0278077000600e4073809921963d4c07e81db075e078c787821105824ed42e98f4e81fb00e439888df1d4603f403b804f225e0efc3b482a319cd026601c8731009e06ec74c403980021cc446f8ea301fa01dc001819b1a56013c8978e3d00ce0a146ce803902a20bcc17883af1e5a049c16681d90a6a06ac0c98205013223bc3ae84a902e906ae6ce90cb1f9e3d4c358809d1eae10c421b84bd25663faa0a8cd2b0072000c78782c105d21f943e640fd8002013c2258f390e623a8c8978e3d00ce237c1428077231a43bc8c7845100063afc6f5909f1b3a10fc7a7821501fa3d0c0a883c9227d013e3988ea3225e38f414283c51d4a0bcc0e681ab231e3ecc6ce8037009e37ac0ab879083573a8c398912f170205020cdc19b0e62237c7518077225e05045c083af285e2bea0cdcd2b0e62237c751807700060a147878afb166e41dc09f80b91c79062e8e782e506ae42820b4cf530c3a3d02093d2a10dfd04965938c2d09be319207cc913041e1ccc62984ef09d2332474a83c2809b14e402685311925013629c804d0a621692026c04d02d23a0465c801906aa0ee41d5915d1d0e0e3c5f58bd3177e1a24939404d82d2050474083830aca064c72f81fb06aa14c451c8be509f60e3c3ef40199292013428f8018809b101c14d824704823b0c39193811256013418683550e121794372404d92460f44203853119d616946498241048e24ac8bf925b273a366a00cc5310032324c00c85890aea154c23984070256423200cc12b080e42340958019026638dc20385310aea04cc07c847307c6109c02640f9806615d419b4019880e04cc71b908d01fe4f0429885a506260c443728b570e121a3c0cd825902d61ef400c8f410c3e3d54358943d26b9022e00080f881133adc5ab40878b2e1a9c73640858dde07dc2cc90d681071a44233871d0ced000600080831ffa1bbc0004083910a21443cb87c5106e04940c580870116020c4d6820d1cd6079a041c001137600449db8231072203044c18083010a0224093802f047e152c5bf896307020a7a093c001137600449dd8119276e0e440418087010a092467281b50e321c5c34481ab131e049c476418b91063e1c4428837110e000437380830112062c44986cb0462258c0f889ad0b963ab44c7828711da080611281ffa66625020fec68f20c107c617e8001010e022c106926d03cf267c29889b68317260c442818b106e1f6c3e28087011602140448893276e08c44b1838106d60a7c36a87170d1a151c4c780c31359062e44987db1306062c0f389468317021c044838106d60be44bd4125824a0004008818b1259) (ReplayFast.packedGroup 6 0x504008801711264c44531874b1669014e0108b28802f14c409b81410022005c0d3853f0dde3ff44428883110e209441680ab00a602fc5948af9163613d422d825318ee15b428a8a630162048c00040bf834e1b9c62c8dbd0d1e0f9489890611fba000463b81f680a700443738b3500a62b7a00bc14121aa22144418825105a02ac00b82ff017e090436540bf910a209409b801115ca2cd49b98b2908b6298c29f8b1b0ada23dc975838102322c2c3e5813a815700440518b29166a0e4400880a315f2116c1298c7714c62c2c000820f025a3982051c2470d95005e86a888700221b9c00b8b3515be14fc029cdbd162a027c52e401780a6092429f801680a74354441882d0282014c63b81fd0001014e86a8885106e209439981410b2a32740298af115de13d422d856d11ee295456b857f01f2028a029c6cb02124eec181835500a6450435e868f0ef502461aa8c148057140c28286df0d2602440554011802202fc34481a702262214428810d002e08c430083e501fe3bfc01585f50e16425c08740bf81fe004484b80bf0d06195c0088113110a21440868017046218041f28e73005603fc2fa870b021f08fc18183550d263f8c8ab802d0da604e2060cceb000102fe06080ff017e03fc086802b02c2069c5fe8aa51fc60e0c62682191e0903fe00880ff022622144128851034e043c81681a0821f03fc086802b0d26043c0898885104a21440d393b7277608c408c8efd022a17ec3418c3a822b044c442882512a9043e2ae8de7002903fe07f810d162503fe07f802b0e164c4429b40ff821a03fc089888510a2221c0d3802b0dce005c11885fb1dfe17641818243047e043c826860f10be00045938571153206544728612821f043400b802b04860c0c07f81a70226221442882310bf6176477f880727761c1c485410d80561c2c010810b883214da07dc0210a6d00ae07d802b0022044c4428851034e0c7c2fa870b276e4eec1c8835504624f8c8eb909d0006044477a86650e0e074486e83a10e8103ee01580110226221442881a70bea1c2c4b281f306062dd49db839106aa12fc12491d701ae03ec3328ba71dfe4b8c19080dd073e0b8c1a940fb92ca0e449db82492776443410e908701f61902021c553000100ae02180110226220c7c385f5276e0e4408584bf04920e241d0839f005624e4755835523f214c48fb410b8e664edc1aa83bf27c612fc1a491390fcd03ae8ea8000808f160c0238e2702624cda05ac19d14a646dc56e40b1961e195c58540ad91262b9a051c2fd23f2083c2c4851510d60464000810f062d026e825819a811b0edc25980a280cb49e413e86930cf63dd431f4059870a4a3202ac23f1f69011679b8f330a7a39ea019d1fd088a05b425e82c50089008629980550a620164008802100660a7400084010b021bbc0468d7501363ff44428883106e3e1c0328699015a3f8426b849d08b23ddc0758bcc815b2c246a08bde80cb1bbc7fe8883105a221c44292c91aea1b9c0008b7300ca217c07592d525862e7a046c03313160f441288241048e052a02cc531004200cc14e800100aa10042c0928102820064649810d278a1a4427d805908b2127426b85b71b4221145f78beb150e35cc5d9405980b20ce40fd8a86804314c44918581080204c4293850709e6003402a808d032600cc14e80010b4a026c08a80b5015a02c476191e1043e042c5d2810d02362f4c5f58bb316d21ba41c0802082372e9408e8c87182e2e543748381023504762af813f113a4a2c98290cf1b4236ec714898509624cf2086cb0917ca40a4641410b8022393c4428883111a20dc4168849021631f463b8bde8217157c7c792910b71026e649801121e500ce019813108021a44326858126d633ec04d811d199208d204dc5810802149c37186910c9a093c05692e709ce071478c808984fe026a019c5310d2216040f6829d021a324c200936b0b4a01540198ce11d5e3e4c80e8cfd256e353c339808880670bf4200814700661b340854089886e113c9098088828f16049b58147211107b600c810d8b021c9402a80110b0210049b5829d028e086c02b810d03da10ea10dc147000216046ba90f31c9e221441b82fd0c2a0eb470a83790216058c29384f30a85075e0eb83751b7249445d041f19d062c220f6c12b107501560f8805509ce13b420093bb026604ac9db835503da262c227895c83db09249f1802b03da4aa489c90e683e310042c0869926d6338409993b706aa0a520e8c2fb07224edc1aa919924b901569dd86911a9e01548c785330802160424e846b26d607c428f8457210e07420f8d3e50a3e421a0e8c12b211a19920d1c577000104ee12b800080bb2b7402e8ae2824b1b2c2e58eac81ff1a0c9b340eb9e2e304a022d1fd127607440a8400183e201144138533000204ec29a8b31002a086c07580ff126204943b240ff802a086c5ea804506b603fa075c0450d3603ac648869d0346323a075c6f9002a01142c98223106620c4455884701d61cb2111c5930446089c34e8bdb18ca31e47f7422797b23fec63142238d36068c022421b808a28ec5178a41143a137c3888765147e1a6c0d141f1808a14d402282d506b605045988af501ff011439885a5027e07c407f4063a18e3bbc11340458436088c2ed8b4500220114089888510a2069c2fa93b70462)))) (q (q (ReplayFast.packedGroup 6 0x28667885f719ed01ae08c815d02b201ac2fb8e0a80eb083c3998119198608ac074929b019e03342bf81c100ea0464107857f03821ccc661822b01d24a6c1e280a1019e07ac4898303066a0cb44d780d90f1605fa115c119041e15fc0e09311198608ac0a094c1231e1e0412b825d89aa37741b9833527f1095e08c820f0afe0704661822b07fe244c4b093110afe1ccc6de8da70cfe17cc05b86e10cb20e32115d311041e1ccc1e182f5023215fc0e081eb22ca4c3c16c8cc31a36244c74a878b0456095c12cc6d90cfd095e08c81c103d60f0c8b2878b045626bc68d867f0dc20c6c3028fbf0cb109561e2872501d20abc00942539e9a14f473f4251843a010a114c1310451093e2af85630249093629c8586831b14e40c6418f8a72063a000c5550001092e2ab80008493156400042478ab60002120c46d000108f62388000830b0614000423b88e60002116c5a3000108ae2a88000830f061c000418183020002113c509000108962858000844715e4000421d8aea000210dc5730001024617d809082071a2408141bd886606f202fc05b00bd00a6180802884134c4452b403b819a00ea100c69322ad0066299801883ff159c44841fd83d225a207ec0fd0e5500ce349827d237e3a5c6e480330f0e4cc20fbc867028105860b08531024615bc037416182c2008400a41f38b1e40f2026c04d023a021444e808682ff05fc000400d801a2d4a0f8c00d03e103f600680fc83af00340eb41ed801a4f12026c00d00990066006801881b7003406d40af801a02ba0eac00d16ad074600687b4839f00349ce41cb801a19aa0e2c00d06e906ae006863c834f00345d441a1801a4caa0cec00d0ce9066e006922e832b00346c9416f801a0d020b6c00d25050586006927482bf003462f4151801a322a0a5c00d17a5051e0068c16827700345df4139801a2e0a092c00d189d048e0068a66823b0034568411b801a29da08ac00d1795044e0068b4c821f003449f410d801a2e2a084c00d174103fe0068ca281ef00345f240f5801a2ffa076c00d1855030e0068b68817f00345f740b5801a2a5a059c00d162102c60068b20815b00345ca40ab801a2cea051c00d15d502260068afe810f003455f4085801a2a1a037c00d165d01b63c4815e80cb4c54000405d8a060002029c0d7001101261f4917880770384044403385e6391c664818506f5005e613838f17d100462f593e904c21abc759400d8022224c008800d002e16c4019803b00a6000403788dd009243544418f870249014e02980170b1e157c01d8033002200341ae8e4f06861d3c7c48885111a135c25883890d360b4441b88491d7a073c7488459012615042a2850102de41440d5890d051a235a029c017201e003201dc00d06ba005c01d8e4f110a220c4468825106e3e1c42480530002163c89587af16ee37ec1a18d130e9e41440ea84b708f20b4448281aa80a7005c01d80110d9600cc006805309fe2972029c225129207fa01dc0110d960034815805300020804029800100221b2c120800d2056028c01986ef002e16c48ba925b14b615d42038ec302820c0c52e803b0626422452a8593027e357c1e38fe101da38ca029c00d05fa00cc00880170b1e014c52d80f721aa39b4443869b24da116474840538022005c4918b13026e137c1a14033802e00cc38c81370d0e072c56f404988063162019c0170dde22f401981930022003400b838511e6008491c91b5060602b48108137010a461c043923701ea0e4c0a8403380920e144798adb1c9e2214412803303260e1405a40339c9e2234424888b0e92004400b80f7006604da024c0170ad6472a008c0170022012458d856900a6298c02e8ae516fe02aa02ec011001a005c70a838923922cd2029c00d002e0044029800100da40c43a740539c9e2234424801100922c6c00b858f23fa04da024c0170022393c442888d104a20dc424804914c61a4402e80010412014a02ec0110092298c00680170b6201ba024c0111c9e2214024800d002e1b9ca218ae500422ca480783a90001012672788831f0e0044497800d002e04dc9b983a900ca458c000400d801a012444989230c0e008400b85b1124645d407b889307ad00360248011161600340088a63002e008458d85690dde4b84250400d80222c2c0068b3504a6425c57c4049802e0044024805d165213fc59a406d8b262cd202ec05d002e2c0c024876c80bb0124449801700ba0e0456e84ff15bd017602e8893002e16c400a8c9d2395017637788930d96005c2d880150d2a100c62c870f21aa04dc06186870bca017400040498022064c02486070706224c5854049802e16c400a801100922c2c44991cb15b21a1c09b4049826e005c02481cb1645012600b85b1002a01b402491ca80db005c05885b1002a01b43429239016501b69a2806d122902c600b85b1002a00440588b4f015a1bbc95140b1802e004437886551b321a1434380b301622ca44498adc8167004458d8893193902c637886550e1a221441b80490326005c20180b306560002055c3852395005e09b801700222d1c4498ae30d0e1b9c5998f85110e02ac0109239002a2d248e5881f243a0e04530859d161201bc00040ab910a20944438011168e224c57186cb048e1b9c58c809f14c2248c00a8b2723963bf41c0811916121f2c17e813a802f) (q (ReplayFast.packedGroup 6 0x741d683b31af500760418005001e4ae403f8013003231bc03980210b7a05040fd805301d6058c02e8251043a05840ca800d0dd20074392938b0cda046470480ad00de0e240b7830480a705b46c08d9b00ca4d3a00ec083000a05040fd800f257201fc00982fd007600842de807302c200646379093032a0034374821d00ba03ac1288725030a08f411d866d0cd2038c704803500a6407400e80750232164c0564053800a0174128800f028208bc02f92131af6014c6ce80f3009d020e007811280ff01cc0028019004206540078141033a0184089800500320034374814100d707ec0b0800510f621fc7c38799109206a49478163028e07b40a580831a81018605a811c80bf017410e917d062619a4060938b00d500d601a908900be01fc030401385fa00ec2f5886304be227c1199357043a01746d984cb283a19fc124871f00260bd412e83c280e701cc002406d800a0064010819500d901d60cd8d6680e700840e7406d800a008406d8161003200340a0806d012e416c625812480db00140a0802101b6028409f8019001a1ba408481c503ae4a3c0d2806c80df0e146b8405382a202fc09080fe801f14c4002c05306ba003c002819d012a0224037406b8862191a031c0dd2001001629b8063041e1ccc489800f09d613bc10481fd1272079c274857f1b7a001406385c300e9018e00781410e6601ac0c9805306ba018c04a91f90b12369c6de800d0116031c061905307021f4c074889b00e5014e03780b30016003c04a8053011302ac0fb812280c7005429f80a2801f02ec044810b016201bc05580a9001a003c035811302ca018c83180b2815301bc09b937501520754089869d12620502007c06f09ea02ec04486fb021602c409b80a3001e02540cc882310563e1c43f80cf039602cc9888d43022502ee08580b100de028c007809506064edc9dd8231048a046400680ab09ea040c0cc864f105621fc05d81ca81a308ec0c38034819f385413e8693071203f2065cb090706047205ac085010e227405a40ad8326036c05683850359031e1a793b681534dd404f40a78dd613d437c873e814702c42b6806e812b04dc04a868501610256341800d03a2091492f409383d20632047c2230e49020e2c480ea80930bf4024406583be4fea02bc02f0612088410f946727f5014e051838502450126a3393fb06f9003e375806e8017002c347804880170124987800f0b0a002c0be840300ae4232007d30f001e014c0378561009204dc08980b109be020a029c0190093023c08980ab018e032c024858b0606050402980c701960124181814105fa389c0988fcd012a058c945813b09be02fa024c5830091014e04780a70b06014c06780891b4202a4279806501260922067c163254e0602065c08f0a6d031e04780fa814f014c127817100c9025617e837d269e33f40df408fa61e1a44047805305fa02540bc80f9011647e42f5878b07fe134c8b2867f06e63cd204ac095014e014c2bf820f03863b1c8fc40a786fa15fc02983e908490256047805326ae171c2bf88fd019e1e2a047c57f0093014c0c0808f04060bf49ad804906f9020e2c78fff0dfa0f9408740658302017409785830302023c10190812569003e0c080648017496402982030016033c04a81c10c6a23f417e800f22ae1c2404181290a6d020e06b803501b20f540414095a2ae1c9404a80df24b2046c101806503260d741d987b307720de41af86e10cee1ab4269826902da38ec7868f2b1d0249dc08082c322150256067805308ce11bc47e83b306f208d4371812f0a6d002e92c8053023601948ab8115038618d404a8ccf0016032c05380e521b6402401882fd06f245f40b6815501a1002e101800b016e074c18581e0812b019404a8c5321b5025608d9157022a070c92c8065018e032c05380e523c645f404a898701a5034667f8140812b014c08d8caf06de0e240d381c3012a18d40e0820300ca455c068810501a705040b68cfe81a3093c01a80d70f7a19dc216816d07c60f940448113026e02c480184df23e61222063d1570236314c07140658446019404980c701a2034c06a80f1261e3ae2032c2230e4a019408f8203011e04e4371822506f20df401a82dd040d04e611185c50001047e116823d01e101961118065047a03c412484d32405046e13f837d06f61b84a1f40658446023c101811b197e00d41198064823718cc2124115840a082a047c22704760922029cea102fa023c17e834700a6387a087c79b03a904361298f4681e30604111824a81774c4477140058116165404585e50d1e1ef46de809f00d61ccc05d87250af6086c8049267039e001204fc08b0bca09dc122808b8a7e0684006940b013e02c49888137021e058414286e903aa07640e583030112022c1f6810c813f502c0d081d5001a176c374813701e202c4051809f07c20436298806e813f213c42888531f0e21b404f92330d861bb4091407380e60452074d303028e052c0af838f25c901d603a825b200d030e0a0806b0272046c061810d015a47e41f6813f116102860618097027501d690985d680d714d4298806f0a6a01ac0a0811f024501ae08c8733041e15fc661825506b61ccc2bf820f00ea175c08c8cc326224c3c24b9417231e43b40e085e91ade0504676806b081e0032035c06b0142055c68685f71a0d) (ReplayFast.packedGroup 6 0x498400e81c900ee4b8400f802f042a49dc11b80990f5a05d2017c005003614cc398801315ee2bc40ff8af2803f00141c487310782004c930801d0c62006c8978973077e45ac94e864f285a0e7403b82e70a6600540fa8351003e176c57d402b800a004c398838907820efc299805522d650b41ce800f055a42e48718ee9034600bc18b83011f1a0014009873107120f047e783bf12e6172407984f1050a003c9f2801b225e01dc015402f800a004c1c48731077e0f040798fcf09e2006c8978973001e4f94871916b285a0e7485c85c9050a498400e80770a66499c028802b807a00ac1c49359264a1c9c014402ba4ee3bcc73a8110805325bc7a28d7f1b3d007e09b92e10c623f042fd937710aa2144424886d222216e2007c0050e620e241df85330782004c00f9261113e50b400e800f048e1b8c1128315062e45bc1218134801f00143988389077e007c2998013001e093439283c124c203cc01482f5055a0c7465a8037055e0a94142843d113e3f3c4b985c9089e023400d912f08aa33e4224916b039250b403b803d059211843d581751fd61eb487e8d828053001439883890782004c930801d0a662324014927a801f001439883890782004c00f9261003a0efc299800f0ed21904015929d00523fda015c44910e100a60128004801f001439883890782004c00f926112e6006ca2c83bf01e60c5c18e86dd0602438c46481bd05ea112491f800e803f00143988389078200a40d9801f044500a6002873107120efc1e080f3002600a4070814d00c60814299802b00460c5c371830100e100ae009802900c6092c00fc005002600a40318731003644bc1c48d8f003e0efc16c82bd007a01a401584550892113c2308045011a00b601f87e5031500ae00280290e620e241df82d905a60964464401f800a1cc41c483bf078203cc009802901c2053403182d905e20af44b9801b28b244bc218843d086e10fc8e2929d119200c400f83c707b60f7488686dd07fa02dc2fa860d062e1c8c0b382491b1e00f43d58461008a0434034803f07e21fcc3fb804b03c63d52014c0050e620e241e08205003651641df80f301c600a4213918105e900a6002873107120f041df80f305ea001400d94592302008436e923f08922322010c0050e620e241df83c1062a0c5c15681b91dd10076002873107120efc1e080f301dd006e0a280048033004493b40138a6a0012008c59d0b1e2cca007c24320f500362c78a308017018c19f4005800a0064006800b001e031c0ea85db06aa4f2c181819d004206540b093b7046220a2007c00500164eec09593b704620d549e583910032003410c8693005a08040a786f503de0754a0586650122000c1c4816b275e1e4a005c00500420044a2c87090026002c007809f003a07e400282fd02861c2411f86b2801f00a400d800500320044384801300160584a2c800f00564d44017807d018205b40198835006a058ca2d80aa806b004438480130016003c0198f87260648f48f14033908606aa017c05700ba3efa015d10d1fee26e402b805c8037006c009800500221c24a2c831b062a04cc01480c5045e1aca014c011000a0064045800500221c24009800b033a00640108195001a1ba40a0806100da01ac089401b800a004438480130016424c0a0802105fa14c4030806d00365094187819b1abd006e00280210032004c008870900160bf4a2c91830a620504030819d032a058400686e9018205b40eb80590225002e00280190042002c8f0819720aa0c340234013800a004400c8141025631bc4758029281619940098583033e112c3168ced07723a62009c0050042006463781a1001a00440ea85db11d608c4a0585fb10aa21243328531005204ac0a08161002601847e080cb07064a3c0a34013a1661a4c70a827d101e0adc6764011800a00842f5801328be004400d82fd029200cc74b827d1d36050c11f80d1009200c4804401b8022004c002800f003a141c00d401d828200140108019001a1ba40d0806102c2424c00e802b007603ac0b181890ff200bc1c193b910f621143ec90c1006900ee0a0806102c21624894802f07064ee443d8845206600d60a5928f01ed00be0a080af01ea07c458480ed09be385a015c005212605040b68863031e013405781f11c31007600290930282008444f8fcf275648a4075804d02da02bc07a8b091ca603b200dc01100261a4c002801902560c044758029003642a41dc81170e4a077c0c6821c803700140958011002600749c5801a803b23ac180812b00621a4c2f580210e42087400e90b9286a19f43569008803b02e41e18093022d006e009802f000a006447580290256006c0a0800f00221a4ca2f887521be1d5400e8f5f19e603ac02680b2803b33b400e81e48023004c349945f000a00842c191e1032e4154098819f1a5e00ac11f830d02ee1d542248443089610c41dc8011014a4c02009c005003200840a08c6f2572424c00985830016478482a8131061a011c36d8409045250549c59199089610c432386ad0d5e045467681e5038e0aac00ecce30d8204da009c005003231bc84992b9001e00840a0807300fe16f4009801d010a021c08e813f0b26359a00ec005001e4ae403f801305fa00ec01085bd00e600646378141010607ec029805d01d609440c2823d0476038c01a82811c12))) (q (ReplayFast.packedGroup 5 0x10f421b843f001a0074797861b1e590076001801d0c363a947a783af017a3c3a00ecf571d4e0ebc0278136801b07d4006861b0fd60502006c1f500263d4c79c8f4917023d3c00689a88033003c30b82670006004c04e8e7516661154224844f0082005c2d98f3f0c3e3d4200bc00b2726005c7a28e9f1e7e0ebc05e8f06802f187c79d83611ea1003e002801905ca0b74a1582d7001e004c3988973225e0e6c94f806324c2050400b8b0d15f62d2444e8b36802f0014398808f0d02088c4b980171192027436d93e50085005e002929f002e002c3278663087a113c09b80411c5605640178889027e06dc59a83870f761a743f6802880330014005801300c63cac06e81531c62076c033800f057a0384066873107820c6400b83bf0326053416c8f2f097a050469081671cf2026c0c1400d8b3a0032007c00f00260042007c005001e0374070801321b6002c795801903ea4984398912f0736415471d8015028204fc45b81f316090066002800b1e560b5c94f400f81ba038400990db264200140058f2b05ca3d5416e8ef32856000c16b8f0d0026003c930897320aa005400b8d291f062bec57b86bb0df9005e002845501cd003e94f80048017001400983890e6225cc1e083bf03ea03cc00d800f08b24f94005801700324c8400e82d9007a39d400f401d800a004c4b9873107120f040fa801b001e11641df80f30016005c00c801f26424f9400e803c803f2cdc19c8be0803b39d426686b080330014009873107120f041df80f3001e002c00b801b225e25cc03b8018802f00144b9800f27ca1cc400d912f00ee0e241df83c101e614cc00e8193011e088c34080210dc60bdc36e82fd0002232401181b10c9e198c22a8449089e0c7467c8231055a0bd468f82bd002e49dc0ee8030802f001447a800512e614cc00d801f001e11643988389078207d40098017004e2cdc5dd8be110262fb2013c0050e623bfc01385db109e029c5e84017a7862f9c5dc8017041a0322010c005003a1cc40478223001e006ca2c8389077e0f040798315062e00847ed8217023206bc09680010db60f7c4649177089e084c0154031800a25cc00793e50e62006c897807707121d1c93b8099007a37d41918e3303221d74242402b800a1cc400d912f12e6003c9f28cf90d0200143988389077e0f0407982f505b225cc00793e5003644bc03b803d005e0e2419192771c06389404c8ca6803f00143988bc501022f1a00ec0050e620e241df83c101e6004c93082f5001e00ac1208005003600f41668731225e25cc00793e507120f041df801322d60c7486c8cf90a6632d401b929d089e04647e785c9050a) (q (ReplayFast.packedGroup 4 0x99c00180130a66005400091eb0012003404e84550892113c02080110b12218c0b98f610952132c9a88119002e38fc7a28f3b1ea23d2c20e803f123211e48e8880b0fde42b43fb881702b60fbc1f884e31e02269200bc069059e187c71a8f3f1e623cf401f91d11016203485681b5027a01e2008c00f0c2e099c00180691cea25bc25e82cf0c3e38d479881db00590036004801305420032004c00300163cbc9c9861b003a0032000c007001e185c00580010d62037c26984d102a64e5c7954001800a004c0938533001e185c13386b12976037c26890a1074e4d4417e805b00020024331817a800f0014007861704ce005c29980070d6252ec06a80df09a242841d3935105fa016c0048961239a00043319444801300149a880d5020e008c83580d7253e00248b24001800a000c00988c9004a05a436d82f5253e004410881b900460002003c61700161ac443c84a9099a13447948f271e4a001c1e68449083e3c8c03d87fc802f47ac007861704ce000c00580130032097c0dd801f1e5e38fc11c82a11ea202747a28455089201043b58016803f000c034800b00260b3c30d861f003a02749c98e3508aa1124227817300823cc4265801702b63cf40e68e58803b002c00982a1087a3cb200cc00f0c2e099c00c800d8c2e4f94001800b0862) (ReplayFast.packedGroup 0 0x141ad801b0026000c000800b0071000e4b9800480030014003800f0c2e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38901 : (runProg 6 (evenMask 217) (s38901,get4 s38901 0) p38901).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4157 := (m.poolC true [19, 44] [2] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6629 := (m.poolC false [34, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h20 h28 h63 h64 h76 h84 h90 h94 h96 h100 h107 h108 h117 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38901 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3647,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z782 u8 8) u32 32),(R Z4807 u76 76),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R u100 Z1749 100),(R Z5542 u107 107),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2586,Z7176,Z2586,Z2586⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3854,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1067 117),Z4960,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1939,(R (R Z5799 u107 107) u120 120),Z1939,Z1939⟩,⟨Z2772,(R Z7359 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4135 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5104 u20 20) u84 84),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u57 Z2102 57),Z6762,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),Z7675,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z635,Z4395,Z635,Z635⟩,⟨(R u62 Z1509 62),(R Z5265 u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2391 126),Z6943,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3696,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u65 Z845 65),(R Z4853 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u36 36),Z5567,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2634,(R Z7217 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,⟨Z1103,Z5006,Z1103,Z1103⟩,⟨Z1973,(R Z5844 u120 120),Z1973,Z1973⟩,⟨Z2832,(R Z7447 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z458,(R (R Z4160 u20 20) u84 84),Z458,Z458⟩,⟨Z1353,(R (R Z5146 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u108 Z2175 108),(R Z6839 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),Z7730,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z666,Z4584,Z666,Z666⟩,⟨(R u96 Z1585 96),Z5296,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2423,Z7001,Z2423,Z2423⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3757,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z899 90),(R (R Z4880 u76 76) u120 120),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u100 Z1854 100),Z5726,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2659,Z7259,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z315 7),(R Z3992 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),Z5029,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z6409 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z7533,Z2897,Z2897⟩⟩,⟨⟨Z512,(R (R Z4182 u20 20) u84 84),Z512,Z512⟩,⟨Z1384,(R (R Z5167 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2316 u61 61),Z6886,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3325,(R Z7751 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R Z701 u94 94),Z4704,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5465,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2482,Z7056,Z2482,Z2482⟩,Z3522⟩⟩,⟨⟨⟨Z87,Z3818,Z87,Z87⟩,⟨(R Z964 u84 84),(R (R Z4914 u20 20) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1895 u53 53),Z5762,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u100 Z2700 100),Z7308,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2052 u8 8) u36 36),Z6726,(R (R Z2052 u8 8) u36 36),(R (R Z2052 u8 8) u36 36)⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4232,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1455,Z5214,Z1455,Z1455⟩,⟨(R u62 Z2354 62),Z6909,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,Z7785,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4760 u20 20) u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),Z5489,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2521 57),(R Z7118 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u96 Z794 96),(R Z4816 u76 76),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1753 100),Z5546,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2602,Z7185,Z2602,Z2602⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3861,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1078,Z4968,Z1078,Z1078⟩,⟨Z1950,(R (R Z5808 u107 107) u120 120),Z1950,Z1950⟩,⟨(R u62 Z2789 62),Z7377,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4147 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),(R (R Z5108 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6782,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7691 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z646,Z4524,Z646,Z646⟩,⟨Z1553,Z5271,Z1553,Z1553⟩,⟨Z2401,(R Z6961 u28 28),Z2401,Z2401⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3712,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1794 100),Z5575,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2643,Z7235,Z2643,Z2643⟩⟩,⟨⟨Z289,Z3883,Z289,Z289⟩,⟨Z1112,(R Z5012 u107 107),Z1112,Z1112⟩,⟨Z1977,Z6017,Z1977,Z1977⟩,⟨(R u63 Z2843 63),Z7455,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z473,(R (R Z4164 u20 20) u84 84),Z473,Z473⟩,⟨(R Z1364 u28 28),(R (R Z5151 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2207,(R Z6845 u28 28),Z2207,Z2207⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7736 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z676,Z4624,Z676,Z676⟩,⟨(R u96 Z1637 96),(R Z5310 u120 120),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2450 u107 107) u127 127),Z7022,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3762,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z4889 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 (R u100 Z1858 100) 108),Z5732,(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2663,Z7272,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z319 71),(R Z4012 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),Z5034,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),(R Z6545 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2933 57),(R Z7578 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z519,Z4196,Z519,Z519⟩,⟨Z1388,(R (R Z5173 u20 20) u84 84),Z1388,Z1388⟩,⟨(R Z2321 u61 61),Z6890,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3335,(R Z7757 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z705,(R Z4737 u76 76),Z705,Z705⟩,⟨(R u1 Z1663 1),(R Z5470 u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,Z7071,Z2488,Z2488⟩,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,Z4922,Z969,Z969⟩,⟨Z1902,Z5768,Z1902,Z1902⟩,⟨(R u117 Z2748 117),(R Z7322 u28 28),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4096,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z5070 u20 20) u84 84) u120 120),(R (R (R Z1203 u8 8) u20 20) u32 32),(R (R (R Z1203 u8 8) u20 20) u32 32)⟩,⟨(R u100 Z2061 100),Z6743,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7621,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,Z4328,Z609,Z609⟩,⟨(R Z1470 u61 61),Z5220,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2362 62),Z6915,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3382,Z7824,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1718,(R Z5496 u120 120),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z7132 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3672,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z806 u76 76),(R Z4820 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1757,(R Z5552 u107 107),Z1757,Z1757⟩,⟨(R Z2610 u122 122),(R Z7192 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3866,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1084,Z4973,Z1084,Z1084⟩,⟨Z1960,(R Z5820 u120 120),Z1960,Z1960⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7405,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4151 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1322 90),(R (R Z5113 u20 20) u84 84),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2145,Z6788,Z2145,Z2145⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7696 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z651,Z4547,Z651,Z651⟩,⟨(R u63 Z1569 63),(R Z5279 u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2406,Z6983,Z2406,Z2406⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z864,(R (R Z4869 u76 76) u107 107),Z864,Z864⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5711,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2648,(R Z7248 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z293,Z3914,Z293,Z293⟩,⟨Z1121,Z5016,Z1121,Z1121⟩,⟨(R u7 Z1987 7),Z6213,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7491 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4170 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1372,(R (R (R Z5157 u20 20) u84 84) u107 107),Z1372,Z1372⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6857,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R Z7741 u28 28),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z680,Z4644,Z680,Z680⟩,⟨(R u96 Z1641 96),Z5425,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2454,Z7037,Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3776,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z940 u20 20),(R (R Z4901 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5738,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2667,Z7282,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4037 u76 76) u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1149 7),Z5040,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z6633,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4216,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1392,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1392,Z1392⟩,⟨Z2336,Z6894,Z2336,Z2336⟩,⟨Z3351,(R Z7762 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4748 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R (R Z5478 u107 107) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u108 Z2497 108),Z7076,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3829,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z4929,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u117 Z1911 117),Z5777,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2758 117),Z7334,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u96 Z1210 96),(R (R Z5092 u20 20) u84 84),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R Z2080 u120 120),Z6750,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3020 57),(R Z7646 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,Z4340,Z621,Z621⟩,⟨Z1485,Z5228,Z1485,Z1485⟩,⟨(R u62 Z2368 62),Z6921,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3388,Z7834,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z751 71),(R Z4776 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),Z5532,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7146,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3627⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3690,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4849 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1776,Z5559,Z1776,Z1776⟩,⟨Z2619,Z7199,Z2619,Z2619⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1090,Z5002,Z1090,Z1090⟩,⟨Z1968,Z5826,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z7437,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R (R (R Z4156 u20 20) u84 84) u107 107),Z440,Z440⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R Z5141 u20 20) u84 84),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2161,(R Z6808 u28 28),Z2161,Z2161⟩,⟨(R u62 Z3192 62),Z7713,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z655,Z4564,Z655,Z655⟩,⟨(R u96 Z1580 96),(R Z5289 u120 120),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u63 Z2411 63),(R Z6996 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z887 u20 20),(R (R Z4874 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1850 100),(R Z5719 u107 107),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2655,(R Z7252 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z297,(R (R (R Z3979 u20 20) u76 76) u84 84),Z297,Z297⟩,⟨(R Z1127 u94 94),(R Z5022 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1995 7),Z6281,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2885,Z7516,Z2885,Z2885⟩⟩,⟨⟨Z496,(R (R (R Z4178 u20 20) u84 84) u120 120),Z496,Z496⟩,⟨Z1376,(R (R (R (R Z5162 u20 20) u84 84) u107 107) u120 120),Z1376,Z1376⟩,⟨Z2295,Z6871,Z2295,Z2295⟩,⟨Z3319,(R Z7746 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z691,Z4668,Z691,Z691⟩,⟨(R u96 Z1651 96),Z5458,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R (R Z2477 u44 44) u64 64),Z7048,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z954,(R (R Z4910 u20 20) u84 84),Z954,Z954⟩,⟨Z1871,(R Z5750 u120 120),Z1871,Z1871⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7297 u28 28),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4050 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),(R (R Z5059 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2032,Z6677,Z2032,Z2032⟩,⟨(R u121 Z2955 121),(R Z7595 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z548,Z4224,Z548,Z548⟩,⟨(R u96 Z1427 96),(R (R (R Z5190 u20 20) u84 84) u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2346 u125 125),Z6899,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7770,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),Z5483,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z7089,Z2507,Z2507⟩,Z3589⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3835,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u117 Z1053 117),Z4955,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1925,(R (R Z5793 u107 107) u120 120),Z1925,Z1925⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7353 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z386,(R (R Z4130 u20 20) u84 84),Z386,Z386⟩,⟨(R u57 Z1248 57),(R (R Z5096 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2091 57),Z6757,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7654,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z628,Z4352,Z628,Z628⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5259 u107 107),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u126 Z2384 126),Z6934,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3417⟩,⟨⟨Z765,(R (R Z4781 u76 76) u120 120),Z765,Z765⟩,⟨(R u100 Z1741 100),Z5536,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2581,Z7161,Z2581,Z2581⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3649,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z783 u8 8) u32 32),(R (R Z4810 u76 76) u120 120),(R (R Z783 u8 8) u32 32),(R (R Z783 u8 8) u32 32)⟩,⟨(R u100 Z1750 100),Z5543,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2590,(R Z7178 u28 28),Z2590,Z2590⟩⟩,⟨⟨Z194,Z3858,Z194,Z194⟩,⟨Z1070,Z4961,Z1070,Z1070⟩,⟨Z1940,(R Z5800 u107 107),Z1940,Z1940⟩,⟨(R u62 Z2783 62),(R Z7360 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4136 u20 20) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1274 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),(R Z6769 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z7676,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z638,(R Z4411 u120 120),Z638,Z638⟩,⟨(R u62 Z1510 62),Z5266,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2393 126),(R Z6949 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3707,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),(R Z4854 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1790 u36 36),(R Z5569 u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2635,Z7221,Z2635,Z2635⟩⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨Z1105,Z5007,Z1105,Z1105⟩,⟨Z1974,(R Z5850 u120 120),Z1974,Z1974⟩,⟨(R u63 Z2833 63),(R Z7450 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4161 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1358,(R (R (R Z5148 u20 20) u84 84) u107 107),Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R Z6841 u28 28),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3207 126),(R Z7733 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z667,(R Z4590 u107 107),Z667,Z667⟩,⟨Z1590,(R Z5300 u120 120),Z1590,Z1590⟩,⟨Z2429,Z7003,Z2429,Z2429⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3758,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z907 90),(R Z4881 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u108 (R u100 Z1855 100) 108),Z5727,(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2660,Z7262,Z2660,Z2660⟩⟩,⟨⟨(R u7 Z316 7),(R Z3996 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),Z5030,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z6425,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2899 u64 64),Z7540,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z514,(R (R Z4183 u20 20) u84 84),Z514,Z514⟩,⟨Z1385,(R (R (R Z5169 u20 20) u84 84) u120 120),Z1385,Z1385⟩,⟨(R Z2318 u61 61),Z6887,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3326,(R Z7752 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z702 u94 94),(R Z4724 u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5466,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u108 Z2485 108),Z7059,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3524⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,⟨(R Z966 u84 84),(R (R Z4915 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),Z5763,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u100 Z2706 100),Z7309,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z333 71),Z4080,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2053 u8 8) u36 36),Z6737,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R Z4243 u120 120),Z599,Z599⟩,⟨Z1461,Z5215,Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6911,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,Z7818,Z3376,Z3376⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1706,(R Z5491 u120 120),Z1706,Z1706⟩,⟨(R u121 Z2535 121),Z7122,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3665,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u96 Z798 96),(R (R Z4817 u76 76) u107 107),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1754 100),(R Z5548 u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2605,Z7188,Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3862,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,Z4969,Z1079,Z1079⟩,⟨Z1954,(R (R Z5814 u107 107) u120 120),Z1954,Z1954⟩,⟨(R u62 Z2790 62),Z7383,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4148 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),(R (R Z5109 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),(R Z6783 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,(R Z7692 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z647,Z4528,Z647,Z647⟩,⟨Z1564,Z5275,Z1564,Z1564⟩,⟨Z2402,Z6965,Z2402,Z2402⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3713,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z4865 u76 76) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1797 100),(R Z5584 u120 120),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2645,(R Z7238 u28 28),Z2645,Z2645⟩⟩,⟨⟨Z290,Z3885,Z290,Z290⟩,⟨Z1114,Z5013,Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6029,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2848 u53 53),Z7468,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4166 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R Z1365 u28 28),(R (R Z5152 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2210 u44 44),(R Z6846 u28 28),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7738 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z677,Z4628,Z677,Z677⟩,⟨(R u96 Z1638 96),Z5420,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R Z2451 u127 127),Z7025,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z932,(R (R Z4891 u76 76) u120 120),Z932,Z932⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5733,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2664,Z7278,Z2664,Z2664⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4013 u76 76) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),Z5036,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z6577,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2936 57),Z7582,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z531,Z4211,Z531,Z531⟩,⟨Z1389,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1389,Z1389⟩,⟨Z2325,(R Z6891 u28 28),Z2325,Z2325⟩,⟨Z3337,(R Z7758 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z707 7),(R Z4740 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1666 1),Z5471,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,(R Z7072 u28 28),Z2489,Z2489⟩,Z3546⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z4926,Z1023,Z1023⟩,⟨(R u117 Z1903 117),(R Z5771 u120 120),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),Z7326,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1205 u8 8) u20 20),(R (R Z5071 u20 20) u84 84),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R u100 Z2067 100),Z6745,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7630,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z611,Z4332,Z611,Z611⟩,⟨(R Z1472 u61 61),Z5225,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2364 62),Z6918,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3384,Z7826,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1720,Z5497,Z1720,Z1720⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7135 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z4821 u76 76),Z811,Z811⟩,⟨Z1758,(R Z5553 u107 107),Z1758,Z1758⟩,⟨(R Z2611 u122 122),Z7194,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3868,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1086,Z4974,Z1086,Z1086⟩,⟨Z1963,Z5821,Z1963,Z1963⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7413 u28 28),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4152 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u90 Z1328 90),(R (R Z5138 u20 20) u84 84),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2157 u44 44),Z6790,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u108 Z3117 108),Z7699,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z652,Z4548,Z652,Z652⟩,⟨(R u63 Z1571 63),(R (R Z5282 u107 107) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u63 Z2407 63),Z6986,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3722,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z871,(R (R Z4870 u76 76) u107 107),Z871,Z871⟩,⟨(R u100 Z1847 100),Z5712,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2649,(R Z7249 u28 28),Z2649,Z2649⟩⟩,⟨⟨Z294,(R Z3976 u76 76),Z294,Z294⟩,⟨(R Z1123 u94 94),(R Z5018 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1990 7),Z6245,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2879,Z7495,Z2879,Z2879⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4171 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1373,(R (R (R Z5158 u20 20) u84 84) u107 107),Z1373,Z1373⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6858,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R Z7742 u28 28),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z682,Z4652,Z682,Z682⟩,⟨(R u96 Z1642 96),Z5429,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2463,Z7042,Z2463,Z2463⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3778,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z941 u20 20),(R (R Z4904 u20 20) u84 84),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1863 100),(R Z5740 u120 120),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2668,Z7284,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4039 u76 76) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5044 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z6641,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4219 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1393,(R (R Z5181 u20 20) u84 84),Z1393,Z1393⟩,⟨(R Z2342 u125 125),Z6895,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,(R Z7766 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),(R Z5479 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u108 Z2498 108),Z7077,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3830,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1047 u53 53),Z4931,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u117 Z1914 117),(R Z5780 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2761 117),Z7337,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4121 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1222 96),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2083,Z6753,Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z7649 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z623,Z4344,Z623,Z623⟩,⟨Z1487,Z5229,Z1487,Z1487⟩,⟨(R u126 Z2377 126),(R Z6922 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3390,Z7852,Z3390,Z3390⟩⟩,⟨⟨Z754,(R Z4777 u76 76),Z754,Z754⟩,⟨(R Z1738 u36 36),(R Z5533 u107 107),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7147,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R (R Z4850 u76 76) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1777,Z5560,Z1777,Z1777⟩,⟨Z2620,Z7200,Z2620,Z2620⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1092,(R Z5003 u107 107),Z1092,Z1092⟩,⟨Z1969,(R Z5829 u120 120),Z1969,Z1969⟩,⟨Z2825,Z7438,Z2825,Z2825⟩⟩,⟨⟨Z444,(R (R Z4157 u20 20) u84 84),Z444,Z444⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z5142 u20 20) u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2162 u44 44),Z6812,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u62 Z3193 62),Z7718,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z657,Z4568,Z657,Z657⟩,⟨(R u96 Z1581 96),Z5292,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2412,(R Z6998 u28 28),Z2412,Z2412⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z4876 u76 76),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u100 Z1851 100),(R (R Z5722 u107 107) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2656,(R Z7254 u28 28),Z2656,Z2656⟩⟩,⟨⟨Z298,(R (R (R Z3980 u20 20) u76 76) u84 84),Z298,Z298⟩,⟨(R Z1128 u94 94),(R Z5023 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z6329,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2888,(R Z7522 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z499,(R (R (R Z4179 u20 20) u84 84) u120 120),Z499,Z499⟩,⟨Z1378,(R (R (R Z5163 u20 20) u84 84) u107 107),Z1378,Z1378⟩,⟨Z2308,Z6873,Z2308,Z2308⟩,⟨Z3321,(R Z7747 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z693,(R Z4683 u120 120),Z693,Z693⟩,⟨(R u96 Z1652 96),Z5459,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R Z2478 u64 64),Z7050,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z956,(R (R Z4911 u20 20) u84 84),Z956,Z956⟩,⟨Z1876,(R Z5755 u107 107),Z1876,Z1876⟩,⟨(R (R Z2691 u20 20) u36 36),Z7298,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4051 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),(R (R Z5062 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2033,Z6713,Z2033,Z2033⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,Z4227,Z551,Z551⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5211,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R Z2347 u125 125),Z6900,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7776,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5485 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z7097 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3591⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),Z3839,(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u117 Z1056 117),Z4956,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1928,(R Z5794 u107 107),Z1928,Z1928⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7354 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4131 u20 20) u84 84),Z387,Z387⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5097 u20 20) u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2095 57),Z6758,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7661,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,(R Z4359 u120 120),Z629,Z629⟩,⟨(R (R Z1497 u94 94) u125 125),Z5260,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u126 Z2386 126),(R Z6936 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3422⟩,⟨⟨Z771,(R Z4782 u76 76),Z771,Z771⟩,⟨Z1743,Z5537,Z1743,Z1743⟩,⟨Z2582,Z7162,Z2582,Z2582⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3651,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z787 96),(R Z4811 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1751 100),Z5544,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2593,Z7179,Z2593,Z2593⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3859,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R Z4963 u120 120),Z1076,Z1076⟩,⟨Z1945,(R (R Z5804 u107 107) u120 120),Z1945,Z1945⟩,⟨(R u62 Z2786 62),Z7364,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4145 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),(R (R (R Z5106 u20 20) u84 84) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),Z6773,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3048 121),Z7677,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z641,Z4413,Z641,Z641⟩,⟨(R u62 Z1520 62),Z5269,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2394 126),Z6950,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3708,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),(R (R Z4856 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,Z5570,Z1791,Z1791⟩,⟨Z2640,(R Z7228 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z287,Z3881,Z287,Z287⟩,⟨Z1106,(R Z5009 u120 120),Z1106,Z1106⟩,⟨Z1975,(R Z5860 u120 120),Z1975,Z1975⟩,⟨(R u63 Z2834 63),(R Z7451 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z462,(R (R Z4162 u20 20) u84 84),Z462,Z462⟩,⟨Z1360,(R (R Z5149 u20 20) u84 84),Z1360,Z1360⟩,⟨Z2180,(R Z6842 u28 28),Z2180,Z2180⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R Z7734 u28 28),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z669,(R Z4602 u107 107),Z669,Z669⟩,⟨Z1591,Z5301,Z1591,Z1591⟩,⟨(R (R Z2448 u107 107) u127 127),Z7010,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3473⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3759,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z908 90),(R Z4883 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u100 Z1856 100),(R Z5729 u120 120),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2661,Z7266,Z2661,Z2661⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4007 u76 76),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u7 Z1139 7),Z5031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z6469,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2900 u64 64),(R Z7568 u28 28),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z515,(R (R Z4184 u20 20) u84 84),Z515,Z515⟩,⟨Z1386,(R (R Z5170 u20 20) u84 84),Z1386,Z1386⟩,⟨(R Z2319 u61 61),Z6888,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5467,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u108 Z2486 108),Z7062,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z4918 u20 20) u84 84) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z5765 u120 120),Z1899,Z1899⟩,⟨(R (R Z2714 u84 84) u120 120),Z7314,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z361 71),Z4084,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2055 u8 8) u36 36),(R Z6738 u28 28),(R (R Z2055 u8 8) u36 36),(R (R Z2055 u8 8) u36 36)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7618,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z602,(R Z4244 u120 120),Z602,Z602⟩,⟨Z1464,Z5216,Z1464,Z1464⟩,⟨(R u62 Z2358 62),Z6912,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3378,Z7820,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,Z5492,Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7128 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3670,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z799,(R Z4818 u76 76),Z799,Z799⟩,⟨Z1755,Z5549,Z1755,Z1755⟩,⟨(R Z2607 u122 122),Z7189,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3863,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1080,(R Z4970 u107 107),Z1080,Z1080⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨(R u62 Z2792 62),Z7385,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4149 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1316 90),(R (R Z5110 u20 20) u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2131 u107 107),Z6785,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7694 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z649,Z4532,Z649,Z649⟩,⟨Z1565,(R Z5277 u107 107),Z1565,Z1565⟩,⟨Z2403,(R Z6972 u28 28),Z2403,Z2403⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R Z4866 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1817 u107 107),Z5709,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2646,Z7242,Z2646,Z2646⟩⟩,⟨⟨Z291,Z3886,Z291,Z291⟩,⟨Z1115,Z5014,Z1115,Z1115⟩,⟨(R u7 Z1984 7),Z6089,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u117 Z2863 117),Z7476,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4167 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1368,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1368,Z1368⟩,⟨(R Z2212 u44 44),(R Z6847 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7739 u28 28),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z678,(R Z4639 u120 120),Z678,Z678⟩,⟨(R u96 Z1639 96),Z5421,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R (R Z2452 u107 107) u127 127),Z7026,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z935,(R Z4892 u76 76),Z935,Z935⟩,⟨(R u100 Z1860 100),(R Z5735 u120 120),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2665,Z7280,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4015 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),Z5037,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z6581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4212,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,(R (R Z5176 u20 20) u84 84),Z1390,Z1390⟩,⟨Z2332,Z6892,Z2332,Z2332⟩,⟨Z3339,(R Z7760 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z710 7),(R Z4741 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1672 1),(R Z5475 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2491 108),Z7073,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3827,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,Z4927,Z1028,Z1028⟩,⟨(R u117 Z1905 117),Z5772,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2755 117),Z7332,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4111 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1206 u8 8) u32 32),(R (R Z5088 u20 20) u84 84),(R (R Z1206 u8 8) u32 32),(R (R Z1206 u8 8) u32 32)⟩,⟨(R u100 Z2069 100),Z6746,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3018,Z7631,Z3018,Z3018⟩⟩,⟨⟨Z615,(R Z4334 u107 107),Z615,Z615⟩,⟨(R Z1473 u61 61),(R Z5226 u107 107),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2365 62),Z6919,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3385,Z7830,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z748 71),(R Z4773 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1729,(R Z5500 u120 120),Z1729,Z1729⟩,⟨(R u121 Z2547 121),(R Z7136 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z4823 u76 76) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,(R (R Z5556 u107 107) u120 120),Z1763,Z1763⟩,⟨(R Z2612 u122 122),Z7196,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨Z247,Z3873,Z247,Z247⟩,⟨Z1087,(R Z4976 u120 120),Z1087,Z1087⟩,⟨Z1965,Z5823,Z1965,Z1965⟩,⟨(R u126 Z2815 126),Z7417,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R Z5139 u20 20) u84 84) u107 107),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2159 u44 44),Z6791,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3119 u122 122),Z7706,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z653,(R Z4556 u107 107),Z653,Z653⟩,⟨(R u63 Z1572 63),(R Z5283 u107 107),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2408,(R Z6993 u28 28),Z2408,Z2408⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z883,(R (R Z4871 u76 76) u107 107),Z883,Z883⟩,⟨(R u100 Z1848 100),(R Z5714 u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2651,(R Z7250 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z295,(R (R (R Z3977 u20 20) u76 76) u84 84),Z295,Z295⟩,⟨(R Z1124 u94 94),Z5019,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1992 7),Z6269,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2881,Z7506,Z2881,Z2881⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4172 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1374,(R (R (R Z5159 u20 20) u84 84) u107 107),Z1374,Z1374⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6863,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3317,(R Z7743 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨(R u96 Z1649 96),Z5454,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2469,(R Z7043 u28 28),Z2469,Z2469⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3782,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z942 u20 20),(R (R Z4906 u20 20) u84 84),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5741,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2671,Z7294,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4040 u76 76) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5045,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2024,Z6653,Z2024,Z2024⟩,⟨(R u57 Z2947 57),(R Z7592 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4220 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R (R Z5184 u20 20) u84 84) u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨(R Z2344 u125 125),Z6896,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,(R Z7767 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5481,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u108 Z2499 108),Z7079,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3831,Z141,Z141⟩,⟨(R Z1048 u53 53),(R Z4934 u120 120),(R Z1048 u53 53),(R Z1048 u53 53)⟩,⟨Z1919,(R Z5790 u107 107),Z1919,Z1919⟩,⟨(R u117 Z2764 117),(R Z7343 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4122 u20 20) u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5094 u20 20) u84 84),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u57 Z2086 57),(R Z6754 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),(R Z7650 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4348,Z625,Z625⟩,⟨Z1490,(R Z5232 u120 120),Z1490,Z1490⟩,⟨(R u126 Z2380 126),Z6923,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩,⟨⟨Z758,(R Z4778 u76 76),Z758,Z758⟩,⟨(R u100 Z1739 100),Z5534,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2560,Z7158,Z2560,Z2560⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3692,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z4851 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,(R Z5563 u120 120),Z1779,Z1779⟩,⟨Z2623,(R Z7205 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1093,Z5004,Z1093,Z1093⟩,⟨Z1971,(R Z5840 u120 120),Z1971,Z1971⟩,⟨(R u63 Z2830 63),Z7441,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z447,(R (R Z4158 u20 20) u84 84),Z447,Z447⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5143 u20 20) u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u108 Z2164 108),Z6823,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7722,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z663,Z4570,Z663,Z663⟩,⟨(R u96 Z1582 96),Z5293,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u63 Z2413 63),(R Z6999 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3753,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z890 u20 20) u26 26),(R Z4877 u76 76),(R (R Z890 u20 20) u26 26),(R (R Z890 u20 20) u26 26)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5723 u107 107),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2657,(R Z7255 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z308 7),(R Z3984 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1129,(R Z5024 u107 107),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6337,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2890,(R Z7525 u28 28),Z2890,Z2890⟩⟩,⟨⟨Z500,(R (R (R Z4180 u20 20) u84 84) u120 120),Z500,Z500⟩,⟨Z1379,(R (R Z5165 u20 20) u84 84),Z1379,Z1379⟩,⟨Z2310,Z6884,Z2310,Z2310⟩,⟨Z3322,(R Z7748 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z696,Z4688,Z696,Z696⟩,⟨(R u96 (R Z1653 u94 94) 96),(R Z5461 u120 120),(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2480 u44 44) u64 64),Z7051,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z958,(R (R (R Z4912 u20 20) u84 84) u107 107),Z958,Z958⟩,⟨Z1893,(R (R Z5758 u107 107) u120 120),Z1893,Z1893⟩,⟨Z2694,Z7301,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4052 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R (R Z5063 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2038,Z6723,Z2038,Z2038⟩,⟨(R u121 Z2957 121),Z7599,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z557,Z4228,Z557,Z557⟩,⟨Z1447,Z5212,Z1447,Z1447⟩,⟨Z2348,Z6901,Z2348,Z2348⟩,⟨Z3372,Z7782,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),Z5486,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2515 57),Z7101,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3593⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u20 20) u36 36),Z3840,(R (R (R Z166 u8 8) u20 20) u36 36),(R (R (R Z166 u8 8) u20 20) u36 36)⟩,⟨(R u117 Z1058 117),Z4958,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1931,(R Z5796 u107 107),Z1931,Z1931⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7356 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4132 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2097 57),Z6759,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z7667,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z631,Z4380,Z631,Z631⟩,⟨(R (R Z1498 u94 94) u125 125),Z5261,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2388 126),Z6937,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3424⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R Z4802 u76 76),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨Z1744,(R Z5539 u120 120),Z1744,Z1744⟩,⟨Z2584,Z7173,Z2584,Z2584⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3661,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z788,(R Z4815 u76 76),Z788,Z788⟩,⟨(R u100 Z1752 100),Z5545,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2596,Z7182,Z2596,Z2596⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z4964,Z1077,Z1077⟩,⟨Z1948,(R Z5805 u107 107),Z1948,Z1948⟩,⟨(R u62 Z2787 62),Z7367,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4146 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),Z6779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3059 121),(R Z7690 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z644,Z4516,Z644,Z644⟩,⟨(R (R Z1521 u26 26) u32 32),Z5270,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2396,Z6953,Z2396,Z2396⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3710,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4857 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1792 100),(R Z5574 u120 120),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2642,Z7232,Z2642,Z2642⟩⟩,⟨⟨Z288,Z3882,Z288,Z288⟩,⟨Z1108,Z5010,Z1108,Z1108⟩,⟨Z1976,Z6005,Z1976,Z1976⟩,⟨(R u63 Z2842 63),(R Z7452 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4163 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1363 u28 28),(R (R Z5150 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2187 u122 122),(R Z6843 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u63 Z3231 63),(R Z7735 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z675,(R (R Z4611 u107 107) u120 120),Z675,Z675⟩,⟨(R Z1605 u127 127),(R Z5304 u120 120),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2449 u107 107),Z7016,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3760,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z910 90),(R (R Z4886 u76 76) u120 120),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u100 Z1857 100),Z5730,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2662,Z7267,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z318 71),(R Z4011 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R Z5033 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z6521,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2904 u64 64),Z7572,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z518,Z4195,Z518,Z518⟩,⟨Z1387,(R (R Z5172 u20 20) u84 84),Z1387,Z1387⟩,⟨(R Z2320 u61 61),Z6889,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3333,(R Z7754 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z704 u94 94),(R Z4734 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1659,Z5468,Z1659,Z1659⟩,⟨(R u108 Z2487 108),Z7070,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3531⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4919 u20 20) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1900 117),Z5766,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2746 117),Z7320,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4092,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R Z5068 u20 20) u84 84),Z1182,Z1182⟩,⟨(R u100 Z2057 100),Z6742,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7620,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z605,Z4248,Z605,Z605⟩,⟨(R Z1469 u61 61),(R Z5219 u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 Z2360 62),Z6914,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3380,Z7822,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z5494,Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R Z7131 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3671,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z800 96),(R Z4819 u76 76),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1756,(R Z5551 u107 107),Z1756,Z1756⟩,⟨(R Z2608 u122 122),Z7191,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3864,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4971,Z1082,Z1082⟩,⟨Z1959,Z5818,Z1959,Z1959⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7387,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4150 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u90 Z1317 90),(R (R (R Z5112 u20 20) u84 84) u120 120),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2136,Z6787,Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7695 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z650,(R Z4543 u120 120),Z650,Z650⟩,⟨(R u63 Z1566 63),(R Z5278 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2404 63),Z6976,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z859,(R (R Z4868 u76 76) u107 107),Z859,Z859⟩,⟨(R u100 Z1845 100),Z5710,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2647,Z7243,Z2647,Z2647⟩⟩,⟨⟨Z292,(R (R Z3903 u20 20) u84 84),Z292,Z292⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨(R u7 Z1986 7),Z6145,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u117 Z2864 117),Z7478,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z484,(R (R Z4168 u20 20) u84 84),Z484,Z484⟩,⟨Z1369,(R (R Z5155 u20 20) u84 84),Z1369,Z1369⟩,⟨(R Z2214 u44 44),Z6850,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3302 126),(R Z7740 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z679,(R Z4640 u120 120),Z679,Z679⟩,⟨(R u96 Z1640 96),Z5424,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2453 u107 107) u127 127),Z7034,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3775,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z938 u20 20),(R (R Z4895 u76 76) u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5736,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2666,Z7281,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z322 71),(R Z4023 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5039 u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z6629,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4215,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,(R (R Z5178 u20 20) u84 84),Z1391,Z1391⟩,⟨Z2334,Z6893,Z2334,Z2334⟩,⟨Z3341,(R Z7761 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z713 7),(R Z4744 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1680,(R Z5476 u107 107),Z1680,Z1680⟩,⟨(R u108 Z2493 108),Z7074,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3828,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1044,(R Z4928 u107 107),Z1044,Z1044⟩,⟨(R u117 Z1909 117),(R Z5776 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2757 117),(R Z7333 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4112 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R Z5091 u20 20) u84 84),(R (R (R Z1207 u8 8) u20 20) u32 32),(R (R (R Z1207 u8 8) u20 20) u32 32)⟩,⟨(R u100 Z2074 100),Z6749,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7637,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z620,(R Z4336 u107 107),Z620,Z620⟩,⟨Z1484,Z5227,Z1484,Z1484⟩,⟨(R u62 Z2367 62),Z6920,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3386,Z7831,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4775 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u36 36),(R Z5506 u120 120),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2548 121),Z7139,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3689,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4824 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5557 u107 107),Z1765,Z1765⟩,⟨Z2613,Z7197,Z2613,Z2613⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1088,Z4977,Z1088,Z1088⟩,⟨Z1966,(R Z5825 u120 120),Z1966,Z1966⟩,⟨(R u126 Z2816 126),Z7428,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R (R (R Z4155 u20 20) u84 84) u107 107),Z436,Z436⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5140 u20 20) u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2160 u44 44),Z6800,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3191 62),Z7712,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z654,Z4560,Z654,Z654⟩,⟨(R Z1574 u32 32),Z5285,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u63 Z2409 63),(R Z6995 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3452⟩⟩,⟨⟨⟨Z35,Z3735,Z35,Z35⟩,⟨(R (R Z885 u20 20) u26 26),(R (R (R Z4873 u76 76) u107 107) u120 120),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5715,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2652,(R Z7251 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z296,(R (R (R Z3978 u20 20) u76 76) u84 84),Z296,Z296⟩,⟨(R Z1126 u94 94),(R Z5021 u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1993 7),Z6273,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2884,Z7513,Z2884,Z2884⟩⟩,⟨⟨Z493,(R (R (R Z4177 u20 20) u84 84) u120 120),Z493,Z493⟩,⟨Z1375,(R (R (R Z5160 u20 20) u84 84) u107 107),Z1375,Z1375⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z6869,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3318,(R Z7745 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z689,(R Z4663 u120 120),Z689,Z689⟩,⟨(R u96 Z1650 96),Z5457,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R (R Z2475 u44 44) u64 64),Z7047,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3784,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,(R (R Z4907 u20 20) u84 84),Z943,Z943⟩,⟨(R u100 Z1867 100),(R Z5744 u120 120),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2677,Z7295,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4049 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),(R (R Z5058 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2030,Z6661,Z2030,Z2030⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7594 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z547,Z4223,Z547,Z547⟩,⟨(R u90 Z1424 90),(R (R Z5185 u20 20) u84 84),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2345 u125 125),Z6898,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,(R Z7768 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5482,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2504,Z7080,Z2504,Z2504⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u20 20),Z3833,(R (R Z162 u8 8) u20 20),(R (R Z162 u8 8) u20 20)⟩,⟨(R Z1049 u53 53),Z4935,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1924,(R Z5791 u107 107),Z1924,Z1924⟩,⟨(R (R u117 Z2766 117) u125 125),Z7347,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4124 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,(R (R Z5095 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u57 Z2089 57),Z6756,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7651 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z626,Z4350,Z626,Z626⟩,⟨(R (R Z1495 u94 94) u125 125),Z5233,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u126 Z2382 126),Z6926,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩,⟨⟨Z762,(R Z4779 u76 76),Z762,Z762⟩,⟨(R u100 Z1740 100),Z5535,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,Z7160,Z2576,Z2576⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3694,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z4852 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1787 u36 36),Z5566,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2632,Z7209,Z2632,Z2632⟩⟩,⟨⟨(R Z271 u8 8),Z3878,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1101,Z5005,Z1101,Z1101⟩,⟨Z1972,Z5841,Z1972,Z1972⟩,⟨Z2831,(R Z7446 u28 28),Z2831,Z2831⟩⟩,⟨⟨Z453,(R (R Z4159 u20 20) u84 84),Z453,Z453⟩,⟨Z1341,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1341,Z1341⟩,⟨(R u108 Z2166 108),Z6833,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3201 126),Z7724,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z665,(R Z4579 u120 120),Z665,Z665⟩,⟨(R u96 Z1584 96),(R Z5295 u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u63 Z2415 63),(R Z7000 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z895 90),(R Z4878 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u108 (R u100 Z1853 100) 108),Z5725,(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2658,(R Z7256 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R Z3991 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1132 7),(R Z5027 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1998,Z6377,Z1998,Z1998⟩,⟨Z2894,(R Z7529 u28 28),Z2894,Z2894⟩⟩,⟨⟨Z503,(R (R Z4181 u20 20) u84 84),Z503,Z503⟩,⟨Z1381,(R (R Z5166 u20 20) u84 84),Z1381,Z1381⟩,⟨Z2313,Z6885,Z2313,Z2313⟩,⟨Z3323,(R Z7749 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z699 u94 94),(R Z4700 u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u96 (R Z1654 u94 94) 96),Z5462,(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u108 Z2481 108),Z7055,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z961,(R (R Z4913 u20 20) u84 84),Z961,Z961⟩,⟨(R Z1894 u53 53),(R Z5759 u107 107),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u100 Z2695 100),Z7304,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z331 71),Z4056,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2044,Z6725,Z2044,Z2044⟩,⟨(R u121 Z2961 121),Z7606,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4231,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1450,(R Z5213 u107 107),Z1450,Z1450⟩,⟨(R u62 Z2351 62),(R Z6907 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,Z7784,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),Z5488,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),Z7112,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3595⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3841,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u117 Z1064 117),Z4959,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1937,(R Z5797 u107 107),Z1937,Z1937⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7357 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4134 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5100 u20 20) u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u57 Z2099 57),Z6761,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z7673,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z632,Z4393,Z632,Z632⟩,⟨(R Z1499 u125 125),Z5262,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2390 126),Z6940,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3425⟩,⟨⟨(R Z780 u8 8),(R Z4805 u76 76),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨Z1746,Z5540,Z1746,Z1746⟩,⟨Z2585,Z7175,Z2585,Z2585⟩,Z3645⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38901 ok38901)
