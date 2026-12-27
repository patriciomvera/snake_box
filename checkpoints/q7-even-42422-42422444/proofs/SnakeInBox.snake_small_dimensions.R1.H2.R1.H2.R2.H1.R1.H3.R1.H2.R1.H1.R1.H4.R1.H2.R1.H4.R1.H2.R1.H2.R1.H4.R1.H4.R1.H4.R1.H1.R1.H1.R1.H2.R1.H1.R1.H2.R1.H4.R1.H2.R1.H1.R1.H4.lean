import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s38244 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 936853188446388286) (lf 57349)) (node (lf 55528357404707) (lf 6715389547731715719196) (lf 55528357404707) (lf 55528357404707)) (node (lf 8412670172896167502018) (lf 1117019159478976570) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6376103969) (lf 7453376395475658784780) (lf 6376103969) (lf 6376103969))) (node (node (lf 79791760605864921497911300) (lf 3408249) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292645) (lf 819749693805658152) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175202411205714526218) (lf 8486466160781729382484) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16711983305) (lf 7305793440084505690132) (lf 16711983305) (lf 16711983305))) (node (node (lf 936845489248239752) (lf 136348770959400) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12349489316) (lf 7379517379178834346028) (lf 12349489316) (lf 12349489316)) (node (lf 5839167571) (lf 101164196823048) (lf 5839167571) (lf 5839167571)) (node (lf 7986798647) (lf 1071941381091754010) (lf 7986798647) (lf 7986798647))) (node (node (lf 86871888846986) (lf 105562176700480) (lf 86871888846986) (lf 86871888846986)) (node (lf 105565935550638) (lf 864791190053584950) (lf 105565935550638) (lf 105565935550638)) (node (lf 66526426882133) (lf 7010429357724455305228) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195157) (lf 7969786163542802956324) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597573) (lf 3391821) (lf 999917876880851032) (lf 1597573)) (node (lf 1368103) (lf 819740900128636956) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 8412670166292385923136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1876195) (lf 7674521155976508391444) (lf 1876195) (lf 1876195))) (node (node (lf 42334217805837) (lf 3383707) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 1026920777309929512) (lf 7449468971) (lf 7449468971)) (node (lf 100344827939109294114897932) (lf 1117019159478976602) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1957999) (lf 747680004065984534) (lf 1957999) (lf 1957999))) (node (node (lf 14161240211) (lf 864791193073483830) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957911) (lf 1116987273641410604) (lf 101717107957911) (lf 101717107957911)) (node (lf 102762974726246480931749908) (lf 7969732104954111623176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130745) (lf 891802890870751264) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572181645) (lf 1026930672914726919) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620231119024) (lf 9150503894947532996662) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8120901705) (lf 8781325796003048243212) (lf 8120901705) (lf 8120901705)) (node (lf 3440925) (lf 7969786164642314584102) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630585349) (lf 3391835) (lf 8191327254005001420868) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 7896071240443822080028) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9150503904843137646664) (lf 48933703852103) (lf 48933703852103)) (node (lf 15369789637) (lf 936830091722489876) (lf 15369789637) (lf 15369789637))) (node (node (lf 1187979) (lf 85770967138332) (lf 1187979) (lf 1187979)) (node (lf 35737416622121) (lf 1026926274868150312) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695823) (lf 5682263782215928414216) (lf 1695823) (lf 1695823)) (node (lf 1712305) (lf 8191102048734865047574) (lf 1712305) (lf 1712305))) (node (node (lf 5838921751) (lf 105562176487482) (lf 5838921751) (lf 5838921751)) (node (lf 9076653868811560468630) (lf 7822338316140471222316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1761367) (lf 891813890416492552) (lf 1761367) (lf 1761367)) (node (lf 210014640521278) (lf 104465953177632) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 6375858207) (lf 117653784674315) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 954868679756480570) (lf 15235342531) (lf 15235342531)) (node (lf 12765561280206010400794) (lf 909804095509102604) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244331) (lf 7674737338654227218470) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 9150503880653881835548) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14564270279) (lf 954875277229064268) (lf 14564270279) (lf 14564270279)) (node (lf 16040911015) (lf 7010555462912068419604) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140957193) (lf 9060171816) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 963886874261880872) (lf 1466419) (lf 1466419)) (node (lf 14966972619) (lf 6493929528659879837704) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 7305793441184017317910) (lf 1859795) (lf 1859795))) (node (node (lf 2214764553) (lf 126453166161978) (lf 2214764553) (lf 2214764553)) (node (lf 4094124061) (lf 8486529189186280128556) (lf 4094124061) (lf 4094124061)) (node (lf 135804250415303) (lf 8191246156226359771144) (lf 135804250415303) (lf 135804250415303)) (node (lf 3383707) (lf 1071964470836232224) (lf 3383707) (lf 3383707))) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 1035940071326974010) (lf 112713432342723) (lf 112713432342723)) (node (lf 121510263619740) (lf 8191120057635816423436) (lf 121510263619740) (lf 121510263619740)) (node (lf 3522871) (lf 999900284157935664) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3227975) (lf 891820490707484740) (lf 548871)) (node (lf 10773096719422698307588) (lf 7527046286976412385308) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 8412670172895966150788) (lf 900825484630753344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6241853473) (lf 8781559983183671934988) (lf 6241853473) (lf 6241853473))) (node (node (lf 109960357789828) (lf 3506553) (lf 109960357789828) (lf 109960357789828)) (node (lf 792728653582860428) (lf 918828887084204072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 927853687049044106) (lf 1117009263874228308) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040878251) (lf 8781532965983954173972) (lf 16040878251) (lf 16040878251))) (node (node (lf 3422724115) (lf 94561892663307) (lf 3422724115) (lf 3422724115)) (node (lf 12349374612) (lf 819749696221659180) (lf 12349374612) (lf 12349374612)) (node (lf 5839151171) (lf 909801896485847048) (lf 5839151171) (lf 5839151171)) (node (lf 16712130743) (lf 7010528444612839030810) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236565) (lf 1035933476472012864) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015575691422) (lf 7527172402059630149686) (lf 105015575691422) (lf 105015575691422)) (node (lf 729175) (lf 7674512144379207122956) (lf 729175) (lf 729175)) (node (lf 3277079) (lf 7305766427282834440228) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3211601) (lf 7969876249829001691198) (lf 1597575)) (node (lf 56628540153895) (lf 864776894657544220) (lf 56628540153895) (lf 56628540153895)) (node (lf 127008023060679) (lf 8412679173491640680512) (lf 127008023060679) (lf 127008023060679)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363))) (node (node (lf 95118293082253) (lf 3506559) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 109955995090984) (lf 11879702699) (lf 11879702699)) (node (lf 121509793849541) (lf 104465953628222) (lf 121509793849541) (lf 121509793849541)) (node (lf 1958119) (lf 882787994900365334) (lf 1958119) (lf 1958119))) (node (node (lf 5704491029) (lf 918834384642424839) (lf 5704491029) (lf 5704491029)) (node (lf 101717107859607) (lf 7896071249239915102252) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311307530389) (lf 7305658325498614562824) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711884985) (lf 101166210138144) (lf 16711884985) (lf 16711884985))) (node (node (lf 990878240020267148) (lf 1035937872303685643) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 136903762026697) (lf 7010456379322219577356) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195173) (lf 909828290939273254) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483200005) (lf 3539291) (lf 8191327255104513048646) (lf 2483200005)) (node (lf 26940786647049) (lf 9150449837458353291292) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8486457146985404858440) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892455) (lf 6493992585651732906004) (lf 1892455) (lf 1892455))) (node (node (lf 1695889) (lf 864776894657298443) (lf 1695889) (lf 1695889)) (node (lf 91880723694654925561987088) (lf 954873077803057192) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7449747535) (lf 828743704423596040) (lf 7449747535) (lf 7449747535)) (node (lf 958547) (lf 7969786155846221561878) (lf 958547) (lf 958547))) (node (node (lf 118209782210711) (lf 112155286781959) (lf 118209782210711) (lf 118209782210711)) (node (lf 16711688377) (lf 9150503889449974857772) (lf 16711688377) (lf 16711688377)) (node (lf 52232641470535) (lf 1071957875511640072) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105537) (lf 114361557975072) (lf 2105537) (lf 2105537))) (node (node (lf 12819095703) (lf 1117010364392734806) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 1035933474257109050) (lf 1613893) (lf 1613893)) (node (lf 6241869909) (lf 7010501415318493364236) (lf 6241869909) (lf 6241869909)) (node (lf 3457325) (lf 8191327237512327004198) (lf 3457325) (lf 3457325)))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 8486457122796149047324) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027399365) (lf 963882476483821644) (lf 14027399365) (lf 14027399365)) (node (lf 131407143526599) (lf 855785094202769428) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214731785) (lf 109960223064104) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 1117009263874179112) (lf 3959840803) (lf 3959840803)) (node (lf 16040845519) (lf 7305586267904576503816) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 7969885235038023893014) (lf 991349) (lf 991349))) (node (node (lf 1261056276323024916) (lf 900825487650652224) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 1564735) (lf 900819985864540214) (lf 1564735) (lf 1564735)) (node (lf 118211661586583) (lf 8781587002582412951560) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 972891874627551264) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1117019160754192486) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1026937269984591930) (lf 125907840311491) (lf 125907840311491)) (node (lf 778327) (lf 855785093665898508) (lf 778327) (lf 778327)) (node (lf 3506491) (lf 7674701315354766327856) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3408201) (lf 1071964475802632260) (lf 286739)) (node (lf 11611185315) (lf 8412490002516081475612) (lf 11611185315) (lf 11611185315)) (node (lf 56629748359235) (lf 7822338327135587500096) (lf 56629748359235) (lf 56629748359235)) (node (lf 1585318752055590944) (lf 8781650055176219508748) (lf 1585318752055590944) (lf 1585318752055590944))) (node (node (lf 221195) (lf 3375485) (lf 221195) (lf 221195)) (node (lf 96768634421388) (lf 1026915279751708712) (lf 96768634421388) (lf 96768634421388)) (node (lf 44535388921869) (lf 1026938369496268886) (lf 44535388921869) (lf 44535388921869)) (node (lf 15973761194) (lf 7674755343157132083220) (lf 15973761194) (lf 15973761194))) (node (node (lf 10134659219) (lf 94564040146951) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 864785690750566444) (lf 65424633159703) (lf 65424633159703)) (node (lf 14295916691) (lf 1071931485487104008) (lf 14295916691) (lf 14295916691)) (node (lf 1117028512710705334) (lf 855785094605422618) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888187405) (lf 1116998268757737483) (lf 18143888187405) (lf 18143888187405)) (node (lf 1441187619047702576) (lf 8412616117599299239990) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8120901717) (lf 5682272791614206427148) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 7674737337554715590692) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335443) (lf 3391829) (lf 7969930293024530235454) (lf 1335443)) (node (lf 88859811120682653817520134) (lf 963856087936090140) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8486430125394151096454) (lf 1035933474257322048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 7969687075554907602964) (lf 1876069) (lf 1876069))) (node (node (lf 112711552835717) (lf 105562176487435) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 125351036928040) (lf 11745452199) (lf 11745452199)) (node (lf 114912724033677) (lf 630578716770140168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911055) (lf 999881586956828694) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312389) (lf 100064618561590) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 9150449846254446313516) (lf 105015642742935) (lf 105015642742935)) (node (lf 121510599237781) (lf 6494019600652427411464) (lf 121510599237781) (lf 121510599237781)) (node (lf 892989) (lf 972868784883023904) (lf 892989) (lf 892989))) (node (node (lf 2214846487) (lf 1035940071326973963) (lf 2214846487) (lf 2214846487)) (node (lf 5570617411) (lf 9150548930943806783542) (lf 5570617411) (lf 5570617411)) (node (lf 1117012018962530504) (lf 7674539165976971395084) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3227943) (lf 1071957877524906022) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 10000343173) (lf 10000343173)) (node (lf 1333091880732491784) (lf 900805693421453340) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12101460469257547055112) (lf 9150548940839411433544) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 13208400242012121219110) (lf 7010510426915794632724) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1302663) (lf 963856091224653852) (lf 1302663) (lf 1302663)) (node (lf 11215908654132547092496) (lf 1035937872303685672) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6375989319) (lf 7453151213295266594824) (lf 6375989319) (lf 6375989319)) (node (lf 974899) (lf 936849887629803542) (lf 974899) (lf 974899))) (node (node (lf 963870386419851398) (lf 117653516009483) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 34638576050203) (lf 9150539918246993887276) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 7969849198544423469064) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 882809985133166624) (lf 3227907) (lf 3227907))) (node (node (lf 4362346525) (lf 126452897726554) (lf 4362346525) (lf 4362346525)) (node (lf 46734412161093) (lf 963880277192015930) (lf 46734412161093) (lf 46734412161093)) (node (lf 761933) (lf 7010510422517748121612) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 855785095679164458) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1237127) (lf 3342703) (lf 1237127) (lf 1237127)) (node (lf 33538393350157) (lf 8486466129995403804700) (lf 33538393350157) (lf 33538393350157)) (node (lf 13490495625) (lf 1026932871938129996) (lf 13490495625) (lf 13490495625)) (node (lf 135805726941351) (lf 972878684514615316) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436088337) (lf 117656804573224) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 1117010363385823272) (lf 1466531) (lf 1466531)) (node (lf 5436416017) (lf 8191029983444245594120) (lf 5436416017) (lf 5436416017)) (node (lf 991351) (lf 765696601867157530) (lf 991351) (lf 991351))) (node (node (lf 1269787) (lf 918839882200645643) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 100061598400566) (lf 4362592303) (lf 4362592303)) (node (lf 9076798002144061571270) (lf 5534689831825006821388) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293453) (lf 7305658340891777351716) (lf 3293453) (lf 3293453))) (node (node (lf 11476983971) (lf 864776894657396764) (lf 11476983971) (lf 11476983971)) (node (lf 112713432342661) (lf 1026938369496236090) (lf 112713432342661) (lf 112713432342661)) (node (lf 6376087631) (lf 7231979437793722482700) (lf 6376087631) (lf 6376087631)) (node (lf 3375425) (lf 7674737344151785357360) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3195211) (lf 1071965575314260038) (lf 1106053)) (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 56630687948871) (lf 8486421113790339317824) (lf 56630687948871) (lf 56630687948871)) (node (lf 6913040483) (lf 828744804740546580) (lf 6913040483) (lf 6913040483))) (node (node (lf 1269899) (lf 3473789) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 900819985864507432) (lf 4228259887) (lf 4228259887)) (node (lf 44535388872717) (lf 9150611998930776129622) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315693645) (lf 8191327227616722354196) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 963864884029112364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1744981) (lf 828752500516749320) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583256) (lf 7453340374375221149722) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663781805736230924) (lf 963880280748900424) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1441187618913386528) (lf 7896125297933001785398) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 8120901717) (lf 7010438364923710062604) (lf 8120901717) (lf 8120901717)) (node (lf 3293467) (lf 8781623046772594769956) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1089541) (lf 3359063) (lf 8781650082664010203198) (lf 1089541)) (node (lf 819750800901554310) (lf 1116978477548388380) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1646665) (lf 9150620994035402981440) (lf 1646665) (lf 1646665)) (node (lf 13134604257418382426148) (lf 855765297221861396) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 7527046280383705464964) (lf 136348502523915) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 918839882200645672) (lf 16040452263) (lf 16040452263)) (node (lf 936861435992506508) (lf 828739306377019400) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17248936145) (lf 7969732112650693017622) (lf 17248936145) (lf 17248936145))) (node (node (lf 954848892909928580) (lf 1035927978913873974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925158) (lf 900814489514475564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 990910679573217428) (lf 7674638242969750470664) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2097372) (lf 882802288551657504) (lf 2097372) (lf 2097372))) (node (node (lf 4228112411) (lf 1035944469373550603) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150611981338590085174) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 101164465258508) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424553) (lf 7969849215037097885734) (lf 3424553) (lf 3424553)))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (node (lf 10994520702000933650442) (lf 7822338307344378200092) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13490512069) (lf 8486529204579442917448) (lf 13490512069) (lf 13490512069)) (node (lf 15504007367) (lf 7969741118750436147220) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695903) (lf 1116978477548142599) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 112156226453544) (lf 12953460909) (lf 12953460909)) (node (lf 14027448519) (lf 8781316786604770230280) (lf 14027448519) (lf 14027448519)) (node (lf 13651122103079349665842) (lf 7231979443291280621590) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 5972877333) (lf 9328869434) (lf 5972877333) (lf 5972877333)) (node (lf 11584825526706189451290) (lf 9150548925446248644652) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311441748119) (lf 7969876220142187741192) (lf 119311441748119) (lf 119311441748119)) (node (lf 3350935) (lf 999903577189629984) (lf 3350935) (lf 3350935))) (node (node (lf 270353) (lf 136347495645195) (lf 270353) (lf 270353)) (node (lf 55531042021381) (lf 954875276826345530) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241755165) (lf 828755799320117260) (lf 6241755165) (lf 6241755165)) (node (lf 3359031) (lf 855785096081817648) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4899020805) (lf 3424627) (lf 4899020805) (lf 4899020805)) (node (lf 90673421238059478307651620) (lf 1116978477548650524) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564270217) (lf 9150611993433217990732) (lf 14564270217) (lf 14564270217)) (node (lf 1892553) (lf 7453340371076686266388) (lf 1892553) (lf 1892553))) (node (node (lf 14026940557) (lf 125353386082344) (lf 14026940557) (lf 14026940557)) (node (lf 12416606373) (lf 1117018059967332392) (lf 12416606373) (lf 12416606373)) (node (lf 14027432081) (lf 738665108095631368) (lf 14027432081) (lf 14027432081)) (node (lf 974951) (lf 891797393312579610) (lf 974951) (lf 974951))) (node (node (lf 85231410240267290920763402) (lf 954868679756480523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4228309039) (lf 7379562420672666271798) (lf 4228309039) (lf 4228309039)) (node (lf 9076798002144061472918) (lf 6124985642184786214924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244303) (lf 7969759141945038684196) (lf 3244303) (lf 3244303))) (node (node (lf 15235113123) (lf 85767947091996) (lf 15235113123) (lf 15235113123)) (node (lf 125908377247941) (lf 126450683035706) (lf 125908377247941) (lf 125908377247941)) (node (lf 14967029918) (lf 7969849200743446724620) (lf 14967029918) (lf 14967029918)) (node (lf 3522881) (lf 8191327243009885143088) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90117) (lf 3342661) (lf 972881985465417790) (lf 90117)) (node (lf 55528357437477) (lf 774704901707366428) (lf 55528357437477) (lf 55528357437477)) (node (lf 7822338331541218279556) (lf 7527172407557188288576) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6376071249) (lf 7969885229540465754124) (lf 6376071249) (lf 6376071249))) (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 94561892663336) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175256455500754599946) (lf 9150548947436481200212) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2040009) (lf 7453367392674450538516) (lf 2040009) (lf 2040009))) (node (node (lf 1204243) (lf 819749693805658119) (lf 1204243) (lf 1204243)) (node (lf 12349489300) (lf 7527091331768779194412) (lf 12349489300) (lf 12349489300)) (node (lf 6107603027) (lf 855758700152094728) (lf 6107603027) (lf 6107603027)) (node (lf 7986667575) (lf 828752501724708890) (lf 7986667575) (lf 7986667575))) (node (node (lf 85772310036618) (lf 105559156588555) (lf 85772310036618) (lf 85772310036618)) (node (lf 105565935550622) (lf 8412580088802280210486) (lf 105565935550622) (lf 105565935550622)) (node (lf 5973401685) (lf 7231790286609372577804) (lf 5973401685) (lf 5973401685)) (node (lf 3277077) (lf 855785095276511268) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1138823) (lf 3457357) (lf 1071975470918910040) (lf 1138823)) (node (lf 30239321546787) (lf 8412535038512355262492) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821735768159698950) (lf 8486457142587358347328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369789635) (lf 7969669061156398088212) (lf 15369789635) (lf 15369789635))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 1035927976698888232) (lf 4228243495) (lf 4228243495)) (node (lf 114912724082885) (lf 9150621013826612281444) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449927759) (lf 792716001010778134) (lf 7449927759) (lf 7449927759))) (node (node (lf 7748434236364146507923) (lf 864791188308672523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091751) (lf 7379562415175108132908) (lf 105015777091751) (lf 105015777091751)) (node (lf 102762974726248130400518164) (lf 828753600028393480) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 17249018073) (lf 936838887815544864) (lf 17249018073) (lf 17249018073))) (node (node (lf 86321998758028) (lf 1026930675263766600) (lf 86321998758028) (lf 86321998758028)) (node (lf 140750441922744) (lf 954863182601158710) (lf 140750441922744) (lf 140750441922744)) (node (lf 119311441764553) (lf 693631310576697356) (lf 119311441764553) (lf 119311441764553)) (node (lf 3490077) (lf 855785095410728998) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3440987) (lf 8781623064364780814404) (lf 1409392645)) (node (lf 26940786663461) (lf 864776896402423836) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 7896161336625625464904) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789605) (lf 972858889278324756) (lf 15369789605) (lf 15369789605))) (node (node (lf 1187975) (lf 85765799510027) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1035933474257109032) (lf 35737416605737) (lf 35737416605737)) (node (lf 5436465227) (lf 666607513789169672) (lf 5436465227) (lf 5436465227)) (node (lf 17248690353) (lf 6494019608349008805910) (lf 17248690353) (lf 17248690353))) (node (node (lf 84023517546408279781031942) (lf 105557411708939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 7896125292435443646508) (lf 12953526455) (lf 12953526455)) (node (lf 52232775721031) (lf 936849886690279432) (lf 52232775721031) (lf 52232775721031)) (node (lf 210014103650366) (lf 107764488110112) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10671579287) (lf 1035945571099918422) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 963875879145439290) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 936825693675978764) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309867) (lf 7969885243834116915238) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 7896161312436369653788) (lf 1417261) (lf 1417261)) (node (lf 119310502125705) (lf 8412670172889455689804) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781959) (lf 7305703368091958116372) (lf 16577781959) (lf 16577781959))) (node (node (lf 2214731789) (lf 3892641803) (lf 2214731789) (lf 2214731789)) (node (lf 3959873587) (lf 116554273030184) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 828744803935240200) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7674728322658879438870) (lf 1859763) (lf 1859763))) (node (node (lf 5972959253) (lf 136347495383047) (lf 5972959253) (lf 5972959253)) (node (lf 4362575917) (lf 9150611975841031946284) (lf 4362575917) (lf 4362575917)) (node (lf 119311441649815) (lf 7969903241739952013320) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178761) (lf 936857579513495584) (lf 3178761) (lf 3178761))) (node (node (lf 6644080675) (lf 1117018061242564708) (lf 6644080675) (lf 6644080675)) (node (lf 117111478853827) (lf 1117004865827602490) (lf 117111478853827) (lf 117111478853827)) (node (lf 1826911) (lf 8781415867995595816972) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 1071957878195994672) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3260743) (lf 909834889216999492) (lf 155659)) (node (lf 88255274378863047984037892) (lf 7822194192156302082076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167501956) (lf 8412616123096857378880) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 5973352481) (lf 7969930265536739541004) (lf 5973352481) (lf 5973352481))) (node (node (lf 109960827576454) (lf 3539321) (lf 109960827576454) (lf 109960827576454)) (node (lf 96768634470564) (lf 954857684640038952) (lf 96768634470564) (lf 96768634470564)) (node (lf 1679437) (lf 8486529211176512684116) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 7674737328758622568468) (lf 16040681643) (lf 16040681643))) (node (node (lf 1812127763) (lf 864785690750451723) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 8412535047308448284716) (lf 1499191) (lf 1499191)) (node (lf 5839151123) (lf 936823494652723208) (lf 5839151123) (lf 5839151123)) (node (lf 16577781975) (lf 7674611231267590848538) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 7822320307239519846454) (lf 1581121) (lf 1581121)) (node (lf 5973401673) (lf 7969660049559096819724) (lf 5973401673) (lf 5973401673)) (node (lf 3326231) (lf 7674701308757696561188) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204363) (lf 3244369) (lf 7674737351848366751806) (lf 1204363)) (node (lf 56628540137507) (lf 900805692213379100) (lf 56628540137507) (lf 56628540137507)) (node (lf 127008023044291) (lf 8486466149786613104704) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504007331) (lf 7231817312605183361044) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3539327) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702695) (lf 112155286781992) (lf 11879702695) (lf 11879702695)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958095) (lf 891795194289324054) (lf 1958095) (lf 1958095))) (node (node (lf 10182981046450943836164) (lf 918834384642424843) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 864785692495446060) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785941) (lf 7674593206973476683784) (lf 121510330785941) (lf 121510330785941)) (node (lf 1153058410315055288) (lf 882796790993436704) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 120956816359564) (lf 1117002667811340360) (lf 120956816359564) (lf 120956816359564)) (node (lf 4765294659) (lf 963870381855916086) (lf 4765294659) (lf 4765294659)) (node (lf 1117012018962530504) (lf 7231817308207136849932) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260709) (lf 936849888703545382) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 8781623065464292442182) (lf 4630683653)) (node (lf 1333091880732508196) (lf 7527172387765978988572) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 48933166948361) (lf 9150539933640156676168) (lf 48933166948361) (lf 48933166948361)) (node (lf 56631493189671) (lf 7010501419716539875348) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1302667) (lf 864776899690758172) (lf 1302667) (lf 1302667)) (node (lf 11215841098488869093392) (lf 963880277192015912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5302214727) (lf 7010429355525432049672) (lf 5302214727) (lf 5302214727)) (node (lf 958515) (lf 855785094336987158) (lf 958515) (lf 958515))) (node (node (lf 819742003734659206) (lf 116557292929082) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 954857685043019820) (lf 136352328261814) (lf 136352328261814)) (node (lf 65427317907527) (lf 7231979435594699227144) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 118759604551712) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1117010363385823243) (lf 14966579351) (lf 14966579351)) (node (lf 55530236715075) (lf 1116998268757737530) (lf 55530236715075) (lf 55530236715075)) (node (lf 6241869901) (lf 7969732107153134878732) (lf 6241869901) (lf 6241869901)) (node (lf 3522861) (lf 828759099868315690) (lf 3522861) (lf 3522861)))) (node (node (node (lf 319495) (lf 3342701) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150539909450900865052) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 8412679180088710447180) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526567) (lf 882806691967041556) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 109955994943499) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 117653784674344) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 7453160220494521352200) (lf 1712209) (lf 1712209)) (node (lf 958565) (lf 8191246163922941165590) (lf 958565) (lf 958565))) (node (node (lf 1261056275651919880) (lf 900825487919087680) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356244535) (lf 918834384642457654) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976533143) (lf 8191327221019652587528) (lf 122609976533143) (lf 122609976533143)) (node (lf 3195149) (lf 999917870841004064) (lf 3195149) (lf 3195149))) (node (node (lf 11476967587) (lf 774704900767809564) (lf 11476967587) (lf 11476967587)) (node (lf 125908377182403) (lf 1035944469373550650) (lf 125908377182403) (lf 125908377182403)) (node (lf 778319) (lf 882806691430170636) (lf 778319) (lf 778319)) (node (lf 3522875) (lf 7969849220534656024624) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3424585) (lf 936857586492899398) (lf 548883)) (node (lf 125905692565667) (lf 8486276978811053899804) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630151028807) (lf 7896125303430559924288) (lf 56630151028807) (lf 56630151028807)) (node (lf 1585318751787155488) (lf 675621310113693716) (lf 1585318751787155488) (lf 1585318751787155488))) (node (node (lf 352267) (lf 3391869) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 59928551710789) (lf 1035945568885227606) (lf 59928551710789) (lf 59928551710789)) (node (lf 15973564586) (lf 7969903248337021779988) (lf 15973564586) (lf 15973564586))) (node (node (lf 10403094675) (lf 1026915282369413164) (lf 10403094675) (lf 10403094675)) (node (lf 11437260579116744491030) (lf 900814488306401324) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14430134467) (lf 6125057697579801018376) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 909828290133966874) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736280084) (lf 1116998270033264704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1441187619047702560) (lf 8486403093894271664182) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 729173) (lf 6051207673089068548108) (lf 729173) (lf 729173)) (node (lf 3162395) (lf 7969885242734605287460) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597587) (lf 3424597) (lf 8191291221909447508030) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 85767947239452) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8486466154191170060422) (lf 1116998268757950528) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 59930162520133) (lf 747678904554356756) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 112711552966797) (lf 116557292929035) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 126450682773544) (lf 12819226795) (lf 12819226795)) (node (lf 121510062301325) (lf 6051162634893771505672) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105583) (lf 6272631657866327261206) (lf 2105583) (lf 2105583))) (node (node (lf 117108525670533) (lf 100061598367755) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802505322663) (lf 7527172396562072010796) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311307415701) (lf 7969759126551875895304) (lf 119311307415701) (lf 119311307415701)) (node (lf 761917) (lf 999890383049900064) (lf 761917) (lf 761917))) (node (node (lf 4228128799) (lf 963886877550231636) (lf 4228128799) (lf 4228128799)) (node (lf 6644359235) (lf 1026920777310224438) (lf 6644359235) (lf 6644359235)) (node (lf 136354006221000) (lf 7969687071156861091852) (lf 136354006221000) (lf 136354006221000)) (node (lf 3260711) (lf 7231979452087373643814) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 8412616103305648078876) (lf 1400875) (lf 1400875)) (node (lf 12101460473106039078920) (lf 1026930672914874440) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13208400238163494748198) (lf 7231871355800711905300) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1433735) (lf 85767946993675) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1117002666804314152) (lf 11879702701) (lf 11879702701)) (node (lf 7449731143) (lf 7674512142180183867400) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 972878684648833046) (lf 811091) (lf 811091))) (node (node (lf 7896026205551422750854) (lf 6040272903) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11584834534455804051498) (lf 963864884297777196) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 103367511432038939215052822) (lf 8191210127429340741640) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3252619) (lf 909831583300042784) (lf 3252619) (lf 3252619))) (node (node (lf 270365) (lf 126450683035659) (lf 270365) (lf 270365)) (node (lf 55530505183301) (lf 109957203165242) (lf 55530505183301) (lf 55530505183301)) (node (lf 761885) (lf 7453232280287582666764) (lf 761885) (lf 761885)) (node (lf 3260721) (lf 999900283755282474) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1368199) (lf 3482023) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 9150548916650155622428) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564335817) (lf 1035940071327088716) (lf 14564335817) (lf 14564335817)) (node (lf 9076870067985174806694) (lf 999900282278887444) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5436219409) (lf 9060433960) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 125351037190184) (lf 1466515) (lf 1466515)) (node (lf 12396576851988690042896) (lf 693629111553441800) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147495) (lf 101165404782618) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738724379) (lf 918839886428602432) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362592287) (lf 1026920777309962294) (lf 4362592287) (lf 4362592287)) (node (lf 8191327264458147414166) (lf 5682263784414951669772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326221) (lf 7969741127546529169444) (lf 3326221) (lf 3326221))) (node (node (lf 12013854883) (lf 900805692213231644) (lf 12013854883) (lf 12013854883)) (node (lf 125908377215173) (lf 1035945568885194810) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376087583) (lf 7305766414088694906892) (lf 6376087583) (lf 6376087583)) (node (lf 3408193) (lf 7969885249331675054128) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3244363) (lf 936859785516154954) (lf 1138821)) (node (lf 125905692565637) (lf 7379517370382741323804) (lf 125905692565637) (lf 125905692565637)) (node (lf 98530627489893313900199942) (lf 9150503900445091135552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778806339) (lf 7010438369321756573716) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 3506557) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 918834384642424872) (lf 7449485359) (lf 7449485359)) (node (lf 100344827939109294114947140) (lf 9150621006130030886998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 693636808134836246) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013723795) (lf 100059450884103) (lf 12013723795) (lf 12013723795)) (node (lf 11437512784544503480342) (lf 94564040261676) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 46734814781461) (lf 7010501413119470108680) (lf 46734814781461) (lf 46734814781461)) (node (lf 206716307144792) (lf 747687700647411744) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 86322065875085) (lf 109960223211592) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691389105) (lf 918834385582129206) (lf 106115691389105) (lf 106115691389105)) (node (lf 8120901705) (lf 7453160222693544607756) (lf 8120901705) (lf 8120901705)) (node (lf 3326235) (lf 828755801064947750) (lf 3326235) (lf 3326235)))) (node (node (node (lf 872488965) (lf 3424599) (lf 7674737355146901635140) (lf 872488965)) (node (lf 1035923583015338118) (lf 7379562406379015110684) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 7822338331533634011208) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604253569890156580) (lf 882786895388737556) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046286980775231620) (lf 85770966990876) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 954868679756480552) (lf 16040583343) (lf 16040583343)) (node (lf 990906280989769868) (lf 7969624018563054534664) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17248936113) (lf 828753600967917590) (lf 17248936113) (lf 17248936113))) (node (node (lf 1237015) (lf 1035927976698888203) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8412616112101741101100) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 972894631594852500) (lf 7969786148149640167432) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 7449862207) (lf 891809487940616224) (lf 7449862207) (lf 7449862207))) (node (node (lf 6375596059) (lf 1117009264881107028) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 9150620988537844842550) (lf 15235326147) (lf 15235326147)) (node (lf 12765570287955625001034) (lf 855760899175350284) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3457321) (lf 8191210143922015158310) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (node (lf 11745468587) (lf 918820091930968092) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 9150611991234194735176) (lf 119311039013063) (lf 119311039013063)) (node (lf 15504007335) (lf 8781397857995132813332) (lf 15504007335) (lf 15504007335))) (node (node (lf 1695919) (lf 1116978477548142603) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 1026932871938015272) (lf 11879686289) (lf 11879686289)) (node (lf 14966989007) (lf 675614713043927048) (lf 14966989007) (lf 14966989007)) (node (lf 2023651) (lf 7305766419586253045782) (lf 2023651) (lf 2023651))) (node (node (lf 2214780937) (lf 125353386082362) (lf 2214780937) (lf 2214780937)) (node (lf 11584834533905444192282) (lf 1026915279752085548) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610110881991) (lf 8191237149027105013768) (lf 122610110881991) (lf 122610110881991)) (node (lf 3449251) (lf 891820483057057824) (lf 3449251) (lf 3449251))) (node (node (lf 532513) (lf 136348770959450) (lf 532513) (lf 532513)) (node (lf 97926090784102505085681668) (lf 963882476215304250) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832804045) (lf 7010528436916257636364) (lf 14832804045) (lf 14832804045)) (node (lf 3408183) (lf 882806693846089776) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2751602697) (lf 3506547) (lf 2751602697) (lf 2751602697)) (node (lf 90673421238059478307651596) (lf 8486529180390187106332) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7969930299079227113608) (lf 9150621000632472748108) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16711999689) (lf 7674701299961603538964) (lf 16711999689) (lf 16711999689))) (node (node (lf 11879456905) (lf 126452897726504) (lf 11879456905) (lf 11879456905)) (node (lf 12416606357) (lf 1117019159478976552) (lf 12416606357) (lf 12416606357)) (node (lf 14027399313) (lf 747672307484590088) (lf 14027399313) (lf 14027399313)) (node (lf 974935) (lf 936833390257373210) (lf 974935) (lf 974935))) (node (node (lf 85232590831888008332066826) (lf 963875882433953856) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 7527136373262611120182) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076798001593970114710) (lf 6272559594774731063308) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687))) (node (node (lf 8338730055520019054755) (lf 1026906483658653724) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 136347495645242) (lf 117111747289221) (lf 117111747289221)) (node (lf 14966964382) (lf 8191210129628363997196) (lf 14966964382) (lf 14966964382)) (node (lf 3547567) (lf 8781623053369664536624) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 999903583229689918) (lf 286725)) (node (lf 55528088969221) (lf 7084324429206577840156) (lf 55528088969221) (lf 55528088969221)) (node (lf 8412634141899923931268) (lf 7822320312737077985344) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6376071201) (lf 8191246158425383026700) (lf 6376071201) (lf 6376071201))) (node (node (lf 900799099506311300) (lf 3449251) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 864785690750451752) (lf 95119232770189) (lf 95119232770189)) (node (lf 13893214411) (lf 1026937269984641108) (lf 13893214411) (lf 13893214411)) (node (lf 136354878750920) (lf 7674728321559367811092) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1543675923) (lf 819749693805658123) (lf 1543675923) (lf 1543675923)) (node (lf 101167016476820) (lf 7822239236948668891180) (lf 101167016476820) (lf 101167016476820)) (node (lf 5704933395) (lf 882780298318970888) (lf 5704933395) (lf 5704933395)) (node (lf 16712130791) (lf 828753601236353050) (lf 16712130791) (lf 16712130791))) (node (node (lf 86871821664394) (lf 105562445135936) (lf 86871821664394) (lf 86871821664394)) (node (lf 105565935485086) (lf 8486367065097252634678) (lf 105565935485086) (lf 105565935485086)) (node (lf 5973401673) (lf 7305577262904345001996) (lf 5973401673) (lf 5973401673)) (node (lf 3162391) (lf 936849888569327652) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3490125) (lf 7305793463174249873470) (lf 1204359)) (node (lf 56627600613411) (lf 8486322014807327686684) (lf 56627600613411) (lf 56627600613411)) (node (lf 118210990497987) (lf 9150539929242110165056) (lf 118210990497987) (lf 118210990497987)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1116992771199516712) (lf 7449468967) (lf 7449468967)) (node (lf 121510062301387) (lf 936823497136144392) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927727) (lf 101165136347158) (lf 7449927727) (lf 7449927727))) (node (node (lf 1220629) (lf 900819990092513334) (lf 1220629) (lf 1220629)) (node (lf 105015777091735) (lf 7527136367765052981292) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510599237843) (lf 7010510420318724866056) (lf 121510599237843) (lf 121510599237843)) (node (lf 17249018041) (lf 972867685371379744) (lf 17249018041) (lf 17249018041))) (node (node (lf 120956816408724) (lf 1026930672914726923) (lf 120956816408724) (lf 120956816408724)) (node (lf 140750441922736) (lf 8412670160794827784246) (lf 140750441922736) (lf 140750441922736)) (node (lf 136903762043093) (lf 6272586616372495335436) (lf 136903762043093) (lf 136903762043093)) (node (lf 3522845) (lf 882806693175001126) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3473755) (lf 7969930297422576746566) (lf 2483134469)) (node (lf 22542605918217) (lf 8412580074508629049372) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166964745) (lf 954873078205808712) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369543845) (lf 999880487445200916) (lf 15369543845) (lf 15369543845))) (node (node (lf 1302673) (lf 85771235573788) (lf 1302673) (lf 1302673)) (node (lf 35737416605713) (lf 1116998268757737512) (lf 35737416605713) (lf 35737416605713)) (node (lf 5436465223) (lf 6124985639985762959368) (lf 5436465223) (lf 5436465223)) (node (lf 140753461969072) (lf 7010528442413815775254) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 118208171532435) (lf 109960223064122) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622839) (lf 918828888023990316) (lf 16711622839) (lf 16711622839)) (node (lf 52232775720983) (lf 972878683709308936) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105593) (lf 108863999754272) (lf 2105593) (lf 2105593))) (node (node (lf 12819095707) (lf 1035945568885194763) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 105559156588602) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 972854491231813644) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 7969903258232626429990) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3424615) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 954848888949997596) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512009) (lf 8486457149184428113996) (lf 13490512009) (lf 13490512009)) (node (lf 16577781927) (lf 7674638249566820237332) (lf 16577781927) (lf 16577781927))) (node (node (lf 3288473613) (lf 105562176487464) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 1026937269984591912) (lf 3691405347) (lf 3691405347)) (node (lf 14966972615) (lf 7010438362724686807048) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7969876227838769135638) (lf 1728691) (lf 1728691))) (node (node (lf 5972860937) (lf 136348502523962) (lf 5972860937) (lf 5972860937)) (node (lf 4362575901) (lf 9150620983040286703660) (lf 4362575901) (lf 4362575901)) (node (lf 135804250415255) (lf 7969930263337716285448) (lf 135804250415255) (lf 135804250415255)) (node (lf 3211529) (lf 972886377069330464) (lf 3211529) (lf 3211529))) (node (node (lf 2886000675) (lf 1117019160485757030) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 963886874261880890) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376087639) (lf 7010555458514021908492) (lf 6376087639) (lf 6376087639)) (node (lf 3391803) (lf 7231979457584931782704) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 286731) (lf 3293511) (lf 936856486981271620) (lf 286731)) (node (lf 10773348921001831055364) (lf 7895981168451274506268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1630279) (lf 8486403099391829803072) (lf 1630279) (lf 1630279)) (node (lf 1585318752055656528) (lf 8191327223218675843084) (lf 1585318752055656528) (lf 1585318752055656528))) (node (node (lf 1138699) (lf 3187075) (lf 1138699) (lf 1138699)) (node (lf 96768634470540) (lf 963864884028997672) (lf 96768634470540) (lf 96768634470540)) (node (lf 44535388921925) (lf 9150611997831264501844) (lf 44535388921925) (lf 44535388921925)) (node (lf 15235375275) (lf 7969885233938512265236) (lf 15235375275) (lf 15235375275))) (node (node (lf 5570224147) (lf 900814492534374444) (lf 5570224147) (lf 5570224147)) (node (lf 30239992635415) (lf 8486322023603420708908) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430150867) (lf 972852292208558088) (lf 14430150867) (lf 14430150867)) (node (lf 16577781943) (lf 8191120065332397817882) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129505521691) (lf 1035933476740448320) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356260897) (lf 7896107283534492270646) (lf 35738356260897) (lf 35738356260897)) (node (lf 8120901719) (lf 8191020978444014092300) (lf 8120901719) (lf 8120901719)) (node (lf 3424537) (lf 7969849213937586257956) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1335435) (lf 3342673) (lf 7969885257028256448574) (lf 1335435)) (node (lf 88858040197222780681601030) (lf 918820090991296540) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 127008023109831) (lf 9150548936441364922432) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859779) (lf 7305604288900155785236) (lf 1859779) (lf 1859779))) (node (node (lf 95118293049477) (lf 9060024331) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 116553870164008) (lf 12819243183) (lf 12819243183)) (node (lf 121509793849485) (lf 5534653800828964536328) (lf 121509793849485) (lf 121509793849485)) (node (lf 1958063) (lf 936831191234117654) (lf 1958063) (lf 1958063))) (node (node (lf 10537312403) (lf 954863185621057590) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 8412580083304722071596) (lf 135802102669463) (lf 135802102669463)) (node (lf 117112149942421) (lf 7969741112153366380552) (lf 117112149942421) (lf 117112149942421)) (node (lf 958573) (lf 891803990382395424) (lf 958573) (lf 958573))) (node (node (lf 1302559) (lf 1117002668079775816) (lf 1302559) (lf 1302559)) (node (lf 5033730115) (lf 8412679167994082541622) (lf 5033730115) (lf 5033730115)) (node (lf 119311374647496) (lf 7305604284502109274124) (lf 119311374647496) (lf 119311374647496)) (node (lf 3162407) (lf 972878685722574886) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630814725) (lf 3375457) (lf 8191327257303536304202) (lf 4630814725)) (node (lf 1333088032240467976) (lf 7822320292945868685340) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 48933703852041) (lf 963880277460566088) (lf 48933703852041) (lf 48933703852041)) (node (lf 61029808136231) (lf 7674584206371291693076) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1433739) (lf 900805696441352220) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681342992) (lf 109957203165224) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989323) (lf 7231790284410349322248) (lf 6375989323) (lf 6375989323)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947))) (node (node (lf 963857191810515078) (lf 116553870163979) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 34638710399003) (lf 8412670155297269645356) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 122058139484192) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 125351037190155) (lf 14966841503) (lf 14966841503)) (node (lf 55530505150531) (lf 918844280247222330) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241869853) (lf 6272640659568023879692) (lf 6241869853) (lf 6241869853)) (node (lf 3178801) (lf 7010555475006696325162) (lf 3178801) (lf 3178801)))) (node (node (node (lf 581639) (lf 3285391) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 963856088204754972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270277) (lf 8486466156383682871372) (lf 14564270277) (lf 14564270277)) (node (lf 127008828350631) (lf 891813891221798932) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 112159246352424) (lf 5435957257) (lf 5435957257)) (node (lf 11289668611578869858322) (lf 1026938369496236072) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5436465225) (lf 7674521149379438624776) (lf 5436465225) (lf 5436465225)) (node (lf 958549) (lf 7969930271034297679894) (lf 958549) (lf 958549))) (node (node (lf 1261056276323024904) (lf 918839882200645639) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 4362592315) (lf 954863182198292534) (lf 4362592315) (lf 4362592315)) (node (lf 135804653068439) (lf 8781623031379431981064) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244301) (lf 1071975465952673824) (lf 3244301) (lf 3244301))) (node (node (lf 12013838499) (lf 819740897712603164) (lf 12013838499) (lf 12013838499)) (node (lf 117111747322053) (lf 1117009263874179130) (lf 117111747322053) (lf 117111747322053)) (node (lf 778271) (lf 891813890684928012) (lf 778271) (lf 778271)) (node (lf 3309887) (lf 7305793455477668479024) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 548899) (lf 3457353) (lf 972886383511928902) (lf 548899)) (node (lf 15369281699) (lf 9150359765465805717532) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 918839883140268096) (lf 56630687899719) (lf 56630687899719)) (node (lf 1585317652275527712) (lf 6124994653782087483412) (lf 1585317652275527712) (lf 1585317652275527712))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 100059450884136) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 1117010363385856086) (lf 42336231399437) (lf 42336231399437)) (node (lf 15168258218) (lf 7969930269934786052116) (lf 15168258218) (lf 15168258218))) (node (node (lf 12013707411) (lf 1116987273641295879) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578662) (lf 918828887084318764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 6272631650169745866760) (lf 14430134419) (lf 14430134419)) (node (lf 1693419988264583256) (lf 936849887898239002) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 85837127663781805736280076) (lf 954873081225707592) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779502624) (lf 9150485880549023481910) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 66526426865737) (lf 6272568601973985820684) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 7969930278730879074340) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597603) (lf 3490133) (lf 8191327250706466537534) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 1026906483658801180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489772093574) (lf 8486529200181396406336) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 59930162274341) (lf 792714901499150356) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 6346382602072256233604) (lf 117656804573195) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 136347495383080) (lf 16040452267) (lf 16040452267)) (node (lf 121509793800333) (lf 6272523563778688778248) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958097) (lf 6493992586751244533782) (lf 1958097) (lf 1958097))) (node (node (lf 14295474325) (lf 1026920779659116598) (lf 14295474325) (lf 14295474325)) (node (lf 135802505322647) (lf 7822320301741961707564) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 828759097586614280) (lf 121510330671253) (lf 121510330671253)) (node (lf 1711431637323710524) (lf 855777391849848864) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 6375612447) (lf 116554273030155) (lf 6375612447) (lf 6375612447)) (node (lf 13356277955) (lf 1116992771199811638) (lf 13356277955) (lf 13356277955)) (node (lf 136354006204616) (lf 8191048000041778364428) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309863) (lf 7305766428382346068006) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3514795) (lf 13221568645) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8486403079600620503068) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1035937872303833160) (lf 114912455614661) (lf 114912455614661)) (node (lf 13208400242012120989734) (lf 7305658332095684329492) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1695879) (lf 85771235835932) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 954875276826345512) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 7969660047360073564168) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 999900282413105174) (lf 811059) (lf 811059))) (node (node (lf 2214780949) (lf 9060433978) (lf 2214780949) (lf 2214780949)) (node (lf 11584834534455804051482) (lf 8412679162496524402732) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 122610110882003) (lf 7305793433487435923464) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 936853181466918944) (lf 3260675) (lf 3260675))) (node (node (lf 2214830097) (lf 136347495645191) (lf 2214830097) (lf 2214830097)) (node (lf 55531042054213) (lf 1026930672914726970) (lf 55531042054213) (lf 55531042054213)) (node (lf 6241820749) (lf 7969741114352389636108) (lf 6241820749) (lf 6241820749)) (node (lf 3309873) (lf 7674701312056231444522) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3359091) (lf 1630343) (lf 1630343)) (node (lf 59926403915789) (lf 1026906483659063324) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013001) (lf 1117004865827717196) (lf 119311039013001) (lf 119311039013001)) (node (lf 1892581) (lf 7231979442191768993812) (lf 1892581) (lf 1892581))) (node (node (lf 9731940489) (lf 9328869416) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 136347495645224) (lf 12282388643) (lf 12282388643)) (node (lf 14027448521) (lf 828747002958528520) (lf 14027448521) (lf 14027448521)) (node (lf 8121147479) (lf 855768595756744730) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738740763) (lf 954868679756480519) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228341815) (lf 1035927976698921014) (lf 4228341815) (lf 4228341815)) (node (lf 9076798002144061571222) (lf 666609712812425228) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162383) (lf 828755800930730020) (lf 3162383) (lf 3162383))) (node (node (lf 15235080355) (lf 918820090991149084) (lf 15235080355) (lf 15235080355)) (node (lf 117111478853765) (lf 1117010363385823290) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967029966) (lf 7453340366678639755276) (lf 14967029966) (lf 14967029966)) (node (lf 3440961) (lf 7969903263730184568880) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3293515) (lf 972891881070067792) (lf 1204357)) (node (lf 15369281669) (lf 7527091322972686172188) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 7896161332227578953792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806307) (lf 7231799298206673846292) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 3539325) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 954863182198259752) (lf 3154468903) (lf 3154468903)) (node (lf 100344827939109294114947084) (lf 1035953265466703962) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315497005) (lf 828747003898052630) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 100059450884107) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091763) (lf 1026915279751823404) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632900) (lf 7305649318299359805448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249018103) (lf 792723697592205344) (lf 17249018103) (lf 17249018103))) (node (node (lf 121506572230805) (lf 109957203165195) (lf 121506572230805) (lf 121506572230805)) (node (lf 141300197695665) (lf 8412634131997808754742) (lf 141300197695665) (lf 141300197695665)) (node (lf 729161) (lf 7969669056758351577100) (lf 729161) (lf 729161)) (node (lf 3375389) (lf 828759099599880230) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 7969885260326791331908) (lf 1409359877)) (node (lf 1035927981061849222) (lf 7527136358968959959068) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964805) (lf 8412634141893413404744) (lf 48933166964805) (lf 48933166964805)) (node (lf 107598678076771388835266596) (lf 891794094777696276) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 647199) (lf 819740903148535836) (lf 647199) (lf 647199)) (node (lf 8781505959783715651750) (lf 963875879145439272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990904631520952460) (lf 8190984947447971807240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2105553) (lf 7010510428015306260502) (lf 2105553) (lf 2105553))) (node (node (lf 3691175955) (lf 1116992772206690358) (lf 3691175955) (lf 3691175955)) (node (lf 9076626847213796245654) (lf 8486403088396713525292) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990909030104334484) (lf 855785093397463048) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 210014640652382) (lf 936845484885409824) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 4228112407) (lf 1117009263874179083) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 900825483422728250) (lf 13624729795) (lf 13624729795)) (node (lf 12765570287955625000986) (lf 882782497342226444) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3522857) (lf 7305793449980110340134) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (node (lf 11611234467) (lf 8412634117704157593628) (lf 11611234467) (lf 11611234467)) (node (lf 14027399367) (lf 9150620998433449492552) (lf 14027399367) (lf 14027399367)) (node (lf 16577847527) (lf 6494019607249497178132) (lf 16577847527) (lf 16577847527))) (node (node (lf 7600842271574581133446) (lf 94567328481320) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 1035940071326973992) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 6051207670890045292552) (lf 16040730831) (lf 16040730831)) (node (lf 2023635) (lf 7674701301061115166742) (lf 2023635) (lf 2023635))) (node (node (lf 5972959255) (lf 125351036928011) (lf 5972959255) (lf 5972959255)) (node (lf 4362575931) (lf 1035922479141044268) (lf 4362575931) (lf 4362575931)) (node (lf 135804653084887) (lf 7674737322161552801800) (lf 135804653084887) (lf 135804653084887)) (node (lf 3514795) (lf 936856480001851424) (lf 3514795) (lf 3514795))) (node (node (lf 4362346513) (lf 1035953267681312868) (lf 4362346513) (lf 4362346513)) (node (lf 97926681079912863791333380) (lf 112156226453562) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832803997) (lf 7305676342096147333132) (lf 14832803997) (lf 14832803997)) (node (lf 3424567) (lf 891813893100847152) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4899086345) (lf 3252619) (lf 4899086345) (lf 4899086345)) (node (lf 90673421238057828838834188) (lf 9150611967044938924060) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1663051) (lf 963886874530332756) (lf 1663051) (lf 1663051)) (node (lf 2040037) (lf 7969849205141493235732) (lf 2040037) (lf 2040037))) (node (node (lf 14026940553) (lf 136348502523944) (lf 14026940553) (lf 14026940553)) (node (lf 12013838485) (lf 819749694074175532) (lf 12013838485) (lf 12013838485)) (node (lf 941365585509941392) (lf 765686706262507528) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974903) (lf 972862187813208090) (lf 974903) (lf 974903))) (node (node (lf 85232590957989897410068490) (lf 963875879145439243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691372703) (lf 7822284278442500816950) (lf 106115691372703) (lf 106115691372703)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455))) (node (node (lf 1351717) (lf 1035913683047612444) (lf 1351717) (lf 1351717)) (node (lf 125907840311429) (lf 1035953265466703930) (lf 125907840311429) (lf 125907840311429)) (node (lf 122609909481630) (lf 7969876222341210996748) (lf 122609909481630) (lf 122609909481630)) (node (lf 3178821) (lf 882809992917844030) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 548869) (lf 3211591) (lf 1071961177267748926) (lf 548869)) (node (lf 55528357404677) (lf 7379472334386467536924) (lf 55528357404677) (lf 55528357404677)) (node (lf 8412670170696942895236) (lf 7896107289032050409536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6376005665) (lf 8781541968785162420236) (lf 6376005665) (lf 6376005665))) (node (node (lf 900799099506311300) (lf 3473785) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 900814488306286632) (lf 97318390243469) (lf 97318390243469)) (node (lf 13758980291) (lf 1035944469373599828) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 7969876226739257507860) (lf 16040878283) (lf 16040878283))) (node (node (lf 1812111379) (lf 94561892663303) (lf 1812111379) (lf 1812111379)) (node (lf 11946721428) (lf 7896026213243641315372) (lf 11946721428) (lf 11946721428)) (node (lf 6107619411) (lf 891787497707929608) (lf 6107619411) (lf 6107619411)) (node (lf 16712130775) (lf 828755800259641370) (lf 16712130775) (lf 16712130775))) (node (node (lf 1286173) (lf 1026926277217255488) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 9150449851752004452406) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 8120901719) (lf 7453151215494289850380) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 7231979450987862016036) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335431) (lf 3178833) (lf 7674728344649111994430) (lf 1335431)) (node (lf 56628003282983) (lf 9150404801462079504412) (lf 56628003282983) (lf 56628003282983)) (node (lf 118211393167559) (lf 963875879414054976) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892579) (lf 828747003763834900) (lf 1892579) (lf 1892579))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 105557411708968) (lf 7449600047) (lf 7449600047)) (node (lf 114912724082829) (lf 12348989472) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493358686254) (lf 855766396733489174) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 5704425491) (lf 900819990360948790) (lf 5704425491) (lf 5704425491)) (node (lf 135802505339063) (lf 7822284272944942678060) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 7231871349203642138632) (lf 119311307530437) (lf 119311307530437)) (node (lf 141303956054201) (lf 792724797103849504) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 120956816408716) (lf 1035937874518523976) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441873584) (lf 8486457137089800208438) (lf 140750441873584) (lf 140750441873584)) (node (lf 136903762043081) (lf 828747003226963980) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178789) (lf 891813892429758502) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630618117) (lf 3490139) (lf 8191291226307494019142) (lf 4630618117)) (node (lf 26940786663433) (lf 8486367050803601473564) (lf 26940786663433) (lf 26940786663433)) (node (lf 48933703852101) (lf 8412670170690432434248) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909249589412) (lf 6272631656766815633428) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1433745) (lf 864776899422322716) (lf 1433745) (lf 1433745)) (node (lf 35737416572945) (lf 918844280247222312) (lf 35737416572945) (lf 35737416572945)) (node (lf 6376005711) (lf 6493920521460625080328) (lf 6376005711) (lf 6376005711)) (node (lf 974965) (lf 7010555464011580047382) (lf 974965) (lf 974965))) (node (node (lf 118209782145171) (lf 109960491499578) (lf 118209782145171) (lf 118209782145171)) (node (lf 136902151184567) (lf 8486421102795223040044) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 999900281473581064) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018049) (lf 111063023042592) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966579355) (lf 1035945571368353878) (lf 14966579355) (lf 14966579355)) (node (lf 8338874188302428700867) (lf 1026926274868150330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 761947) (lf 828752500785184780) (lf 761947) (lf 761947)) (node (lf 3391789) (lf 7969930279830390702118) (lf 3391789) (lf 3391789)))) (node (node (node (lf 73735) (lf 3457383) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8412670146501176623132) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013061) (lf 9150539935839179931724) (lf 119311039013061) (lf 119311039013061)) (node (lf 15503777959) (lf 7969786154746709934100) (lf 15503777959) (lf 15503777959))) (node (node (lf 5435957261) (lf 109955994943495) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 1035944469373550632) (lf 3691405331) (lf 3691405331)) (node (lf 16040714439) (lf 7231799291609604079624) (lf 16040714439) (lf 16040714439)) (node (lf 135255098540210) (lf 7674737329858134196246) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 5972959241) (lf 136347495383051) (lf 5972959241) (lf 5972959241)) (node (lf 4094009373) (lf 864791188308705334) (lf 4094009373) (lf 4094009373)) (node (lf 122609976631495) (lf 8191291192222633558024) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 936859778536783904) (lf 3227913) (lf 3227913))) (node (node (lf 3422904355) (lf 1117019159478976523) (lf 3422904355) (lf 3422904355)) (node (lf 117111747289283) (lf 116554273030202) (lf 117111747289283) (lf 117111747289283)) (node (lf 778331) (lf 7969786150348663422988) (lf 778331) (lf 778331)) (node (lf 3440955) (lf 7305766433879904206896) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548875) (lf 3342663) (lf 972885284000301124) (lf 548875)) (node (lf 10773348923200854310916) (lf 774704903854850076) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47833655337027) (lf 9150485886046581620800) (lf 47833655337027) (lf 47833655337027)) (node (lf 1585318752055656480) (lf 8781623033578455236620) (lf 1585318752055656480) (lf 1585318752055656480))) (node (node (lf 106507) (lf 3219847) (lf 106507) (lf 106507)) (node (lf 95119165653132) (lf 94564040146984) (lf 95119165653132) (lf 95119165653132)) (node (lf 59928820162635) (lf 9150621005030519259220) (lf 59928820162635) (lf 59928820162635)) (node (lf 15973761226) (lf 8191246162823429537812) (lf 15973761226) (lf 15973761226))) (node (node (lf 3422773267) (lf 900814492802809900) (lf 3422773267) (lf 3422773267)) (node (lf 34638307581975) (lf 9150404810258172526636) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295916739) (lf 999873890375434248) (lf 14295916739) (lf 14295916739)) (node (lf 16577650871) (lf 828759098794573850) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944730714125) (lf 1116998269764829248) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 900819987072614454) (lf 35738356162593) (lf 35738356162593)) (node (lf 5973385289) (lf 8781316788803793485836) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 7969876235535350530084) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597579) (lf 3375445) (lf 8191246185913173721150) (lf 1597579)) (node (lf 88859811084653856798556166) (lf 954848888547131420) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7896134315035445444742) (lf 1026926274868363328) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859747) (lf 7674539170375017906196) (lf 1859747) (lf 1859747))) (node (node (lf 112710479093893) (lf 100064618266635) (lf 112710479093893) (lf 112710479093893)) (node (lf 16040468655) (lf 6040272936) (lf 16040468655) (lf 16040468655)) (node (lf 121510062301381) (lf 5682227753418909384712) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911023) (lf 972859988789952534) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295408787) (lf 963870384875814966) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 8486367059599694495788) (lf 105015642841239) (lf 105015642841239)) (node (lf 121510599237829) (lf 8191102041038283653128) (lf 121510599237829) (lf 121510599237829)) (node (lf 893021) (lf 936839987327189024) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 112156226453515) (lf 2214846491) (lf 2214846491)) (node (lf 5033746499) (lf 8486466144289054965814) (lf 5033746499) (lf 5033746499)) (node (lf 136354006221012) (lf 7453178237092054122508) (lf 136354006221012) (lf 136354006221012)) (node (lf 3211559) (lf 999900283486847014) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3408225) (lf 9463472261) (lf 9463472261)) (node (lf 1333091880732508168) (lf 7896107269240841109532) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12101460473106039095364) (lf 8486466154184659615816) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 65427854647335) (lf 828753600833699860) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1695883) (lf 900805696709787676) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681310224) (lf 1026930672914726952) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449731147) (lf 7305577260705321746440) (lf 7449731147) (lf 7449731147)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 963870385950048390) (lf 116557561364538) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 34638576115739) (lf 8486457131592242069548) (lf 34638576115739) (lf 34638576115739)) (node (lf 103367511432038939215151174) (lf 7674701293364533772296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 130854232637472) (lf 3195139) (lf 3195139))) (node (node (lf 2214846493) (lf 125353654517850) (lf 2214846493) (lf 2214846493)) (node (lf 55531042021443) (lf 954873077803057210) (lf 55531042021443) (lf 55531042021443)) (node (lf 761941) (lf 828753600296828940) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 7969786166841337839658) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122439) (lf 3309935) (lf 1122439) (lf 1122439)) (node (lf 59926672416805) (lf 8412679153700431380508) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502109321) (lf 9150548943038434689100) (lf 119310502109321) (lf 119310502109321)) (node (lf 135805726941383) (lf 936849887495585812) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 3288604689) (lf 116557292929064) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 1035945568885194792) (lf 1499315) (lf 1499315)) (node (lf 5436448841) (lf 7969669054559328321544) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543))) (node (node (lf 1261056276323008520) (lf 918839886160166976) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 4362592311) (lf 963870381587251254) (lf 4362592311) (lf 4362592311)) (node (lf 135804116066455) (lf 8781650052977196253192) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685))) (node (node (lf 15235063971) (lf 85765799608348) (lf 15235063971) (lf 15235063971)) (node (lf 125907840344261) (lf 117653784674362) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376087639) (lf 909828289194442764) (lf 6376087639) (lf 6376087639)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162443) (lf 999907981276201030) (lf 77978150488493595035746308)) (node (lf 11611185285) (lf 819740897981153308) (lf 11611185285) (lf 11611185285)) (node (lf 56630687883331) (lf 8412634137495366893632) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859683) (lf 6493929535256949604372) (lf 1859683) (lf 1859683))) (node (node (lf 1155211) (lf 3441021) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 864791188308672552) (lf 3288719399) (lf 3288719399)) (node (lf 59928820162629) (lf 8486529212276024311894) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857051963562) (lf 8781587009179482718228) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578646) (lf 954857684640153644) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 963886882651390098) (lf 6493992579054663139336) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 206716307161204) (lf 999900282681540634) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 85837127663780156267462668) (lf 963880280480464968) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047604256) (lf 7822338321638029361206) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 5973385289) (lf 6493929530858903093260) (lf 5973385289) (lf 5973385289)) (node (lf 3277083) (lf 8191327236412815376420) (lf 3277083) (lf 3277083)))) (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 8781623061066245931070) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 1035913683047759900) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489704943750) (lf 9150611986836148224064) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134604257418382426180) (lf 101165002129428) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7526974222789667537028) (lf 126452897726475) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 900825483422728232) (lf 12819226791) (lf 12819226791)) (node (lf 990906280989769924) (lf 6493884492663606050824) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1958065) (lf 7010501420816051503126) (lf 1958065) (lf 1958065))) (node (node (lf 14295408773) (lf 1026920777309929483) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 7896107278036934131756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 990910679573217476) (lf 7305703361494888349704) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2105565) (lf 101166881308704) (lf 2105565) (lf 2105565))) (node (node (lf 2080595991) (lf 1035944471588290644) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 52232909905947) (lf 8781343810401557757964) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326247) (lf 7674701309857208188966) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 9150485866255372320796) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119310502125765) (lf 1117002666804461640) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911075) (lf 7674593213570546450452) (lf 16040911075) (lf 16040911075))) (node (node (lf 1433759) (lf 1035913683047514123) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 963882476215304232) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 8191020976244990836744) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 1071957876451164182) (lf 679987) (lf 679987))) (node (node (lf 1543675913) (lf 6040272907) (lf 1543675913) (lf 1543675913)) (node (lf 11584834534455803985946) (lf 8486466138791496826924) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119311441748167) (lf 7674728314962298044424) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 972881979022753824) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 136348502523994) (lf 4362346525) (lf 4362346525)) (node (lf 55531042086981) (lf 1117002666804314170) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820701) (lf 8191102043237306908684) (lf 6241820701) (lf 6241820701)) (node (lf 3277107) (lf 7969849217236121141290) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3391859) (lf 1122313) (lf 1122313)) (node (lf 90671650296583557193433100) (lf 1035913683048022044) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027399305) (lf 8486529206778466173004) (lf 14027399305) (lf 14027399305)) (node (lf 2040039) (lf 7305766418486741418004) (lf 2040039) (lf 2040039))) (node (node (lf 11879456909) (lf 125351036780551) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 1035953265466703912) (lf 12282388627) (lf 12282388627)) (node (lf 14027432137) (lf 8191047997842755108872) (lf 14027432137) (lf 14027432137)) (node (lf 8121147447) (lf 882790193923620890) (lf 8121147447) (lf 8121147447))) (node (node (lf 50031738707987) (lf 954868683179196480) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228341791) (lf 1116992771199549494) (lf 4228341791) (lf 4228341791)) (node (lf 9076770979996205891734) (lf 6051198665889813790732) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211535) (lf 7010528450110397169700) (lf 3211535) (lf 3211535))) (node (node (lf 12013887651) (lf 954848888546983964) (lf 12013887651) (lf 12013887651)) (node (lf 125907571875973) (lf 125351037190202) (lf 125907571875973) (lf 125907571875973)) (node (lf 122609909481630) (lf 7674701295563557027852) (lf 122609909481630) (lf 122609909481630)) (node (lf 3506497) (lf 7969930285327948841008) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1335429) (lf 3342667) (lf 999913478834339920) (lf 1335429)) (node (lf 1026915284114751620) (lf 7822239228152575868956) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821732469624815622) (lf 954868680159297600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15504023779) (lf 7305586274501646270484) (lf 15504023779) (lf 15504023779))) (node (node (lf 1155085) (lf 3359103) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 100061598367784) (lf 4228243499) (lf 4228243499)) (node (lf 100344827939107644646129676) (lf 1117018059967332442) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1639370194458083372) (lf 7010456384819777716246) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 12013756563) (lf 100064886734902) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 1035922479140782124) (lf 101717107957927) (lf 101717107957927)) (node (lf 102762974726248130400632852) (lf 7674584199774221926408) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130777) (lf 882795691481792544) (lf 16712130777) (lf 16712130777))) (node (node (lf 121506572230797) (lf 109960491647048) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115624272048) (lf 8486421108292781178934) (lf 106115624272048) (lf 106115624272048)) (node (lf 991321) (lf 8191029985643268849676) (lf 991321) (lf 991321)) (node (lf 3391773) (lf 7305703377987562766374) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 7969930296323065118788) (lf 2483101701)) (node (lf 1035927981531652230) (lf 7822284264148849655836) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 40136939708425) (lf 8486421118188385828936) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382180388) (lf 909808493555613716) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 81605370723245044590002182) (lf 819740903416971292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 105559156588584) (lf 1450033) (lf 1450033)) (node (lf 990906280989720716) (lf 5534689829625983565832) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2105521) (lf 7969741119849947774998) (lf 2105521) (lf 2105521))) (node (node (lf 3691241495) (lf 1116992771199516683) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 9150485875051465343020) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990910679573102740) (lf 882806691161735176) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 210014640652350) (lf 972874282441244704) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 6375596055) (lf 117656804606038) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 918839882200645690) (lf 14161600707) (lf 14161600707)) (node (lf 12765570287955624935450) (lf 891789696731185164) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3195179) (lf 7969876236634862157862) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (node (lf 11745452195) (lf 8486421093999130017820) (lf 11745452195) (lf 11745452195)) (node (lf 114912455614601) (lf 7896161338824648720460) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 7010528441314304147476) (lf 16040911047) (lf 16040911047))) (node (node (lf 1187857) (lf 100064618266664) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1117004865827602472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13893198023) (lf 6124994647185017716744) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 7969849206241004863510) (lf 2023603) (lf 2023603))) (node (node (lf 5972877321) (lf 126452897726522) (lf 5972877321) (lf 5972877321)) (node (lf 4094124077) (lf 1116987273641672748) (lf 4094124077) (lf 4094124077)) (node (lf 122610110881943) (lf 7969885227341442498568) (lf 122610110881943) (lf 122610110881943)) (node (lf 3547567) (lf 972885277557686304) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 1035953265466703883) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 1026932871938015290) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832738461) (lf 7969759128750899150860) (lf 14832738461) (lf 14832738461)) (node (lf 3473719) (lf 972878686393663536) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899282953) (lf 3375481) (lf 4899282953) (lf 4899282953)) (node (lf 90673421238059478307602444) (lf 9150620974244193681436) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 99739700883462732043010058) (lf 8412679184486756958292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1876169) (lf 8191210134026410508308) (lf 1876169) (lf 1876169))) (node (node (lf 14027202705) (lf 136347495235595) (lf 14027202705) (lf 14027202705)) (node (lf 12416491669) (lf 7084369473998944649260) (lf 12416491669) (lf 12416491669)) (node (lf 1728595) (lf 792708304429383688) (lf 1728595) (lf 1728595)) (node (lf 7986798679) (lf 999883785980084250) (lf 7986798679) (lf 7986798679))) (node (node (lf 711654513434574986) (lf 963875882702389312) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 7896071254737473241142) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 5973401685) (lf 828743704692031500) (lf 5973401685) (lf 5973401685)) (node (lf 3326223) (lf 7305703376888051138596) (lf 3326223) (lf 3326223))) (node (node (lf 55528088969251) (lf 1116978477548240924) (lf 55528088969251) (lf 55528088969251)) (node (lf 125908377182341) (lf 1117018059967332410) (lf 125908377182341) (lf 125908377182341)) (node (lf 6376104025) (lf 8191237151226128269324) (lf 6376104025) (lf 6376104025)) (node (lf 3195205) (lf 891817192172601406) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p38244 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1de63bc80be904f223441384f2a36f1d6405147798ef21d9c040477f8efe02fa8dac5330b691d4e0338752a3671dd405f51b1a24208ba8d7c1350a7921de44a88770db146b61b68a9496df0dbc5b751ab8ece1f428d4c2ff0745469e1c782ce8f6b1ed411951a586ea250a8d1c26305bd44c600b80bf22621d3a8d0c11106051f0e42587c2a33f01c40e5855f0299200643e8800a33b0444891480f8fde203a3acc759017d1dde3bb80bea2670d4405f913302f1466e8bf8398a33303dc16f425586a209528cbc5c70a0e17942de511780e6445a8cac1c523270ab41c25191812609528c7d17104961eec44351718dd245c28c6c36305860e623adc75b0f71462e1ae836d0721462645187e5912a1f928c3c1c5230b0adc1c250ed80de43b28c1c82d0fde1dca3b8c7c310961dc28c0c0f7050e0b7a8a0c09701ee0a1c8a0517f91061fd28bec1fd060d45ee1558238a2f31c5c8bbc7351102225444947bb90e61eea8bac0c501a2451a883c6e90a0616642e491068ebb1d7441a51178556445a8b9d0b90c1d45c63788716a2df228c420c895108143de87b907091072214441477d8efa02fa8b6c125060545ae41e885511511c6637486f10e32140c2e488810a3e20c644a8830a1db03ec8a347e3a1da1f8a8b4c6fb0bd21d028b3c1c5071106160e18184a2cb0b8c1ba8354a2c713a42fd5161822644b288dc0c50196446a891c0710392448a3d9c06b0ef61ecc05f86a30469457e12b87bf817e44c43df515d80a642c28adc06f01fa11dc045515983ca193411a47b190fa1ec23b3c87d0ecd42be0378051215d020e07a8082a28701a405f91430285455e45087e2a2ab03641c447cf8f7e1f3c165476b911e1daa8a9d11d059541f636c873520fa21d28a8c741113f1cd483e889ea297419c42b51278c721b648938856a283016405a513d911e1efa3dad1410f611eb6035914a8eb31dd444687688eaf203c05f87590efd1d363d687b50e9a1d5c3b1880d227920263bc80be8ea702fc3ba87790e9a1d4c3b18809227b44f4040514f817e10743bc914d90fa20228a5c1e5045d452602990908f9f223c3e7514780a2020a8a2c09d09ae03723c3c87d0f0d450e3c3914190fa1de289fc0eb059b02fc3be82cd0fab1d5c3ea513d800e10723c2c88d0f091e5e4368796a27711542025129a2521eb289cc2b7067944de44687ac8f2b223c3ca4805911a201289ac0bf22671e54898c88f0eed060604c8180a25f031416f512d838a41aa895c11102951e263c4886d0f6544a644687628f03223c3c05127914221d2892c7570f69448e192814aa2431ed405f87570ef9447e2378088830b026408c8184a23b02fc3e6888d0ee9446e02b80b4a23303140638388a22f07a411c408980de022288ac073056e07a411d511380fe2a4a888c6f10e7e41a438a408580aa0212835c09903090e0e378906a87030e0c06b8380a21f03641c2510d87da1f862ed85368ebf1d7c3f0510b8b4a1caa884c1f303ea1b9a883c51f106a1c643aec75d111144162e981d30c1d440e0b981928ec321fc3b0889f22031bc43a050c9a1921f8a87fc6ff082a153a87ec2ef060543660e690d9070943ee38483450e5543e63848747068e1caa87bc6cf0e8143d6429875d21e71fdc1c950f183b6183a877c1ed006d43b63b087f0a1d71fc4874c761113e438a873c1eb00b2087a872c50d0b4a437a871c6fd0e81438628685dd21bf04d429c50dd87261ccc30750db8fe21f6645087d8a1b3036c2fe50d78c1a43564188895109d1d6e3ad87f4a10b1ba484250d382820c5a43cc8790db120ce4428832907f20fc450879c8f1f1d743c750d1908e21543f450cf905e4336450883ea19720fc864c8a110fd431e3ad87dd062d20e64508838a18b0b7416a80dca1871c0c2c490c18282154285fc2b304c11d2e1ed80170ffa22343a550bd8e2a42ee30690b99106221442850b78dfa0dbc18a50b5803a00cc2014dfd9bfa09b47f745678ad6159c09150b380de03ec04150b180de42be23c80888af30ef42bc4001800a000414b822f05961eb444687cca15b031406485faa15701d4218870b085d42a64368788a14f10c4852c6590cc61b9a851c0cf01aa00da850c73510b6221444b41ed83da07bc373509f80ea137c217509d8e0e17d284dc7290b69426608b8516a12f1b6c37085748c23179c308509580de020a849c111027142460378477010d423e0378471010d15e604e84df091115ce2bc86dd0ae5423604e83b7211917e626c807508aa0ed421845f58bf203642fa446b89b617ea22fc06f09b2117c218408580de03f42358084a11b128c26b8488a117144c28a86e5210e0c02844c7350722224c44a87f2a10f087410a8036a10b1bdc2cf8718a10736640ae8df8a103177c39c507f8b761cd441f907d9142224283dc1f104c141e637487170c7241de4408859912a216283ac27920e71cd43e48873113141c62e385bca0df045c09081a4a0db1ba437886730d4241ae38b873f20d321fc833c8a1113d419637486f50b1a1c62831c6e90b361c6a830c6e90dee1c6282fc50f0a2200da81cc2e306d640be1ae83529f7740e4817864d1f7541760f882b10481416e2e390598bca415e28385baa09f1614277904ea0ab161c2cd8c06a0a730b42c28c0ea0a308a412547158dd21c52827c415089d) (ReplayFast.packedGroup 6 0x220438d529187f2191a947c6210d1d4a363d18890a517274c2dfc5e70b7d499e9338850a513222438a52878122025493192858a064a0e42192819066147a93fc2b3070949f64408714a4f71d2439c5279909e214441888830a3e1b3c38a52778c4a188c01b526b8ba649aa93ac4eb0c1949ce2c8851f24e304940d551c585a64712931c5c924c549be8bf8392a4db04d41835177a2ee1c52935c091011e0d940eb8194a4d3465c421926791061c52932c2e306ea0d6a931c5030b8149861599166a4bf01ac406914d224a2024006822ea4bb0ed422b842ea4b7016c05b52598ed6201a7f7c41d104f209c04047858f0a1da27f6c19101451fb6313868e86f70a641c7877d0fda0dea704ce091fe6112c7f64e09887e11147f74e019c1219347005257809e02da92ac1c3023205fa847c0fb00aa423a929c1c30295494610f82f10605493e07380470932029a926c475011547b60e685fc8cdf18bc8f646698cd219bc373524b8bba1ce2924c5df0171491e1e083bf0dcd4916407841aa267024c14f91328f7f024c14f83510f7d44a6894822ea4871364218524190ce210c2dd523f873a1ce291ec2ef060148ee3a483a2a473139421b523788b210c291ac07103920372919c1cb029548c635f8738a45f436c1c8522da24648ae00e9094a3b70a740f2809300d620243d891daa45313243ba522781b613f2912c5db0e711b0e3618738a44704e408a8300a443189c34a521f8b461434886521d8756106a90dc6ab01b948662a0814ca42f1a9c43687b6a42b0534019842ea4270ee42035211866a0cbc373520f8c421a52906d1fb23fd482e24c80a4a12303f4848520988e20222903c5db0a714816394834aa4071364217520189b213f28ffc6bd0e7147f606380c5070947ee07c81a1096602da8fcc343071147de01a8404a3e3205c3bf8763101e47c28fac643043d47ce0f6821ea3e30204003841aa3df15340a151dd8a8217da8edc22d06160dfa8ebc5691129473e3b38080a37f139c8dec3b5086146ee0299094a3670eac20e51b1839244aa8d3c7f90e69456615d8384a28f0ed422c8406a14f07943e7c2950f9e095a82ad0a10c79414e3228406914303e425880b887771cd43fc839287730eec1dc86e6913b014484a489b9122214c306433f829a1c3c19c4337866e1b7c19f4899811e475a44bc06b23611ed603587b48f670a943d9489580ea429a449c4cb239d1d36036874c84ab024c12a488f8532469a446c2a3237d2216036915890fb4154829487b80ea477243cc07523b521ce26291ba90e3023c8de408180ce020231dc6eb0c7518f6375863c82f302440bc422d80d608b2053c08f014d095e049825682f702440bd417d812205f220fc06d083d1076036841c8147023c0514481812a120220dc06d0835108e0368422884301b4210423180d608c211ac06b046908be035822e846701ac119414380d2050a23fc09508fd029604780a48a471bb429145218dda148228fc6ed0a3d096604982588907025424147178dd21c5a38dc6e90e351476376851c8c7f1bac31f46378dd618da31cc6eb0c7121be038914690cf221443c4865910a219241dc8851075204e44288128fbb22143ee47b9910a1ee23c6c8850f19216e442885a90ab225443d4821912a20823e3c8950f8d1e7e44a879e8ea321f43a84817911a46ca3fdc88d102d1fe63fd87f88fd71fec3f547cb8ff61f2a3dec7fb0f791e963fd87a48f231fec3c8485390aa214a423c855108d20f642a883c906b215441a482590aa20923d1c8550f45218e4398866904721cc411481590e6205242ec87310b91d5645087548fdf2284431469f8fde1a7a436c7ef10e120b63f7882c90071fbc401484b909621ba176c86d05d91d3e447874e8fff223c3ff47a9911e1ea239ac89d0e69224644d873490f7224c39a487591221cd2435c8990e691f5e44b87348db321ec36c475590ea1b6234fc86b0d3d0bb63eb82ec802f1d5400b47518ea2005a3a7c74f002d45ee039917aa1cb1774872510b8e0e442a85fc09b217d122604e84888177025c05d40b9812e02e211cc073047109060398240847b01cc11e423b80e608ea11fc073047d098604d8260a0f7026c83d443180ea10c20a5c07102950546038815082a701c40a9408b80de022a05bc097016d02d604b80b4829f01c40a7414d80e20532043c06f010d05fe04c817e830702640c1443380ea10ca21ac075086910be03a842ea13f0ef484f514981fa452282ec07320b944ae038912aa3db18b401b47c990e61f228f5c247234d47a63598738886f01d421b47ed90961fb28f3c5e916a5207e3f7881ea3cb13dc25b4793911a1e4a8f1c08f01ca09b402280a2a3c307a415c91d180e647428efc1e9043d1efe3df82588ef701bc0298086817f1dec05f4083809e01bc04150b380a642ca8eec465010d476e07f84d901b9476607f84db01b9475e3ac80a6a3ab285c1b78a288f0721b43c151d3950a0db454151d18cc208ea413c8050ec51dd605f88270ee9473e03380950eae46e28e6c6e907051ed63da80bea397201c40cc88f1031472604d82a901b9471e03380bf0eea22343b18081000a46c28e2c2db01b9470e03982ab01b946fe0dc8091237d4706451873ca37f042c1879142a37b00ec05351b98986019c1d791b8a377019c8dcc4430839)) (q (ReplayFast.packedGroup 6 0x56c7a253d591e2050446f53d3848e09147bd53d184324adc18053cf80e601c4177833c9ec300a400c840700ea01cc47488ef11f223ec47283d503b63d84795864d1eb54f36038806f1da2350c0ad8f48a79711e404553c9852e225a9e3c74d045d4f1686d8392a7871b8437281faa783158c0a653bf875610f420d53bd83c24e86152822ea39f473c415404f809e4e8288fc055223d4eee0108029005e00d482f853aa773200440d53b7a14610c29dac4e708614ece3138696a76312ac9d7c3b709114eb614d80e510114eae8848238903b1204353884b10394ea62dc817c8ee30a543b8410b836e042c0a153a78a264e961e286e6a7470a7411a53a181ea021a3e2c2570f8a21b43535353a6a61a9a9cfc1db273b49bc38d539b90661fd29ccc073047600b406e539791024e5642c8636a72714349c8c70f0dcd4e2e34c938aa71f0144044538d8b5244329c5c3d30c6d18f61ea92ac8a371b4c28d863ca7130d9c34e80a110d6208c25053878e1e15c29c2c737090a12ea9c1c2f3025e0c1a9c0c5c70bce16ea1fbc0b305190f961f283f7006d4dfe34d836304060b0c13f537d86de4bc29bdc05b0175488604e809b244140668088d49087e40629bccd231f4a10fc7d35129a25202028bbc6e90b36174c8bb5377907215429bac5d702524a2a9b9c5db24f54dc61368dd8a6df080c31f536d8d820e9a9b5c6190dd641f29b4c5a726554d9e1d79130a6cb1b941815363a5c2183a9b0c6830b593c0e6d3826b1e054d7e833873ea6bb1b6441a851ca6b7177c25d53598d421cfa713ce371c4e062c6bf53578e6a1fac8b25333812e026c9995355812e02642ee813503514d4e425877ca6a3027404d920e87071ba41ba8382a69f027404d934f0d6e1a4a9a7d27b0e6e0334065934aa69b09ac1328de49efb37241338f7ca6970e241d253498fae4d1e441871aa68b140c28f50d38e06434a9a1c02b003604e29a0c5030b26147a99fc0970132069a99ec2ff03514cee04b809b051d4ce632b86e6a66f21ac42e8636a66708641475323862e4cc438b489f913e1cfa714c09701360b641464dbb9b7638a271cc6f7266536ee9918e39031e36ea99ac7e50fb5431e86388a49c5338a477a5333862e1c54998c75f11154cbe2f385bca65b1d7428f532b8e0e1caa994c02b0196052a993c191031236c2433c86711494a0694087d6a56b4ad428e53258dd245da714ce29032236a2991c18903163602990c18f1b894c7e15881f104754c76155930aa637016c05c531995ca2b541e98ac8a62f1b34369854ea62b139444a531383ee07e43735311a0b6161c2f2930f9082213c307530d81260a543be530b83d208ea8e5c4cb075e108c8e58482a46f0ed491b5309899e0ebc3268422a60f19342105305812a133440b530381ca03bc65853018c0a182c6b352ff848a078410452fd838a05fa97dc6f90e7d4be6807844920394bde2738434a5eb0aa414092f383d60982978c3630725209e0388826a1bf143486f52ef80c2484a976c491091a360a975cd8b02be35c2974d16f0b79209e03a857286371314221882708410c4e18986d10635396e14b829b1cb54b9e2dc847e8ee3099c3b85191889a1124772477181461dc48c84179836e042c0bc52e5855a0b7a971c7f910914b864298890a5bf026c15980dca5bb0adc11c411f823e41aa96dc061006d4b6631492d78e1a1b9a96ac0db019208ec00f8086a5a7156c968c4e5086926c626f89b0a59f388c712855b1c3d4b362e792790c194b2e07b80b8a5930dd483092c7a0d21d02962c5df016606aa961c2ad07114b06833873c93bf1ccc95389dea57f08a47d152bd945e0d945e052bb8c3218e2945c5010afe147a4efc50113bd449e30c9126a1e3183c4f3c8531151277e2bf91690a3e274e41988a4938b1d1c39c49b98de2441a4d4c2d9074d262e3cf884e9277044c0bf48d79276235c945868313cd24ee4e9928b13ce024404a90f113161d1c2e385e70b7e210c423883b115226a44dc85a5138a141c8b490c306d224ec1a383a29353179c2be85c7012a02442df8841109e183c421883b10664a2c4f38503250e147495d89c50b4e277c4d452bb8afa1bec955c1550aa14a9e1b483a2a1e315f404880950b8e179c2df8841109e43c2826c35d254d235e94589e70e8a235a4d8c3bd0861235e82681251352024404a808f0e72171495589b90bb617744d888d713a613bc2df88451092208c3d2849d0e62065a205d2b50a451006200802108154ae63a28738a56703e405c52a180b612ac1db8402a09b26a482689b90122025495992a0a56f1b8c32352b5906a2242959d04d1372274c94589e713be172428188431066165c28e52ab8122025495089d3108620cc2c785c52516279c281851d13bf0f544ef504da516279c0488095011e274c82685c50bb626c427785bf108a208c24e869913bf19f44ef504d93a60254047853f0a72143495589c5108217bc427858b0bea171c306904d1c1a13bc25589b0a563179c2e3860ea5174a2c957c88122e14ab641888590c6e1b4c28e52ab8122025427f850d13a62714954c5ef0b854a9e1b68356a54b1ad434752a383a60652945c84125154a8693189d2a517024404a928b0b8e274a94fc3f90a794a76387857aa5371c3c19d52998a1a14ea94bc50d0a714a561778304a527) (q (ReplayFast.packedGroup 6 0x36b2741c43901aa030c27e8e558bb647fa6b3c06f09e24f9c6b3413d852e01943be9125027a08b2165c4f108720d1c03882cb1caa46d42da85311d0610fc82391ff02b63b8a823c3470b6a14c48da91ff1eb93a0e06a80d100ea3a0c2fd90469d070d1c735c5b50a6247fa72ac4f11caa1114735871b1112214c309860d0b8a47fc7414e898c3218da741c07102b63bb2735ce55088a0b2c73584f1068e01cc17f88fd1d0609141248fc70d823e82741cf731f2a091c3608f809cab1674278834700ea01cc8228fc30d823fcc12388fd00ea3a0c82242cb89e210e41a380d5018601d41658e8b09fa39542be859b0b1e16144dd89c91cc7176c94b4e5580e601d472a8e8b0d82398c12388fd1d071c6c44488530c1a17148ff42cb89e210e4039807100ca0064013843f088a394c7108e571d0a3a54741852f1d12414c726821f04c61ce435f86b31cca3a5c72080eb048e0a5c16584d3036222b488e505380e6395c1228071068e23f438d888910a64f6c3094e8980e6395c1a383f90c8a393412288fd11da1c6c2e890ba9d07111421c843f1ca63a140398e57068e36fc72682451b59394e06a80c309fa1ad48298e891ca64b347414e5380e6394c32682a509a6035406184fd09160ebc40e52cd894a47fa806cd75036235c2735c4f1087203540618075201a39bc73684fd087e39ac829c4af23fd403621c834700e216749eb843f27fa16d42998ecd9d9a056c7a14ef9887e40326dfc0290032414a6d6c8fd259a23ba6b7cd6f1df2063c6df4d6f832206246d644f189e235bc2268439068e035406885b30bfa505a278cd6f089211342788439068e01d403892cf282a46d4a10cee102b63d6a967cd6f089a13c4038941902c2056c967541980ea01c4755940d82ae38f294fc50d0bb64a7a9fac6f10e7935be278806f00ea4f9c6b04cf7816612fa278c4f109da110c9fa86b319ed34be1b6910099ef0354068807300e201bc03285fb1a5e33c46b782a50c9a503467b8091036e4d4aa06c02501a241aa9fac43b08860354068806f27ea17ec6ad51af8bba46ba9fac43927ea5064a06541f81a20094840817ea8330d1c2da540d888250629fac44126c25062660d36f198632ac0c58cc0a6df4dbc658818f19e54dbe0c88189195d4d862978738a26350746a04fef9062213c7b0c5cf0c1d3b3e00a80051fdd3b0634d936e868f504c1a34e8180ea3b0422184491d013b0603a806f199b333c21d8ccc938701c403793f4926b171c8a843479d821ca41a3893513863d84221844900ea01c4767900902ae14cc7364f6193863b0449a85a90b4a1ca44928997028244c409a8f60a26301c446681d31d493d8603893f293873b04394807300de348c76089350b5216944e189251ec2265a4e1cec1126a1694394807500de270c7b08677127210546a04f6182823b04394807100de338a49ad40d22623b04341802900320d1c33e84070e5224d4474806f11de4d8447c49358cfa19dc0148019080e01d40378f61126a507c1148d3f1a8210ec4d3541f80de24949b0c3d51a7d44c6760913126c13d867b088eea2630d1ca06867d1d821ca401480190b4e101ca0f892511d208a433b89a6827b04fc09e9130a83f01d4a0ec44308924022a06cec10e52503403980711d76056c794541b8ec6201420d540d80e601bc6915401848a5032760d3e728363b0403894011ddd506e760806f27ce35aaa0cd3e7282f01d40378d6b08864122a0ac07500e2110c7cfcee902b63d92760cf9f02ce057c76054138e120d149e74ec180e23b047584f9f868e01c40378f9f0c16336a7cfc06f02ba343c760cec10d064ffa7b8cf7104923e7aa08c07500e601bc220844d1a5127762bf858f132d24d649a822913b9503e1219403848a34ea8d5d1ab05954ffea02940327fd0d1e9f38346a81b01c4037940b9d7234840ad8f24a81301cc038806f1a5a501e75f815b1e6150162c4859d132d500e03a80710a1a15da9ffc5930b3a26527b0c9b7045224b2760c0d501a21c1c2fe43479ec24ffc0388eef068e3b04a00c15b1ed54ffe7b0834727fe3b0403881671d614ffe1a38f6102be3b0603a807100de35ac67885471ac10d1e7b0806f068e35ac038806f19e2057468743479ec24ffc760807100ea15cca008347138723c449782290cee270aa00c0711ec201d42b9897b280201c40ed8eb0a80301c47b080750ae625ec0ed815f1ed53b06038807300de3f24697815f1d814ffe03793e71a8e3d849f3807100ea15cc81090171daa11142a38683132d4ff676993fb82b63d2a9fccd4502ba338a7b0d3e71ec14fd69f993f5199201c403793f782aa338a9fac07127e601bc68053f3a7e6056c0b08e18a7e738dc0ab8ea48f1308d43c48142a7e333b40aa8cd2a7cf035406885fa9ec31ca47b093e701aa030c80f84fd27d31d1491253cd82b63d327b0d3e70b5a1c1c394872300e201d42bd80730dc24fa49e686b50d8219cc33e83a71ec24fc41238fe0a7e301bc6a34e4582ae056c72253ef80e201bc67893ed1a1d4f9e06a80d10b4e17f49f353ed82aa335a9f5c1db11c939ce6a38ed502ae39ca9f4c07300e201bc6978ec102b63cca9f3c72908e6407a9f2d2c110994f8e1b790e327c30e449efc7f911554f760ed8968a7b7056c0b08e20a7b30a0416f53d780ea01c40378ecf1a82) (ReplayFast.packedGroup 6 0x33ce7358079059635a4745852f020a0494073809f011e1314221843900e601c403780250e721c9c2d9854119f606ac9188cff052e1d24902830b0e1e0bbc8a18341036e4bf46794e8b8872426a742d2e10c293a0e28b86e69d0306440c48db29cd701e40ab8e6a9cdf0354068807500e2411a735c07902b239aa736c8530fed39ae037807902aa3432732c6dd0dca0d026b4c079024a270a25ac029003212d46b44e5784da028a710c30b24090b2e03c82cb1c420494a0c4e2180f205841654dbf8bba100a6b4c52f0805331637a8ca58a9e20f494449dd8ed6028a259c4b323fd22de1228f7e89e3181c27848b58322038c05244118e1e0d02188c6e10a790b2e03c806f00ea01c467481551a0d01e6208807906220b2c21c80d5018613f439489dd0a5316d42d985278bb6143429e42cb8622149c03c82cb00ea01cc038806f00ca00646648d411a46338c69f84d1037e15341d586b50d82406469a864d0846203c710920d19710c46293807900ea01bc1888d411a7e10ec6a1431180f2149c165807500de394c18886071ab90c4603c8527116a1044394843919a20b2c2f1807500e216cc2da85290af61c2c8f48e530a8233142be84d11b7e181c039806f00ca34ac6528d690c9a279445b81d90621394e03a806f1c9b3414685843b1a0d3886047829701ca1dfa6dfc07100de339c66cc43b19d922d60378e8119a5149e45a8527082210e466c8dbf00ea277471e4dbf8a4e01d47a24cd9916a10e4293841127ae01d403889dd02b6387a45ac8b50892149c9674cd18a6216d2667c26d014d22d603c852700ea01c4a104527888610fc03c8411087201c429388b5199e056c4ee8ee2999f3d744eec7291cd522d67298e848a4f01c47664079882222d439484390b660b2c2f1807500e2104421c8029003201e420185270af61b7c29984050c8a0c1a03cc439116a10444ee8078998b01c403781b5037e336a09ec15b1ae901e66df8ccf08720f24165807100f215347298e2080f336fc1658ccf09a222d421c83c9082201cc0388cc51ca6388472b81bf19a2362425a84ab1d220ebc9188e65012a0a5c12380eb00ca202403c914d027a108c008822b2285334621c83c91ca6122c01d80e119a2399466c923f00e6395c06980c300ca0b7c35b82631d2e0a9444c4cd98a5e426a668c0e1007601cc72b80650032009c123829727fa226472682630c8a087a662c06f09a201c46698cbf1cda128c25881bf19a232ac0378073198a019435a86c119b2331c984914d275939b60478095195612ac6684dbf999e01bc22182cb0c0e330a667c2cb00ea333c6df8e8b0c0e38f2712c1e1045936fe45a8411087200a400c853313ba100a3aec75d0e35359e03a80710dc21b6c2bd4ccf887222d420880d5018613f46b389dda36a1c9c74148b5916a47fc208807500de27742998cc91cda110c73749dd887222d420889b38e721c8c2da48b58872104403a87370a5e26cc45a8f851cd926ce037852f0e6e3e1466448b5887200a400c84110a5e100c39b941f095212bc16585e300ea01c42218ed120363c542a685b91b7e0c044df87578dca1b7c2bd45458a8a350422590088a8b111421e8d3e8a871bd438a44118a86104416585e3104e10e406a80c309fa12bc2a2940500ea01bc66a8e8d087e3a1a2a2c4110872150c06a80c309fa1cdc829454388220b2c2f1882700ea50443ab85432602151482286071ec9151621c807500e22774225844d20763b9c29a85451365150e2f18827087201bc45a89dd088a11042a1843d136614d46ab48b58bc6209c0398071284e110c7e38eed05fe15347ca824511e11046165923123fe1d5c20894270bc6209c66744118bc6209c03a80710822389445a844d1dce3fc42a2942a916b01d40388f9e882350442f1882700e601c4268844508863f1c7768ff705fe06fc2a680eb048e3e5445a807903c24f24208813ca857091c4784ccf887250123abc0750eae333c746844d1d15333e22284431d291d5e03a806f0eae333aa08c075282250ac222901d88864072a15d01528531134809542780de509668686071ac94c062f1807500de341c9808d5ea847079444b47ad853a1eb2a0bc253207150563b091709f0b00a400c8f84a82301d40378d411a8a11046a153fd852e07841368899014e104c3b687b1045d4f9e12193c89d0714cc74153db8b924d12967c07500e23b9c0ad8f62a59b3d242218f44a5833d6c2218f5c9f0b3a0c2014e5b848a3e12327c64f0c9a391638a92c110fd389603a80731f8650447e04d6780ea01bc66780711c3e056c71e43b39c8a3892188c64d054a20248a6842300260ecc1d8914306220c3438a875510fd1d5e66a844119a50b2e03784f105960d1c9668d6719a6335421c80d5018613f40378073198a01c465f8075199e01942da85b30bb61504286853d1986128c25881b119a232ac04a84cb01c61b0435a8cc719b2396c3ab9308a59b0d1c06a80d100ea01c42be859b0b0a2724823c5fb0ae5359e2ce92cd09e20b2c6b3843900de411c17f8d1ea08f035406184fd0d7a411a966c34709e20b2c21c806f1a8639ac6a250538bb63a0a6d6c6e10db615da6b3c4390596359c1a38e6b1b59411e72a8e83804a006484081389b5b0b2c6b386c109e20d1c7418dad0b36163c4dd4dad80e601bc6968d3b0486)))) (q (q (ReplayFast.packedGroup 6 0x1a6c72954798bce51e2a32c5a528c953de2e385d118e9262e4c58198a9eb2ed41b78c32a9e71c3431586e6a9e3015c07b80b4a9df171c2e98a78a9cb1b8436e94e49d0b0d8c74254ed89de1832a75c5c70ba23052a74c5c713f1539e2e38a42a9cb08dc33954e3876e538602f8404a9bf174c52454dd8dd24d22a6dc70b0dcd43ce3d190f2a9b3174c2e88a608c130dbca6c86090bfe43ae8758392a9b30dbc830947110fe180487454d78ba2174c52e54d58ba2174c51e54d380c2017429e54d185864222a67c5c7169553362e385d314c942ee85d871aa9971a6c42a54c98a023252a41d4830e29531e34c83d7256953162c783d50a39530e42d87f4a983018420354bf8a064ad2a5ec3d7255952ee1058d78a933526442f54518c321bcc83c4e8583b63a1241ec853107a20d437d85010bd25142a5cc70d067952de3fc918ca56b1bb495a54b5813e06623c8c8370f2205baa59c6f30e2d52c627586a10d894e961e193a4a95f19dc3418c58a957036c06494aaa95b03fc16f54ab85be524a412d07304f9127e0508891104a127aa54c6470cfe100aa53c0491249529602c80b6a94730442ec8a3ea943075c1dd549f86de0e4aa4ec2bf0515526e07c80b6a0ef41dc38d5499906a148aa4bd2ad252552561b48390a927135c27186c4a923027c148548f8d32394a7f7c5e91fde4a2aa46c57f1931522e2f49362a91340c4816843b2051521e8508638a90b0aec36254839102210482d54818e1619ca529c17314a551fe37d85ef22a151f60e98a44a8f703641c35267a4ce183aa3cc5e9192151de02489aaa8eb01244b4547383ae51c61b7942e9cdb39b41cc52738b2249cc38d546f806241aaa36c3ef19ed51ae2898036a337466c38a54698dfa0dbc39f54678d9a1c52939c5df110220c493954658e0e15c2a31c83510bd50b6a1688a4a8c31b8436d8570a8bf0f24290545d83ae0662942c58f250a514aa2dc7291a0151661218650a8af179c2f48c7ca8ab161c2cd8c42a8a7140c9c050cb8a064e0437890caa8a314742a7843b0c19513e28a86e6a19f140c8679262a89b419c8b450cfa19e1472a25c515028e4a72a24c5e72829511e0798774a5f34be46a25445a19a2132a21c129220d432e8658716a883164429142d785ae0a42a1fd0b90e351d863b08714a87b17a4307543b86da2ffaa1cc5e90afe0db40eb916913ce3d82a1bc0d3006d50d603084bea8670fc425f543183ae50be937906084370ff410d8646a85b220c8b8542b85b23e12a13c3fd097d508642a92ae919b0124466499580922652a0fc1d7032550662c785910afe3142a08d1890e7d4e7e7218e950c0e3a6240ec4cf10394e262ec9388a69b167c9cf52c98dfa4b22899c1b922651efe0dc87be9ad303bc6b4477181ca1dc27bed34d1ef94eb604793aca7ff03cc167431b81da0c6a449c0ed112540261b09008a75315f49ff4ccf808a333a9a0c5c926814c860dd93a8a5ff00fc97f530789a64c1a905c0e724153fb60218feca553141c95445bf8b8e16fa12ac29f04a9223e077888e910b0a8444246118b8e18420f9c1f32641411e0309046a7fb071c7bf48b5808622d267bc5df19ed26a63a489a8a60703ac98153e786de438a945c5cf2515494e08c9252a50f1724943522d81f648b2438c0e110e14f260e381209d2f196c74b51fb80ae47ea83dc2b120f54f1e2e385d1135d4b3e32692cea7470ad406e525d89ca156c92e427ba0e609ea9d0c5a30a6d4e5e101869b25754e56155823ea6430c7c11e530983d208f2980d24724854bf607592cea5c31b9419e52cf9d9e4f1a95ec4e9251307342fd525783ca4e8a924d2bd06ba0d8451f4efd86ba0d845204e819d024c8477e520d8e1e1c34219510387ae0f54563505381ea495a823c2810c8a406e0f5821ea01317348814ff18c5600da722c6f11c893e7e1da92029f0b1d243624f718cbe4ed2090c12120d522de7b88247116d3dfe27085fa9e2b04648914ed18c5a121c3474e978db61b8488482ab04753a4602d80b48fff111c24c8047098a0eac2c493bf100e1ffc2c983da9d1703ec9e54e6b811602240648021085d395e34c86369ca71bcc30c93970e2d33b630c9395109d33ae34c907889e319349d042cb8186006492480b480f30584757404980e201bc02482cb00f2336c038843901aa030c22184f109fa3ab2278c43f088613c40388ead00e212bc75444f1a3fe110c0388eac80f301e40b0804908720354061807100de13c427e8e5689e301e4024807100de394c65680430596122c45a87690ff613c467691ff095e12946738ceb0756132c2404e5380de01240388e531caf13c46764e538872035406184b309f935a60c88e569a231914684c2ef060d1e0e2ed853c809301e40ab80491cd601e46b481550e5210e42d981250872035406187290b6a143429e85db09fa394a024c07902aa39ac6b4807900921e0a679c675080d1eae2e485030a391e0e394843900de055c68585b50a5e47fa25ac4ff0af5012603c81550091082e0f093e680930b2c2628443087239ac03c81051ad20494039806f19e633ec6588729096a48c42d985b519fe146414b8049091612ac94f8d09075e1a1439c86490d662074688404980de01cc67d80c30052006420280b9016e18c43228263030e33e402481e10486082c3d587830255) (q (ReplayFast.packedGroup 6 0x5732b11cb8b0b222e52ab7d56f1cf9587e84396092c3d588638696030dcd57deae895f6ac3f04b4181561d86da2da2b0dc5e917e958061da93b6abab0ed4b0451ad86da547c3f18356952f58048d68a96a7a756e49474d19abaa34649e98f6eac330b0c13b56178b362f3a7ebcfeb1f1a09947eb5615984a0db45f65613867a584608e86e6ac1f2bd43d58ae8ac1b1afc840560b8e1e513aadcc6950d5a098298dc12d006d36feadc805b012e19146df92a109564c6c06195faa09f220444387e5102a41345898b1f1632413c58a560985e20bcc01b55fb87d657ea963c6f10e360da4963560385ea580a450c05b1141581e06c8430ac0b15942ac86e69b7f1904adc928f0d2a1acc35690811b7d3b8e771954aabd7179c5af4dbf84c200d402d8dbeabab57acaea560385ee00daadcc2192b7158061b78375154d57fe02488e8abfb0ae411d55fb826a57baafcc1db2beb1744afa55f797960dd45c355f589de1852af9c5e91929552e2c9954aabe30db41ae874123120d5aaf7d383060e0bc401b55b980b656e4310928f0d224a841db825d27624e0c85155eda2d23252af5c2490486348a4b4c13506112516024947712d22514af4c36d06ba4d326dfcdbf0e71579e2cf8ab4ab5356acad455e58e1e145417b86e6ab7319f4adc55e18a0e17bc87f55df8e7e577c39e501faa4a407aadcd5b90d661adc39c95e52bc1104695e85fb0bea072c20855e5850a0684af1c309060e0bbc1a555e184320a42aefd46906da179c5b847438e864bec2f38ca0a6b702cc9ad55dd8dca0ce2a08c36d06ba50441ab4b6f86da2dbaa8cd519181e163c61255198b225462ae7d4692b9e576e37c8bbaab9f51a4ae7873ea03f572c80f556faade3b7aaecd0031fbe0e3c7a5502f86da40baab7c1571aa14e7e621956f273d310e2c98c42abaf17a42f38aeaabab3e749e98d34aba72f041ba8b7caba30dbcae7c36d16ed57365f68bfb17c6435c5eb55cb8bce30caae3d5252b8d57265da8ba11752435c5ca55c7a85a407aae2c7dd1149045608a81170dcd565e3789596ab87177c25e55c1a0d6068aadfd55b091156f617195bb845242daadcc2190d6e0a2a80fcc1b1866309486b8c0e9fc3046c2bb4fd3a00a405c80f8faf1e2e3f4c7f0806d098a03ccadbc1e50f7d56d65e290cb178156ce2e5947eab630db48e655af8432191aa16d42d27e956b6ad785972b5956be60e858b180956a6ad48c24ab571664ad54c7d8b3231f2ad6c583180d56ae2c68c1c98fb163463e55a98b0630b2771c5990b422cd2770c58d0b422cda673cee319ce110c77055a78aee48cc2b855a5980e05045bc55a380922432ad0c6f91935567e06380c5070d56761da8432ab231a0c1a5556d826a55b27ccc5ef1f3143062818501184d3e6628390c09f1f0f5cac84dfd9bfa3e3a707cffb1c1e09b47cc559b8cee4c2aa9dd53b10e956661a58300ab2f1bec37e8bb0ab2b4f7c39f5593ab2617242e58c66ab2732242ea8c74ab230f54620558f8a06141c641558d8bba14e2ac5c749218a0e9a7f8c70b0dce18a63148ff0a3cb0fb48f2558987ce14f2ac3c061080a561601a821ea2d745ac2a855838dae16f2ac0d52d232d55fe07887748ec31bc43b05077a0ee18e2abec5cf15c555ee8b4934711494dde9bb887eaaf314f41e4863eaa630d8ca9852698b0e49a294bc5a3252d53ee28394faaaef01848f955758f8e1fcaab9c5130c52536a8b7c5cf0bce4cbc8b790e2a1d343a44175463a8c61eaaab8c7fb0ed14cb6996871aaadf076c68681571d5d53ee381814129f555b61a58302a34f0d8c8d392f0a9f71794a7d556b8a0e53eea7d85bcaad30dbc1c852e98df6141c2f792e90e81559e2d29296a1e343c43a055658c3221da1c6d169071a183aab1c5c70b124c3c82d556180ba477aaafc6cf20e1557686a87aaaab7177c95c552b86c654aa9f2d3e50c1d533e2e794cea3cf179c8f3550b8bce542aaacc5cf0b8e3212aabc5932a5155561148650aaa704d40d554fba9f61542a94d5352a5155463c687f4a9fb141c2f294fd232d553e092857d0a3d55362ba857709ca17ea867c171219d310e2ce858918854e6e9cd8522aa97167462552698dea49a2a2fc5c90a060c1c323812528bd552606c84fcaa8f144c8434e858dda164c7425545a9f6416aaa1c513084a0f1a9afd35f105d52de1b181db296e1cd2aa0c5130dcd54fe0ed918caa7b0d1487e553ba19a16f2a9cc1db26c554de098821d060d435e1e884ef0b1e435c3d55535908620cc3d550c38a0e179486155338df2313aa98c2c327c5470642a91c0aa5f221c4318650aa5b05c40d2552b83b60e62a92c5cf2a4954a62819070aa4f007c01a8402aa4b17442e38c60aa47187c96b532f8a064cbaa90c6f70de62e9aa13c5df015e509aa8fc2c3072154662cd8c04a8ab110c5695419a8325154a8c551d8b9e5102867c5c9219d546e2e38c88a7f73b4c9fd8d44aa33320c2c28c4aaa2f16cc29b5515819217daa89d5132066182c7ac55138c0a180c7aa55119eae40c43039034aa1f1c5437b86f516fd543685180cb0bf5542e2f48c26a7c34f8439f55098bde4fd2a83c50d0b4a14daa82c5e90b0e3912a81c1710b81540642a87f307313fbe2bf8feea9ff17a488254fd908620ec86154658a1a5192a7dc83b1085507e2e9941ea9f3) (ReplayFast.packedGroup 6 0x1f9445590392b9e383e12990fe9bbf410481448459f964dc47ba483d8b9e4a123bdd46f04c10e3e323805f1bbd0cb67be8fcd1bb609b47bb425f8cea097a193c09d2b8d097e8b0871b110220c43a187390c4247e413491ff0d661a44947809b13621dec9c284bf284e3b441e486452a3e58242da8307060204b49c780370696097c19393fd034d0c9e18381250e362204418951f251e11f43108691013620f428b86e7064e0cb41c78e0d2a3a515a1c7c38f108920f62b98149020203723bdc6210e861ce43598691251e458438d91f904d220f410a90bf04c2031c06b80db0ef616ae2da84890b5600cc811906b267920f64d882530c8e377c1e4801f00be54dc85f830903521b9436f817127fa426c2b8883d1bcf3834707873b1f1a3fac1368df8907b2224827883c9bbf4f4ca544dcb9b963f3c6f3826b1f01372e6e5826504da377a6e5cdcb04ce3de27fcc253209938367cb8e0d04da3fe2af3c36f06da2bf2ae8c36d06a920f65938b23165220f42e78b26ab9b136c2fe55b5a51e1ad425d55a18b9e1852a8fc99500921eac4cd50438182033416f5041a0821cec82154f581b656829d3c2a9055e1a428fcc7432461435e1548260a0d308a4618501f80aa02223a1d1f9042a57448b085df0bba1cdc31095e70cea4e1c24483c32c561a843a194192a324acc834954a8e871a842ef848900520f0c04e847d0bbe17742e295b5203e435c3a194f506da0bbca8595cc8e870d8c3a188a3115621043fc951f274d56d638d887f20ce2204420821d0bbe17742e286f12b6a4734aef836905de16d4aec86e701120bfc1968078ac571b1434884fd018e0982adac6e92b6a21141af94210d3a3054a298c10a3f3177413491f8ac530d2c8015627818a5522b12c369239958660e1814cac2f3f646f4826d1f05583e17995c0a25f035c89755d1a2c2177cae495d0a5cb47f497255eb82b63b4aae8c6210c8e1adc9478691076e0aa424495a181920b7a8b0d16124171d2492551a9808e482a8b0c2692b4257443a481a7035645848d44e719a8a39c40ab8ed2abcf1aaca49928eaba3177cad0874904d257241d383a505fe0d0c0d181c50712031c06d82bb2ba1576e9298078aba313f436255c9a5ea3fd63108fc58d6e1a426b1cfc51ac6091c7fa55a18e92568439c55c7876e00daad0c269059647e2ac5c5912c2d4f4e1db8646a3f3177c3108e930c8e0edc85a94a9091204c48fc4e939d264a3a8fcc0d92b813a4e31095b91c47007c01a94a880f301e47218cd502b6388a165c2d9052109a6134874924960b2a733c2bb07110b2e1348e67043201643a487390e92025c2ef82cb0172031c06280c901ee562c8fc83a49ccf09a493d867504d20e2c02785df03420c1c18486e50dbe1b8c17882f305de07cc32385b500b64a8420193d3076a098c16c95a7283217d40a780791d263a342658e6680f33a6403c8cee9d3305540ab8d0c9d0f3d7c6ac81611d0d399e72c8e431cce3a4c74c806b052e06d407780950599435e5a48b5f16a257ac86b4dbf87861222134cdbf04d2177409a853d0a7e563e28685b2aa8f0cf419c81c90299542ea8592b2a9eb407ca9294f506de179cae4551586c65862a85d60b2a8d435e86b8b3ea7f71a848e6539f86c6547a9c8c74121c6576a7efcd451fbe091c7d651ad818a545287fc6a10d2116de3f288770b6e0d52837c6fb2b413f4e28b811706053eee15b823a928b1394218427d839a17ec13bc0db070909a613489451b7e19d404b809f0c42191c0fe8059270e11f44d893910bbe121410a90810d661afc3488253263e098485f80d301ae582484385fb04ee546413e95cb181e30cc5e58c39184a3eec281945306ea210c5c3883b289643fc616427d825a45c4ada888111121f1c3f28841108a0d7c13e872f2a5a0d7c7e983590dae17045c08c09183e512c41e8c26908b2c9c8658b2a8f930d741b6839284ef04b404f906f034a1b9c0b881190dde4e7c8d68bfb16422fb455a836324c60b0c42287c904ed46b61ae95f1209a57ac3f491ad108e4e9e574945315e94e7e027809f22e222043e387e5209a4e7c1b182770586579c1c7539f9636432c58b438f8b6a3f441c7873b2c494e4605c80c909114e1e310928f0d2a07acadc52b385de4e427e9c35f22c93f466a88f5702b63b7a19fc33f066d09a64a282691eb3188c01a848727a509a613494190a26546401a89450042188c33a92b30172031c06280c923fa09842fd94190afa1a4490786a113624e1c83495d12a2516ae2fd93fd0396069417f85b527f50e3e7b59035071e3fe2134cdbf04d2177c24391ff096d09a601a8945004236fc3118647006619d402792b30172031c06280c901ee47f4130823b20d617ec348920f0d421acc39c81a104d205342d5950b2b8d16ae2d5939e84d30f0c4d8847d04d2407cae395b5070639fc2da93869cff179c5c042699362549413493a70dde1c3caef9069114622acae888310ff232a4af583632a3e2ba45698adf07a2583a654cd531eb2058473f426985f20bbc7e990692bd6573cae88363114632a47e88fd904d22152834c6f122e241a4aef52cda59a34024a2d627015a025cac786e30c4a0864183812d128a00daac7cdbf2b5d408e80190210e76408aa64d58f29923222b13cdbf0c4656bab12cf6d1ff60e3c8e655cdac36))) (q (ReplayFast.packedGroup 6 0x1b7c18043118bb60fe418892909d5f3abc3948ea4adaf174c46356d58b8e174c51954e78ba6539ab69c4e309115b4614780f7016d56561b695950f915b3e98f8e970d215b361b385d310a95b2e32983132d931d7c43456c7852e08ba055c0ab05215b1640287fcad87186499b56c18dee49ba88ec0f322395afe3868340ad7b189c34856bb8bb62712aaac7012aa952761ae836b20720e44129949c815302a414856b986d60d748444fe19fc2569ab5bc55b213d4eae15b93aaa55b0ce419e81c92c264e4c0a64f91a55a49f268fcd1f088a3e428fbc01f23ed5ad602b80baad6745ec88b96b185e20c029fbd3f7006d5abe1ba86f7266358bc9989170ac5f08a4b1756ab80ce5aaab56c0eb01de03cc68556ab80d201b46744f3d81da03a479e53b98bce4fd28b5c6fb22d61d021eec3ad09024ee41ee56a580be14dab4ec37505c60d4a6f3c6271bcd5a6eb52969b2d3908263d787a904115aa62ee853ca74314349d056a78d521fb2b52c1912d39577636e95dc970b2f241ba8b84a59f134c96756a381c20202b50c1b301e21dfaaafc4d908694df62f39067219a557c39e4ef78bb614fa6ded46927be4df26d5cdab031e06246de4dab9b56064477b4e2d9c5a3612718cd8b1c62062c721569f9c56062c71d4e2d9c7a062c716569d9b7206246d3569b831e3bcab1fc2ff074d57ae1238ebea7f34fe40b395ea99c333840b3815b1d913386b4d8ce099bb33740b3963ead37057469d4cdd9a42057466e5699805e1012b4bd31304c15a5627093aead2706cc3b05691875e16e42414cbf82ba32fab47c1f123a13e7e32d86e69d3f06cc74f445588aa3e7ab46c01d2d194cf617183549c2f072c0a84cc79c2e4cf46634da5812602446d2511d853644749ff568d80661012b45c1551afd200e4018772a49b03f4926568983b6291aa89c5e714a111ae0e5846aaa23544ca88568783e20ac411c5685822245d40a55683818e4252b40d645047e047406b814aac330464b0c567f99161644651567d89be0ef421b567ba3be59e6177834300ba0c0ab3bc00f002a225ab3ac5e903b6074c520567389aa132430656718222053ab37c2b9047d59b60e48150a35703ac8d58080acd7130c27956698ba64d8aabdc5872af5599e2eb81290a454cb628085812659599609a90fc90cf219c3a047918f22148ab31c4e10911527e1b2949eacc31b9436f8574acbf164c5a8565d8bb612fa355d4930d561a3ab2dc6ab0d21596628a8576acaf0d0c87e565586c22152b29c6e906c21764a105651868648f2b27c2d92c9b1d241d253498dd217641b29348ac97018419350d1a1a216f297ec29725f9431e37e90c721c5592607984f2802f0eb40268016ac8f066c0bf477980ce1de2b22d1090479237604d809705122372b21c4cb075e106a0fcc26103f21a3a8f7c1bf23dd385e0b0815b1c2d59063108690ac7f056c75c53ef81d602021d9c07127de0ecc0ab81611d6158f637d90c722d158ee8928234ac734f7c3e45637899207743ba53cd8ba2215276aced5279a351a803d0070c9a3ffab1ac47d0d1d58ce0b99196821b0434082851eac631864675562f85c60c524dfc5e90bce26fab16c7e506a542868508e56ac57173c2c89266ac3f01cc03886e30db60cf2b05cd230c9a3502afdc0eb01d20e5aaf9c2e306d60c52ae7c70d279d571e1a18336ab871aec148541f86ca507a6b4c0431ad14c462e39310a7ff0a6c9ff54cd8166570a8f2c5db23c9333e2e794cc81cb03946674fed81c63fb21bdc1b306f5532e37594ca93cf18344f38740ab6b05c409a81a4aa83172c3eb50b580be42d409c553780a2021a774cf651abe056c774440380be100aa9ac2f30605547e0fe863ea4df49bc38b54bf83ae174c307546f8bce438a16bc0a905ad5156348907b0ce5513e04b809d097950de0a394278aee25142ba5403828e0cf29fbd6032c154f4e04c809703454e162e494bea6e30334a1b533d82c20554670506f8dc61b6c19d46718de241ba1c7c6710dcd09a626b84fc84bf09a412f838f04325834148438f84d2097c10c8291071e48c28b0c3ff2bf50e3e134825f0432408c14891610bba1adc320928f071e578a942d27f038a069a8fcc5e72be5426e7d182451a79413e36092f89c471894711504184523062811c6210c8d3fe638795409f9f0874b0f4f75aa6a514a2d5c1ab034e04b42d5474385de4b6212fcf7504be552c12f874322c209a4a8c917111021f94310958b06da473435081a70d2205c47fc4fcd8d5a4e9c3624f7da7e634049fb8cc89ef301fc2284f7784a605c41ab425f84be3dd63a1813504d206aa7acc3eb0a1e14f2749d0670d8e1d026f3c6a90d211b463688740907b1c2ca2745ab813200da12fc25f28ee1d0c13486210e7219d441e864723fe1acc10e8215270e12fc3488261217e031c06b80db010e16aa41ec74322c209a47ba8de71eb256d41fe873922c211f404e89b1094658242da86210d7e1acc3228691060e4c7c092938f1d263ddc7bc8ae915a620f457a4f798586500c7d04f779a423e047b98f931f2a091ca2a4e93984a303c41e8c329bcf379c20183b7270e3a4a6f3d2310e72087402f95371d260c240d482ef0d664ff484d83811bcd3dd63108b3115262cfc7ba82ef0b6a54dc0ed807f011234327bacb6516422c3cade87db0ebe) (q (ReplayFast.packedGroup 6 0x6e46b981192f0241aa698c4d30c9a1072439c24727dd1d4e6c18d8507561314036809d08725e6cbc084e10d6e363c6ba875300de03ecbb391c323920ab46bc8d7b1b0219340d98d312ec51d4e35b8d8f1aea36146c1843909d632ac23d82a10c921934b678d7885430eac262806d083a056c4078d7f1ae2157cbba8e172c3235e41928d73054a360404896a084cb35d423c82652eb50206bb584432f36134c03682a1012602fc40b877f21521d8c40788730ea619346bc931d272a35dc185803f01025d846b8854d2e0247ba3a9c0930542134c439806d2f361df4892877f101e110cbc087532efa10846b885412ec235e4b82815090e701b4bcd877d224a1dfc40784432f021924439977d084200546b8854102a20c2c11a9756aebf0a8412b42659aea47746c384e1013a5e041328d7d01f6470c35b8d790c9a363a132c64904ca45746bb82431af2022c04480c72ee509966ba975f2f425a3c3248d7523ba361c262979b00da09946bd868b1b1e193498f8d7884cb024c1329152af4703f404554bb9aea03bcbaf94bb2f4345746bb579f82ba362abcec6b71b1d5e6e0788d74af3348dc6c157978082360abc3c43b24395e06bc08d892f0e35c46ba81cb2eb55e560ae8d74af035e046558477018a022abc0d7812f271ad46c757918d8235f2bc7d7891ae95e360778d74ae8f5d1c6c0578b8cce08eabc4c15b1ae15e1e09e8d75018a057404584791b155e166c5978382ce35d2bc0cd7502b635c40e48d8103965caabbfc4d309aa13242678d851b1a36246c3845b2d6d5df62a68420aef71b046c45779a12a32aabbbc4e7086d1e2e416878aaeeb131415580ed08865de4bbb803f2ee95de603687630ece201420e8649263e08ec11f8d7b00620cc46c09763035a06e48358d72aeef110c07684c500da0aacba696191ae60244bb086490cc210746c7914d2eee0cc46c082a703722022bbbc2390062053abb0c2ab263a08fcbb08d76aeeb35dc6bf8329222d120626183ad09015d666ba84792eb15dce00f823aae7f5cac6c7572f8e763602158cd8f099203cc324829301b61504214972f1ae201a40de87891af20ac46bd973f26191e260de8069061e002c40491430f62004411a400b801600343c4572f88565cbabb8c11b2c2104f609e8caaaedf056cbb6c14b1ae15dae0da8d74ae6311746c4445fae62117abb4c4650cce4b54218576780de03ec06e576583660a6440b576381260a7c4045761848a5d5e6bf83291af14b6e1dc92daa3bb5d5c8ee575f835a06c40d78d711ae6157c08c814ca3bb03c403684c3012a5d7c6be968f23ba20240da81b1035e36346b88d730232182c8cf8d8aaebf3a2cbac575d839605328eed1dd2eb7181c6c651dda29a590c2a091dd036206bc6b896191ae54776078914d23ba5d663058d8aa3bb130c04a847922ba35dca5d8d85223e022c6c180c5019210ec8ee9642a9774b4c324866729755a3e1498295052e0a6c6bd8d792d1e363ababc43b1b06015421c8088aeab13a4ba9cd8d2ea3181c6ba574f873635fa0a9c1531ae15d360768080ae970ca46bf47c585421f12ba4c2a905be1b941408306ae8f0c8c6bf54238126508aba2c243048e35dc6559149ae8645246c45743ae7a32ac8ae97419b16182c6ba573f90961a9ab9ec0f3054a091cb9dc443259d5ce62518d82a253000c0069128ae6f134c3268093054a01ac20e880d229a4494442830b2e6e5cd4404573781d235d2b9ad2532e6735cc0d78d74a45b5bac2328d85211e360c07d8093054a01ac32684d3075635d46bf922d1b02022c21c8477083a34546c4573180424242b97c42f2e5b15acb95c73b1b194ce632683ab09a6108a32ec65d26715ca622c8f70a07f5ca46ac8443207d5ca621d843f1ac9552e2cf954aae4f0c0487e972580ba04e2b4dc5911841389eb4d8e26ae470db45565721a87630dab8fcc2106da2fa2b8ed71b17060dd45e3571b86de0db45b94b85970a0dbc1b68b74ae3315842ab86e6ae2f579c57f837516215c567a58eb59a02057c7524d978c32194a6c9c15f02ca059c709426b9b2609ac1328d969b27364c1338eb4acbf167cb2f57138ade1b9ab88d60325355c3e3878574ae1b177c25b4ecd9d9a34fa8e7c0ed239e59aab85c02108615c1eb8384f2ae131234b35970790522064240570586162212b35c48d2cd55c0e98f931d051d5c06009841aadff4e54b438de6adfb3ca475d815b1a455bee0e38180a507140c94185baadf3076c0e989f0adef08ec1a056f581fa54dab79d6f314c6165c52756f38b16160c526561d86de5872b78c36506ba28aaa99c6fb2a655bbe34c8b329cdb076c736860eaddb0d8c1b28a0693a7274c3d556eb81f6022ab4ac4a92d295ba600f8035080d5b9e2f3899aadcb175c2ec8c64a1931434a6d4e818a02160428f4e31a0c2432481c45ab9d0238c2011c023012e00bc00d802d0b8a174c2d585c711a90fe62ed83f9289d5b8e39a96e18ff21f22724c26b04ce39229d9c09d01364ecaa80cf4102b63b2a48fc36d123d4d9e26593669c5b033406583849adf025c04d828c9a2f141c2de4cb783ae540265acd6f1c5932ce65a8d171966099465b4d1784ce09ac68b56df812e026c196491f86de247ab6ec09d01361a52b6dc533080d34c68a6841c9a2b203cb504cb5996a34541368d30adb3) (ReplayFast.packedGroup 6 0x5c0ca7a4897a63a59449ca487ba21208ea3a9c08725aa5c2a132c29b1011002e0058d8f04ca36142328f7100420222132c00b1b1e1d4c6be968f22b63624bcd8d75226a35c40d88069098a05746c58479203e45746c18d77087621ec404914d04ca42c243dc09311d635ec121970080171d4c6be8d75226a35c4005979f1b0a456c6c488971af25d1443d400ba2b6362426486a10ea635f4b47979b1aea44d46b881b108ca35fc8e38d7923a2024c04a80911af6361c6b9909f13621504324800b0f1236041859260a3a311948ad8d8909921d4c6be91351ae247446c697952976362a8e8d15b2ea236228e3c4650cce5da496a81f32eae0f0421a8ff904791d4eb75908f22b636246ba84651b0a181c8ee8d8d0ea6361a89ad13522b636228d9c1032ecd452602a9208a26b35d40819741233e5d6a858c4c5087646ca44bc479098a3a2c0458089112e35f4063801f101a0a6c11d884b1c2f1924353487b9b0a0a6c262887b1af25d0c3268d77242e4ef243dc47910f61f448a68897898a022c88f8089018e360c00f843b075608ec324841c90f735d49ff888f071636046bf832324091f566c280c91af25d546c7973d19565d6404547d3a72a35d46bf868786525e22159c29702065e043b387b105664bac185814a886f091c14b978d00ce19248948437102d19ae22e89b124860f043474669888a112c6c285f91b0515b615c86612731159e1da9728863f0c7c6bf4335836235d2081c1031ae2007419a8cab1aea05748588d8a89e31934ba284dda4be59dc21144378992197c6c744139b024b7c6bd433582065e3a159c24710e6001411642398ab64baa08cc4e509ce5cfa081c335020600cc08c811b023a35cc04882390ada0acc6c782af05760ad415c8d7d1b0235ec6bc978d06a201ac8e884131b0a1f4c6c686871b0e4c8426691348827007411c80c70566363c15c8d79055e35f426e82b51af610dc0f28335045e4254655806b2f1a15b408c8d73012213c43b28777099613142098d871b1221cc846979689e308e41598d8f0576046415a8d731b0235ec1a882b90cd113761239778886f08e41598d8f057235e408c8d730576360415a8d7b06a2079419a84dd0f5d0ace2b68239023235cc048811d02360cd41598d7d055619ac21b84f1214a3612278cd7900d6134c3bb979b2ef510de33587af04720acc6be82ab1af201ac08c8d73055235ec0f2856d01220cd4ba38777086e3614278922d00f632aa21bc239056635f408c82ad1b02046c06d8033086e159cb95466b823235cc11c82b31afa0ab46c082a91af60d4415586699af2079419a84dda27a0962159c2b31af235fc08d811d00620ca4335823c856708e4063801d0566091cba28cab10f63612159d78d0ada08e406d81191ae6024419a803309ba363426a86691956225c6c282b30c92119421842b39aea01acbc6877d0faa508c6bd82b3111e360244bd78d0c9a082c8a48d768cd315b403581191ae6024419a8809229a1df489297810cd2361432684f10f6a005418584230a820542334c56d023235cc04883350472036c08e811b006615bc21c88948adf471c3bc864900825e6226ec03309ba13242698d891b0a15acb8244dd80d65e342b68239023235cc048811d02360cd4019877d0faa449426e8d81111e35d226ec0db056635ec0f284f109ba36122b6c1192e6513762b590a5086d08e611c8d812f020e241928d7e847308e46bc806b023235cc04883350372225c26e856d0982139c27484e30efe36146c68d87103e5a422b6c897023a046c32e8033112e15bc26e81191ae608e46bc811b023a385c03597810ada1b9c34491d88adf225c26e81191ae6024419a81b9047235e403580330236047470b877f103e19a43cb81031b1a47ac6c385b926420d446bd86890dce120c1d78d850ade5dda8f5cd7300d61a2c8ecd5b71af5385e70b8d8d09a213346c28d870d0f5ddc34397129c2f5e043e98d851c2e132c6c34e178d0e1b9c2b6c56d0bf91f4e2b597768cd3225c26e81191ae606e411c8d7900d6024408e811b066a00cc05f8e171b1a1f4c26284c31b0a361c2b586692cf91f4e019811b023a225c08c8d730372024419a82391af201ac26e80bf00560094bc084c101ba385c6c687d31b12476407e8d751afa47ac6554e17898e13446c286692e624ed226ec02500565e0406f979b01ba13746c44897804a00acbc08d8f112e037cbcd80dd1b12136cb9548979b1e04646b981b9047235e40358091066a4744ba38809229a385c2a0972d1b0a193499c93070846360c21c8015112e407c03f8caa9c2f5cacba380332472361470b82391af2193403581191ae6024419a81b90efa44941859257046a1ed46bd81e12e8a35dc97a8d7cae8f046c08c84d509a6133c6c68d851b0e159cb3e51d1af024744385870d02a1474608e811b0c4e1b9a11cd74b047119aebc081510e163e7a11cc03104710cd619a8293006208e419a866b1b1e0a9cba3466b866a0a4c01891d0871f19ac1c7568b82ce362a19acd79053a35ec14b8d7d054636041528d8f05265e041c4838505ee35d41cd86892c260cd4b458d70aeeb1a24373577383825cd41928d80aecf5e040a65761829a35c2babc1f503e21a42b82c45d240553ce17a94e529e55c066bc8661263d5b3e26482a710114fbe6c081bd1ae2))))) (q (q (q (ReplayFast.packedGroup 6 0x9cbc082b3023210c496f80dd085e360415a82b08233002c6558067004e5e341508d79052e054c6c284df1b0e091c2728d8d260a1f34167838b04b235ecbc0811924fe360208cc1530232361212cc2331b1202f40a98d85004e0a846bc8297001632ac123978d00ce5e0404981e528464c3440486490f861d9c16f8d83076a0acc9da84311b1e036c88e825907160db48ed8d808567002c6558027054235e412382331b121d9c16f8d8302a6361421c845705650b7e02084492e9908ce35a832102a6361416f86492abe08cc19a976b1b190cd62b5900c85bf363c0a98d8509b25e0403a823327de4b7c6bd82a11af202f40138297001632ac12392170f5908ce1198d87012a054c6c284d9017a01d401382a11af20a5c0058cab048e5e34bc0833528460b7c2094335804e0a846bc82972f1a08cc6c38095001632ac05e81531b0a1364123856f06421924aaf86691b16158cbc742df817a009c1508d79052e002c65582472f1a040cbc087b506160b7a190c153098108ce0a98d850466054c6c2864908ba0cd46c081531b0a427c05e80272f1a0a846bc82970a821e246b88569077a136444a81032f02052c1908d7e866b054c6c284d900ea5e0496f845d1bce26c2119c45d136102f60058cab04664bac0a98d8500ea5e04bbf8d8f017a363426384cd1b12361c22d91450d5e26c205ed77f1b1e054c6c2925d0ab6360c05e8d8908b6197c97b40bd801632ac02080bd02a6361401382a11af2091c26184492e9a361c3b184372cf908ce0a98d8502065e040a6856b1b1a131c26a97931b11054e081978102a602f4267415382065e040a9830b2eda0cd426d415382a636240058cab004e0a846bc8297048e13c435a8d8f242e08ca26dc1032f02133e267921909b513c6326979289b713c426584d11b0e136c6c644f182a6362401382a11af20a5cbc684f12f25136e0a98d8909b6002c655856d087210fcb9c84fc8adb054c6c48027054235e414b800b1956091cbc692cf2f25133e0a98d892f26009c1508d791ae2054c6c482972f1a5e0426984f10a821534ae68d8c82a7103401382a11af20a5c0058cab048e5e34bc0973d0faa110c2628d8f02a635ec04d82b501ba01c46b88335115a05d603388090ef247c43d88005028208b20a9c2a11af2002c6558027052e1314221973d1b1e10343ea810303ca054c6c082bb099e0cd46b89235013202746b98d8703760ebc6c6919f05661f0440d825902ea120a267c2a11af2079404984c5001632ac2218027052e091cbc6806702065e0440491f10f62150411681412ec1054e1508d7903ca024c262800b1956110c0138297048e5e3403381032f02133c40491f10f6215040a9822c899f13140058cab0886009c1508d79052e091c0819781037a35c4267822d0f6e44dc3b18873000e05342a09244899f06f434b44c188ba3612157c2f925b50a860058cab02065e043434027801632ac6be8027054235e433387d285435e446c48d7d004e01d4bc084c1054213242618d8f1b0e0abc04e80dc854335f4150979c863f360416fc30f2ed90a866be84cf054235ec14e97911b125e6c0058cab00ce0c7c1508d7b03ca35fc6be84cf017a4fbc156839b0d6e0b7c6c782630f8913061508d7b053a002c6558d7f2f223624bcd8d7d004e133c03384c109ca139c6c68d8f063e5dcc0df8d70863f024c9a942a1af2236246be802700ea5e048e484e52ea502060208449239d009e360831f1b0a133c0058cab2f023624bcd8443098a009c6c391b9229a20ac0408d7b0136470c6bc86b709e6363c97682a523a2411c1228d7681033614267800b195636240138d872372203489282a10ada35e414e92570102224c34bc30b2e6a35c22b6c253004e0c7cbc0856c8543094c0138d871b0a362418f9781054235e42b6ce970ada1a5a150c4cf001632ac8dc8807227a079414e88930d6e363c9f7975f055a468a0a9c30b061e054a040c4c5001632acbcd80671afe0e6c6c093ef061e5d8c3d89256804f0c7cbc0809d238635e46c48d85099e002c65586b71b1e0a948e882451aee35fc04082d9218a0e6c013801900e2360410f8d71061e19d41a1893881031adc6c78d890d7e1ce40058cab054a47441228d77055235ec0408d8d0886133cb4a8d8307565cdc97582a11ae90aa615493d8863f3614267800b1956130491890b1238e1adc3608d8f1b1247746bc8e972e0644d433286790cea47ac6c384e11b1a02046bd9749063e1b9a8f5c00b1956110cbcd91b9229a20acb3584f31b06122c200852f2e81477613184c1001632ac15291d1048a35dc1408d7b23b307943e251d1801632acbcd973aa38f0b648585135ad0e445c14750b1899e1adc6c7800b19561b046c494f502065e048588d790d0f35fc6ba86872edd42c60058cab054a35fc1cd8d751b0206cc4498d8709c25caa44bc4432e99133ebbd90b10d6e363c44b8d790c9a361432491351362361c267809500ea0a940058cab00ce040cbc0979b238e0aa48e482df09ca0a046c68d77048a0784bb588090f6208b4185976f1ae9471e35b8d8f112e35e43268d850c9244d44d88692a2130eb4b8450b1912e35e432486b705aa363c3268d85226a5e0485884e5221144d60058cab08c25e12884cd8d2e9e5cba858c07501ba00bc21848978c925e041559399112e) (ReplayFast.packedGroup 6 0x5cca9d53078a064d142de81252a594c160e887c8a5db1754a5e46878dda1a1a975c6e928414b9e30c9554a5ab175c094932ca51b45fc3e45045a7ce4f7ca4f449f893e4112267c749099d4986a808d3c9daf3d3c76b815b1a91082612181e104da0114104525f8e1615da8f8c33f029541ce0da969284ff0d9c05085d920e609fa623c6eb0dda311a8e8c2192bc5457e34e96cc9d7f19fc12f4eb98126457a759c05f2db509ae759826b1b292cd630f94da966715dc08895a6863308a40a083188db348e436c470386760cf415b887a8db3474458086d9271e2a1c59a87290cee2cf41148703166e59c42c181411d7233bc75f8249272a3b22381c67d167619dc59e861916021c048e88a8704521b643948721271e0d2459a91f1121e243492f801f006200d478d84070e0608fc0fa80d701b6052c2188d750ae62c4cb8b84ff0bc60b8c4334703aab62ccc1eb8d271f7e059c381525f8cee1b64394872105f6243c486823d24be04b409880371b0a491cad3525fa3a21b645808a870cee2cf4114872906922c8c59a8a0703a21c0e2c98f308db30c0454386d9166e4e3c38386770dca1b8c17896451a32435c7e246d996022c4c171874523a22cd409291f10a021c0c18086df0e5615f433e867716762cf430c86d9106a147c92bc5c5257149160e28386a4730d1491e522d880a1c841dc521b869248628e8d1d1241314c495c51d1826a281c2e9874524122cec09291f1167248641a48b2323a24fa4b7752198602485e36f872aa41304bc09b890f121a49dc32383eb0a5a58243738721060147c63758b3b0dd219f459f51eb8dca143c2889087204614b418351dd8c32206a8edc5e7220947460eb8d7d1625473e177950aa393436c18a51c786ea2c828e1c2e310ed46e64329554a3671d1c1a49368a34713142794803808e0f6c40180a4a303185c36693590d2144f61b694dd0e361d8444586012dc144d61b69168a2534314b2651258cde1a5288ec2ef0dcd440e2e894eca163056c0ae8cba8d771aec39c44ed8b3613b42f590baa08f1984b3746ff8dfe4c5c329500da01a28141ae8a02a01b0d8c1af8a289d870d9c1b08b209d2f01d4aea440b8dda102a6c7cd8f1d2e2b6a759c09f04d63acc1368ec29e4f027c13388449e3b491c2174f1b803e00c409c4e97a632363c1e88ace9ce304c409686289c33017c9094d8fa2064c626c6c4d10a9a108a6c5c4d70911226e22e920089271234249889a9b1313349734897912e1314a0d4d87812a4d9a6c2c11728d5360eb1796c92aa936063a2910a9aff49dcad74d7d86c24a348044d7b80ae526a6bcc057016d35de9238432886f10dc95b83069aeb58243734d7396de2dfa6b8c5e727c9338e34e869916b5332630794450b751f8e2e385e7261e16f21cac36b20721f8c1ca4cab806a098415a8ed0927324e46558cff048a3c9a655c249048633ea49ccf1d19f2091c78d48ad8062007410f489380a60222415c36126492096356921a903f5824183481b87ae395a3eac3fb0f051f4e39b84be8f6b59e4b2847ad82620c1a3cdc2ef06024a6c10b8147006d1e260e883930ff2176439a477983a24e723b7c6cf0bae4a023b3c71b02d21e3c44446af86ca0d7451946878bae1a1a34bc5d714a11a1e09492808c07167c30146698bca558a301c5890b26320a2b7c5e9192515b6738856d1c320594671456d82be056466444f18dba1b9419d44ddabfa1a4226dc0d70475133e16c83a0898335ac6b6873b1aa1127e81f84491abd0036039800c88ff4fe4b8a443787d60ffc29a95ee883f0d9c34e849e88270d9c34e80a10bb2209212bc1e5053a095a19ac37505c605042c68e38864343fc888431f86de4e7a167c3070792547a159c5dd2a2d0ac61b194ca8543085c09b830684cb00dc82f83e72d5109662e7951a847303e405a42338dc61b6c19c422d898e070440b40f781ee016405c91410bbe49ec8c041538226591a09ec0ef04c9046626380e7092216e40bd879b0f2e207c3b7847f000e0292081c7370355009e0e281a2801712143f64003800635c4005813c801f0c3c116400d83d24b6a001cd75001632acb45800d000635d407f8d892366157cbad4003a366000c6c285631b16002cbc18caa800735f40138d79052e002c6558247236615040018763100a44dc007810309e208bc00a841e8207002c080800c801f000c3b18d7d004e35e414b91b30a82002c6558443088a36246c584f10abe003c6c64003801632ac6be80271af246cc2a080031b1a157cbc24003852e002c655824709a25dac00680df001632ac03384dd09e236242218002804f040cbc0974b0295000e8f88003112d003e2688805001a037c0058cab00ce108c007976b102d0036006900d004e46ca05ec3b5085d009e00681531b0a002c65580271ae206fc11c8d8c804f08cc6c481531b0a158c2b58d8b0c063632006c2331b1202f40a98d8500ea009c1508d79052e002c65582472f1a040cbc082591af604646c1804108920b7c3bc8763012a003489b8d87045a137c18592df063d046612c8d7b013608cc6c480bd02a6361403a8027054235e414b800b1956091cbc680672f020ed408c8809012a361c26f92df01ba360415a82b30c920ac48948439213d0ace0a98d85012a361c26f9236823309646bd809b046636240a98d8500ea)) (q (ReplayFast.packedGroup 6 0x5bf47528eb511ca2494187942e924326544e1812528ee01242cc871b110220c49ed899a921b193488848e9826a4d94b5448e5809201cc038833706d24e743988363121a573c91e8219134e07f4a2889a2918f030c46389c32c3e01c40398d5d00de11fc4728533256616c2472c07100de3b32463c049124a00a406980d100e201bc458c38706de4982061d4130052034c0688683070e030c33b836f009201cc4d392bf11d1030e34194a6805351d40148679131100a606188e5116200a44a0923d2d5e2482061d4750cfe261c45881fd0186263c4b740c3818651d433f81fd130e186446388b10de600a406a80d100e201bc27b86c50e6e26044bb921f12f617f4737c5e91da926062c887151102216431d83c9096e260423e90ca818707f446388b10de600a406182a90d7e1ce4737896f0bb626044bb85910e2a220434888310dc645b68b693da9cdf51d433f89871162263e3799630918f22c4038802900e6231c1b4833712421a8437994750cfe23944c3822929661864a9748c7918e2484014961f00e201cc6ae86a111624acc4bd85872221231e18580d301a20e1c0148073257e2392458d4750d06263a0ecc2491a5900a601485e7130100a6a3a8683131e1bc446396d712f639bc2be87151112214c44088310b4625dc2e780491162035406880650ec23914b1590bd054e59cc0d981d90eea17ec2458977005200646b383b3024a0bfc29194a907ae261ab6bc0d501a215042f485fd255625dc09a85e90765231e463972f12f65b5ca3a8683131e1bc403a80711cde15f42d1871512ee22040e98129106258ac28f85e309fe4a741a5572fae5e1a0ca3a572f86965cbc1a2898eae5f5cbc4448853118e1634a7f572f868a41944c7572d8dea1bdc497572b86be0d8450a525180c2494215ac68f0d2a0ad4b4b572995fa0d9c50b57158bba14fab89d02d0c9a3ee2998c36b2661063eb89818f03163902b89c0030312370ab88c5e7193d5c2626f8dbead075a0c4494daf811e02546d752e982e64ba2b81c70f0aee36b43728ff8ad0707a433c9682ae031bac3768c8cadc31c4c30153f7a0be14f28a7c3ab229d3fe67fc93f6a29f01b4269914eadb7129439c47438a0e307a1e1c3c30e855b261b7836507755a0e029968293bb27744035683ad0608ea8bac11122ea053274fc62f04ba1a4274dce9b036e06c40de8ef49d373a6c0d781b91d4d3a6e74f8e9a9d633ac40b08cf0a2f31ba48bc475388ca5da433380350ea6031c11d40eba84649649274001852e03ac00091aaad4730fc63283d518ed5a6607092ceab5f56bc84b569586ce2c5aa23c4c9288d39267248002a477072491d912ead2706140d15691a25a068a14ac093052a20226eec093011e3772b47c1d12b2952662ea83d72932206ab45c59f0b3a3142748c4bb1d2212dab3cd67918f21a745b156798d361a645a456778c324e2a0fdc25d0c5e07eab37c6f90bce1d028e4d1c9072554061298356a45f0dac91795bca66b540499a95bc86ab1f9442083550dae41c29a3ca1d0d32288a879cb830d322dea4a2c3b51289402687990088f43074c2cf9009268e1e82b35c59127b55926b0180370c5e4e4a9f2c69927c9591e00d9698ac5f0db4aea546789860f723aec75d28cd584e2f394ba9133039c44c548583a20e4a368c849108e1fac45486d09997332c0af8e1a855b0e141569484abab45fc1c955d1828e048aadbc2531bcd56be4a28daca1a3434499e55898af236fc2bb5139819a580c89c514780c219148a350eb86de43aa8ead1d52ac70db4ab151398e1e44e4b88556386ea286244cc49109862262a9dc659246d52862e994a0aa3f0dac1dd551b86da1b463689130aa2f174c516550b83ae527aa80c36b267953b683392faa9b71b8c381528da51a1c6aa62ce691e820554765429f85460a7c7cd54bd80924f7215cc1db1475090682e82410572590218ec31d070152ee1b687608a9f141c2f7854ea9370dd48b4546b86ea438a652c6f50a0e179465252ed8d324bb2007c2a3001d519e2e794c4a507172494154458de6365aa1fc4c92c9112062468480a8471314bc350e7850a439aa10c5db2b113cf60758f3ca7470b64145539180765a8a6d2c08f1b494d76376935ca65f44049c852e185ee584a208c4e908210dee077837a9f331bec7cc4e9982b23a62898c35d2ba143be2e4932e989b17a4626503f8d1e1a5427393a2a07b017487740f7850e03da255c05b076e12ac202503b838a4b7a6aec6dd25c1127e24f903f088a110421e8d56893f127c81d844b088e357281dd03b089a355224fc49f2079404e8989012a8371b6c3718d76a4371d1c90d53ff856e08fa89dc3b5227545f68be863e9f2317441eb85911f214fbe2cf943f22094f9637487d7264a216c366938a90a3166c881884f10a2216444194672715124e4489385108e124c2dd517fa2fe45c29efc60d0b7613ac23e970c93cf17a44f34e438252390a9ecc7dd06294dde2f49044a6cf1c04b17535982521e429a2c5e906ea45428b9c1412689150e8b98542a6a717749d052ab8a021bd42c885cf0e2a58ac440887f106220e49558e80a68b0dd4171963ca08b075c822533984be1a127b0c1db0b263d82990c23703f54c6636a8314a1a70b8c86952818dda4a0298bc6fb06da462c9ef8740a61f4ddc38a530d8b9a) (q (ReplayFast.packedGroup 6 0x24e417f826b0b4617dc4df83b284d7030c002800f0e5208c4039806f127207f42be834b05de00a403885af0e1e0d041b4939d0e620d744ad945112bd08c60618005001e1ca42be8049005219fc4d5871b11161fe411895a3297a4632118c0c3001e1ca433f800500e601bc10c91d1297a24e46689230841b0bfc03c412b927233840b3815d19ba090c66f400f82560014014807500e601bc0ed820d0b3e164c4bb800f12721b04341847b137614d4918420d8052076c002807100de0832095c005009201c403793dd0256083668680792812003c1228f2482574ea42cf94050e0e51da01ec07300e257ac76440199966372c0af826a801f0bfc0614007a26e1d8c4394005abfe23b4239802903b600f41188713003223b40028755000e01d4037940d1a0d001e118800511da0064389875511e200f406880d505450016007802903b657fc476806f000a11b468240058a82003c01481db007a012406a807502ae00143d387a9100a1d949c880071ec63d746e1964327623d9a003c5410186012403a974d000e00fc0328e3d05fe3c82032c4c50835001601e81570a82003c01481db0c96030c02480650256005400281e1112e390417f8f22825700a40ed800f11da57fc01e8157018604ac10682ff08da38ea106d5ff11da11b478f412b8c9600a40ed800f11da57fc2d180650a8208c4497803f25fe083434d94f9063626dc2e78e8480cb57fc476807508da3d6a007c02903b6192c01e823111da15f4061807500de1c6c44587f900ca341c7b1815705be38f43b18765226e1ea417f8f2103c24bfc00792f080cb23b42be80290462030c037871b1112214c3c781db007a00640c380651a1605bc082804b0c26508c403880b215204ac7b08e2123dd04ae3c0812a8c270354068806f0a8215342fb8d0e80cb0eac01481db01a200f41188713003223b402480d502ae010403287551c82225c151c5f70a9a0eca032c041075623b42be8029046257fc037871b11161fe4444885303b6192c01e804900ca15042d188970c2618540df84d10e66173c90e8393073222cc40782a32d5a1dfa325c03d04621c4c00c88ed009200a403a807300de076c7968cfb02ae38cc3258f2f0e9a3cac02083ab112e15043aac1350b5d1d36aff846d11d9192eaff847311d900f601481db00e601c4750892f007a23ea084c1db005100f601481db00ea01c475588ed046215f4379871511121e3c0b68169007a192c08482310e2657fc476804900e211cc2368ead1d520eac44b85410b5d042601e8125046223b42be871510fe1ba400c81872bfe0124038851908e611b475696a92e9a13fc3b287550f020424095423191fa57fc47685a70b524fac476857d018601c42d7834527aa3aba012c69b234d0066aff88ed009200a403a806f004a00644c085410b4e168c09c88bb03ae08c44dd8129198638f447c847308da27847208e3b079e0f6444b4231abfe23b44c088bb0ba600a40eb83650b4624bc2be804900ca1ba4118874d0de6466c38a88811112222c3cf88530ff249aca5f86150726131c07982990382454c8af87748e9b04a44db4231abfe23b44c088bb0ba600a40eb8365004a00642d181390a8215f4024807500e601c40378e13198638cc71e898724f252fc30a84d101da223497e874d1d9e466c37b8230911b075c1b286f30e2a4e74440888d0f3e507a4c3d5ff11da26042d188ee930322ec0128019130204e447680c3005201c40eb85af068a4f5447781291c25260647695ff0b5215f447893eb11fa22ec2e985e90a8525ee372853c91db23b447d892f8cf257fa476c8ed125e23f24bbc07100de364c4b7ccdb02b2330a497c6832bfd23e634088fc91db23b4aff867f11f123b6a59888910a624bc4764941826a5c52476c07500de57fc23d84eb09ee4fac476859f0ba21852497c619018652cc440885910621c4c1e4863b1ca6395c0fe872f069657fc47682ef07da0c1c477812528812486039806f0492090c696490d8492090c69248e58b0e150a468c6e524d9231e1ae92ea91731b4c31d48b181660a420bac6991f21043634c86192141030e01480d301a201cc038806f11a211fcb7e93d70afa05d4061810d116224b2086c07300e20cdcae78369121a26da061c06f00e2030c0ba89c3024a11fc2be80290ec201cc0388369066e26e41b78930818701c4037847f021a234406185ae821b178c08688af80ea01cc0388d5d25390436037802900e211fc0ed8d010b9e15f40ba89c3024a49e430a80ed1d4a06fc2a093d709a201ccb7e80d301a20e1c93082a3061e22bc38d9143110220c4086417593860494038806f08fe15f49eb80732dfa23444638439018600a406980d1137616bc2e781db1d4a340447285e309a206fc6b38175256624f41c3830f24c105d645c807300e213fc6ae851f127a20dc18787f9072e57ec14b824702e92396038806f08fe3b547b0855d109a4f3c83393e71279234646380c300520354068807100de11fc4e193d70b4604d40ed8ea511a227242a685fd1da9234603881db1d4a01bc23f857d27ae01ccb7e80d511ca248419b93cf06d21bbc38a91ed11163b543fc854d07260d944684921ae5a1c544448853125e22f42a6910491cb050418788d106ca50ba463c0c3005201cc038806f009251dc46383c9124223a4466836503a2) (ReplayFast.packedGroup 6 0x1d842f38b8e90e73ab44398eb51d9a167c7644ecd9d9e3b32626c5e718993b3e2be85dd21be0352766c2e30bba418444087e52b6a44c275ace6f0b3e3ad2439cead10e657a4a8c8ec9a592179c60448739cde21cc75ac7610bce2f4a757c0b30bbe069a756cb692bd22de2755c1412c7924d62f389349d0b05042f790c69ce3076c622c5e721d5294e0b985cd26ad202e2ef880a949b294c629466f8cde29342eb85cd188939beb0e8b792c3a0dd45de48cd919a1fb2710c6eb266d384e92388949b0b080ca284d7f80c223b22a1c5870a8535d60b992689acf171c5c74d5d82e653ea6aac50d1301351e47685389a1f174c5154a4b8ba617445254cfb8a7a2014288850f042e084401b48bdade222f45de46578cc2195c9564cdf99be12442468dea99bf402c24c8dee99a314f4ac797149967084447649e599c23cfa4f0c36b03b64f1486949d7ac0e44aa4e8d61903490ece1d98bbd06c62c4a4e4c2f924a1270e92981a4937f00a41a048619e360c1a3dec203272e0b0c43087bd20a1001600293f693770014b8149b7800a3fe24d5c0052c91269e002903c9347001489c499b800a40fa4cbc00523d52656002903a931f0014892481f800a207a4c4c0051afd1e6e002879a930f00146c24629800a18a24c0c0051fe125ee0028e70886f001421b4977800a35d24b2c00522512096002882492bf00148a2495b800a4b6a157c005055d2556002964a84cb0014132494b800a588249ec00524ed0c9e0028326926300147e7492f800a473a496c0052c112496002916092430014af748fd800a580a1f2c00507c923ee00292de91f300148e248f3800a4312478c005210d23be002908a81bb001406e4037800a00da476c00520bd23861b281d107311e261b287888a8717942a148dfadda28ec1b38b22919b427c33948c1ac5a220245ec35d06c228ea45dc69b2ddd22ce192966c915f4bb493e48978b320f6a446c229239121ceac58bd6904f11f4b53480b816653340d4847d2a051d36b5386848d2f189ca2a466f8b921a5a325d0fb2a9e54f2319d1c30c661eaa2fbc0b3051d0f6e976929287670d7c1ae8b22873702ec9bd805920450d1e6258f8f18b50c861db840486371b9c135c0050cdd08c61eb8c0481ab1624b4540d1a1ea1852061c3e70fc101d6947901a80e30014098931a809304440a64029aee20532002c00500520d24024807080e7349c3268d5480e300a41a396e700520d1c00280290e8e4da44df406f854a5a6201ec3ab07b500a601488fd00e604942cf803d11be4214440888910621e3c03788f127aa4a2c0b488ef03a604d445d406f805223f401e88df210a222442995ff0dee167c039812500de08c4477406f8b46209c2f18135220a22ea01ec029000a0354068807100de0d0c01e85fd1cde23c2039c02911fa030c03a88df00e64212118d10711e5030e01488fd0b3e0014b2b88df210a21fc41c88f11f3223ca03ac005068600f2039c8f310fe419c46f946f06ea238201ed61f063500a601e9477007a01d44ca8599009201cc49285cf0b6a41844448853009201c40378029132e209c2f1860f01864fe203ac005009200f40398925210a2224429859f0e92492c4cd91db119901ce01e80750092265c2c6800500e601c4ae3804906d21d842f7899a80eb00f4118807500e214343878577253a15f42f192c700e2001403995c6846300140398071132a08c4ae38599000a0da43b085e3068622ba118c5b1000a01c4037834308fd00f61358230805301c40a08ed3007a00a2118c2310a820c843a680d501a201c449e85890282275c2fb85e51dde16bc29883b2846309ac06a80d10bf6272441385a3064208c2135c3210e9a1714325826b0b3e45c444088891062214c307859f01aa03442fd83b31016177429880c30735202e092880b2cd624b4964894a901724c4964895484d70c8413589be8c970c84325880b04d7178c2f38d6704d624c2405c74d0e6e00142cf92a70ec1192e06a80d100e201bc2fe89bf1da90c86002807300e201bc1a196511aba0cdcb0f92b306d2202c4e4859f22220c8435092f50c963e12405c0d101aa00141a1961f00e201cc6ae92b30bfa01bc737480592f60c1a3c0c13524da1b94b544765826a49b437285388ec73e5c6b582451f911d561b391788e9b49ec002464b88e63f7a309cd011a8e181c6a1439b83a622f218dc00500e601c41a18d5d25650c3e0929656818700f406142df8b9e179c983426b8bce09ac4aa42a38e760c52135c07500e65abc1ba89d10e1641b2118c9bb0462179c4eb4231927a1bf41d9812513ae4d0441790670e820dd44b241098712593a069c6f10bb245e2061c07300e201bc03c82ff127233844908cdc807b0014038806f0736502403c82ff280233bc1878d50805301c4037803d19dd003e21f8f62800b030c0078729000a00a433c94768053003c2be80490e362224429810900524ac44cd40298cf2001601481db0186003c3948029000a034c1b6896481a7030c0078729000a0d2c177807300e2034c1a0870f1392279437c802912ca1f243f890670e8217bc4eb40d381a603441c240058de2030c007857d0e36222c3fc872906960bbc014807300e2001415f86bf23360e5c1b2835d06d20d0438788c1249616ba002c00f000a030c39482310d0a0354068807300de)))) (q (q (ReplayFast.packedGroup 6 0x24c4a0443cb8796186c31b562d83b62912911c05f24455826b0483612d295826517835f141554d6b389535029d3bf61b08a0094633bf45189608ac47588c593835f1781588e1b1835d162d588650c836715fd587e5b383611431582677e8bc2924b4d544925603964e0d9c51f55ffabfe28f41b38b24abff0d8c1b28a08abf757ec5df8361147957ee1b2835d1459568e38586e32b4624b2a10c6e505f65082af7c70b085214342d195a688071b9c1dc852d080557aeb8e869b2e2d573eae9836f2bd22db2ae3d3552b6b1e04a1b926cab4710ac339557983fa0bfcabc558f8b8e174c53a558bab16175c2e48a20ab172e8c2e68a1eaadb1b94a10d4210fab0bc479187d5125955862e38be68e871d0c60e453f8a6e54bc29f554f88521c2c2868b33253154be2878f22a5b74b6c4f783671505202e1e4880aaa43548451a8367163954861af83611421540ea818a3506ca2f1aa81c35d06c2291294bc5dd252d53ee2e785d115a953e61f68cfaa73b04d43c096a9043a4e72965c28725954c3628385ef261952d638a919b11020afc3cf94b505214cf62e589f8a28b4cf4b729144a99b27ec2ec8adaa98f2e742ec8a22a97b0d8452954a98dea1bdc5d654a78b464a628e1d1c3274544a6894836306ba2c7a963c57508ae15ea8a1d2c722854fd6a539324a18b4fd486254a78d9e1bdc3799521173e531c5db53b18de64ec2a51c375155d15be2f3856ea52f04d494b50c5a18a299a99ed6e514d145868b0933d148951dea3b8a1306c22c7aa3bc36706be28da978d2f113e20d8c4f55475a8ea284c1b18a46a8eb0d941b38b2ea8e716445d3542f8bba50baa2ac13511d25106181943787ea0f8c496542f8e1610a42d1850d16664a5aa09d23b074607342bd540d8066144cad34fe18dca3f82a04c301061204c4496540580e20c1aa00c071125a0c0a4b2c1cd039215ca1c4c0c7018a03241c4896495fb50041b1835d15f950065b3835f15fd4f5e2e993d6a7f3528c2eb85d5147918263998608a7ef17442e989f4a7eb175c2ea8a5ca7d70c0418188ad2e494f769dc8bf690c30bc443053d78ba228729eac1292a3949e693c8b970bb2287a93cc5d70baa287293bd2790bae49da9e7c1d723194f164fe85d915b94ec637a86f7175d4ea68e1828aa73b085447653918bba04d47ac87650a721444478537b87d60bc4791535781f2529299ec36716594c6e1b793078b3650c297ec2c32ad14bc61b3836515094b7e54b873ea5b70d841af89eaa58f0d741b18b1ca57f0444bae52ab8b6614ea155d31f05554a4e08a8138a3a314548e8526987d649a293ec8ed0a6d49e656a85d913ed49de2ea89f4a343188c8d042ab84760aac14552698c3e0ffc82852318c42579226ed31f09b947be0e6954ca3d7161c5f251d18e1e50da8e7c1d72be947160e29158a387529414651a791e2188c49751a18c4a3c8a8b7c6232b5d31fe2c6859918fd45861b18365142145162ea8a5ea2872cb41af8bc6a273171c2e78c86a26f173c2e88c64a2532cbc1af8bc8937304944dc51258d324f32882c69b0fad437e9828a70a01b40347e7836106ce2c42869c0350042087a862c5d918c542a600e80b889e313c443d50a18a1a15ea84bc1f90d25422e17783432ca259ec19c508786fa133e1a184cea017402c19e505f8a76168c2fa4cb3854232ca518c36514614146476894a89f713d427d80dca07f515c9fa503d80be0c1a28bc8ad0a2d40ee18195612479402e1778325234205327fcc58d0b422f42791c1371e453fc651885ef14653f3e1b2900c9f335a9429c4f918de2171c2f390bc9f1f044c0c145438b8e150a7b3c3432cc93d6e2f492aa9e5f5c9c78d89bb828e26ea13fc69d04fd3c8e09780369ddf0b0c8c54ed386d255ea767c5d10b9e318a766c6a1222108b614c822c9d5b044419e4d0fa5c2551a62ec1d70bd223925e7c1d70a852f3651d85d918052ce628989809457179c59c40c391da030a4d6c36325d50fee1ed8b9517ae0fec52b8c5710e70d841ba946f0bce05cc1aa88a287f70fec1ed8c5b172a2f5c3a488732496312a439c2e306ea315c37586fd28de179c28188a310ce210430c9453104e31721fdc3db172a303c1fd8a57208a179c62b43fb87b6303c5eb8c5b0dd62e544d68a2b1896177409a88730d321a6c6208b3f19f60fec1f3892d2ad921ce6078bd710e62e52515c6eb06ea21cc34c869b18822cfc2ef80b31456315a526c217006d28ae8b78171034d21ce1ae83750dfa24d462b43db87b621cc5e6859f0e36220444487e510a628ac687837506c2444499e86a102e629342e981d3179d343e515871b10fe419c4408bd51a1e3ab45898bd328de3ad61b4964e9d5b0d9ca654a2b9456544c96446338a0618ca5e6c8730b3e2f32439c3db1cde3ab42cf88729c730744aea4873917a1c6c3b088731102222c3f287f9267a544c0b993051811359e34c92ea90e722f45de947314550f6e439920b07b52f365c88b690e3621fc83388810de22e3c6b385e727723b2485e86a1179a2c021edd54b10e63ad41ed837522221a841718e3902764b242f185b524f6177c62690970ae615e43474bcf9d92185459c8bcd89d650aa1edc87317aa2f3c3a483db21022f3275ac87317222da45c596230e36173c4408eb506d23b24b278b009d930d7ca654eb5ac46) (q (ReplayFast.packedGroup 6 0xbec8fd9759093d08be2928349023a507476a86850c923b9c1a19383029e0e2c2d9853b0a6e1f8409b82fb1e4602ecbac865d0c520ea424f83c70dce17d436082690cca037c0ec8fbf2816078411787af0f6e1ec43d4880f0fa20b446c68ee885a34bfc1688d3a9b1b37f4706843f1b1a33ba76ac6470dc6188c76a4fa1958e2a1c56989f30bb20d9c975422fa77a08bc14b8ffa9dcf1b942878ed59e460c1a701c8ed25551496ba5852492ab11342218e028e3f50a480a4525823a1494b28830106121b9436f86e30e921ce477385310a6a486c81186850d522332292c11d0e921ce429280610a6a14bcb2b8303269e1b7c17982f1125a1cac4aa83eb0e99149608e87490e724db429285b3269604dc09782fd0a5626a438f934f2b0a3b5433a87109dab1a1480d8de68e3f16cc9a5813701aa1c7c33a8fa1213e4bdc947471fa3be402a292c11d0e924db433b867d22f654d44d490d308661494395849f213a313476a4525a44a1ce438f85250a620c0c3718fcd056a5a5cb2d8488a08f5a1c8239640932f265ca91517bacae43e429889c49dcf5acc9d583a099cf45ec6914cd999ce3b9c66c500ba0161a12ba7d115263a0e82674d141074d336666c8ce89f4317d424f8fa0a6db1d249b654198c9a30fa9e8c5a12e9d4d9649693d0a6974d9429d500f9f5a057c75d45458a8a403a693cd29087a349a08ec11d11671d24449808b2ca2031c06282dd2695047608e88612ca21d24bb783490b625064bbc83a511665dec35487110d0a1884bb69022aef70474430976f0e925de41d288b3069216c4a0c87391f0a5dc403c91fb059642fabbcc11d10c25dbc1a4977385b21adc86b9770aedf1d244d483a706021adc86b976eaee3379cb208684aedf1b8c348540f8d525a9c1348f84a5bb406c7c0501d99aa34340c88cbaa02b405480e8d44a2f73e9c2218faa9f4331348104f818d221a4c04e826a9ee70d243a383a69a4345ec96e83a483b30764a078d21048e3e020eccfa103b23dcabb6c0791f2b017c9494f939a423e542218f92aed72c0459f8b3d2d5e2c4abb4c30705e625dabb3ca93151a4cb4545575d80be101abaac49f07f50476bae9755069216c4a0c811d0e920e944598078823b5d741a4941d2eaa595c16c85b12832047400e8977829e01e208ed4190b6201e40a7811d006622b433a86430e2225dabaed7552eba3df2baac2ff05fa5d744d493eb0cfa16c423f4269894a09a2ba0c4af08015c16aaf97552e09561602e81ed0dce269c311821e9f8f5d047a44fc18c8a5612695cfc11a5611046944fc1888a11347e04fbf9f7e34b27e1cd2d1f86110c7e357659fba3f6c21f8d34ab0b561420357618066008409c575f8cc63c72704ce09048e3efe7df843f1f855d76a9a82ef2125402e177870d06720df4177870d20155d6e32f849eaeb3198cbabd24721463c72baac663248d5d4e21a849e9dcf112421f8ee6aea3017c0308308ae9f162c578541d86864d3a809cc990bde327a77cd013283a3be46a1574d86864d3c4905429a852350c2208d40a8531114a14574ba71e224c1845749a71e224c80f9747860e1b9429d53d19e460c0a807d3d1201d5d162eb85c914f15076a0e843b1a7d455606d9154ae87025c04e84b8ae8311247a1509386020c0c02e9092ae7f19b419e53d19a8a10fc80a49df8a02277c9405223a7a208649118308ae77196c7dd545ba8b63432b9cc93d11fa4e4ab9bc5d10b8e31ca2c6c58d1825172eb9b85d90b96283ab9bca090b9a2d12a8bd5170bb2172c519573593f217244fb5733947e173460f5731948a05cc61752d9a5b218a44a550b98ede4c92831c59b2bea42e4831566d83fa18ea45cc3c903fa22e2b25d67d096d587eb36961eac43592cb10572f96da2dcc44b8b6aac7b1c5c441963c8c6720c431942cf859e33ea31bc859106218dc3698520ae5b1644ad045818b0222ba405d3db0f56049440550c18bae4302118c3d304615c9e60887ab182902a699d88f901520372b92c28509715c0e37182f305e2191c1f483fd006d3d667ac880507fe248262fc58718bd423e027908f052143062e48a428e8743043a1481f8422207ab80c6c11af60a42939c0b324e55bc61a593d0addf07441b796c0addb08641f98988a8e31bdc38b887f0fb20d74171836b062e0574b60525183b651c2474c8e924a151b612f84f728d924c630f90c891d323a49aa83eb12614d264f7934915555b9e1f5892cadcb0d741b18a82adaf0d943bc56ad848e3f62b54ccf7064e4d6a928c969026a494447456a584062c52b4cc6df1fc15a5636f8fe1084a24b2b45c36506c6282ab36c36506ba285ab25c36506c62802188d29107f24684188562d8b8e296a4c4d3831312191c37182a0a8fb58b40e8947cac9310cc1df85368fab1b943ea516f8c3e45ba4f0c35d13c10f6e38983daa66b0d7499a53318de64cc22a7c6fb0a9d32962c38ca4924b24949ced355273951569aa9454a7234d549c84fcf87163f3a3b2c5dd0ec936be0488daeac871ba4b8053df8b8e4f7a939c5cf24e558f637587d69b071c046c14d8780da361a664c5c71991107e2ec841e8edf1b1c3b74d718b8e35c2b18c2ef2e4d511e14d9446872b0d741ca4f27857e3c9a0ddc0ef2ec904660dd8118a59f0a949674017812a005a4cbd351132d262699989889263) (ReplayFast.packedGroup 6 0x604342822f0cbe1b12168d12d034908be1a483432ea906060c083490e9906061a48343023a135c6df86850e1612242bc80332b4d046629990b48203041c08c407580ea0404ae480750686040488b82ff05f20e741a4811d0d0a0b6435b927b115a060491285b52a9608bc37094810ad201e20c0c2d90d6e1a1438591172b0e060494c85e0845f1c2c37386592b4d04061a4807502020c1c17897728203040403a839d283a0d241a1811d05f608bc252923f0b6a19d435b82d1113612a434744a580ea04741a4941d073a040417d822f216a408a168c6751136191a117c931045d040603a83490d0a0b64080830705e20b42080c07506920b64342839d0202489443082d1a1ae379a133d40b048a501a080c34924f61a1408e941d020106060c086270ce5060632c97188203178417d9383017704dc6aa4081876a42aa03ac65d01760d2408e941d05a20be410e8215107a1d2439c834326120bfc94f954b0c8a14a410c8631074a01d47c282bb257a060404080b5097226c4a4992350ae5020695e848b020212b474382670082129404094671ac502065648ad3159a020486544a59d2a05847b44267a84a35aa0c0c49f1ee200cc70140758e920e94984852909d612cc25286b500ea099c7018033248625940c085ab0d2e295c7c88a508d2f16ac70487711f2227e232ec34901761d2491285b50d0a0b4417c811d074a1a5c7c2865d0cbe4af428a91230ae51a5e1a4874901761ce434b868493af189c2ae483d8c3e15723b8cad3107a27fa32ec65d1f09099e6ac8cd51a7634b465d901d1a66012c0f282670ee2284c4f58a152d5e280241eccb5198210fc6d580031b8a062c71540bb8176200e2f0927a8abb20f459c8036886f26c49da928e8177047428682d105f210dc31086e70432087405d821506860fa4984851905fe0d2432287490d564a64b8c855d0aca4e1c24480330752060c3a483a5217e1a4435a89d7150e3854bb5880319fa33fc1338cb09007331c9f893030c0e356c66b8cbd09324dbc40149d799b233340ab89d71b8933367268155199a334a70ace1502ae058475082471d45385670a8e35048e38ca70accc702b6091c70a4a87950e38767d0869d158d371671d843f1c79275e0b0815b1c3a10fc70f443785a2047417c83e906921a121f4c62721910b461688437062221843a4873906920c442da941d0686047433a889b0c8e0fa46e283fd095e24b401b86c5060e04442b992bd0749226e37086e30db6188c8b7830713ae2cca21bc7490686047421b83070dbe0d24168941d284216d47f0889b1b8b49ec25785670d8910de3a4889b00be10dc09c8d218066101a44dc349086e16d41a182d124f61a141fd86972eb61b1234bc4f9281d10de91282d186921a5ca0e8dc50b6a10ac3a482d0885710dc7ac42d1869237142da9361069237142da8697060e0d0c1d282f322460bc469086e30dbe0474342842b00c60b44362865f1dd10b4616880f9113510ae18382f322465074ba686df2b4610ac774d2bd214137161a48697060e0bcc6e2954b2c9a380e89180789b8b047434b830705e61b9429c8737074a1b7c372912323de598234bc749069237142da81372706047428682fb283a1a5a6e2c3a5068637144308d210692552c85a919d023a380c8b786469c0707646c78ee51ab2056c7af4dc5826e4e0c08e850d05f650741a48697930208be34287390a6a1a5a08ec22f023a4e3c044808b009e007407d81032d220e92677ceed232233ba6bfced50802591c8fb81350eca35fc29c4d9d9a763fdc2218ff28a4b36748588dc4845f14942d9867d045e047429285b31daa4ae2292c22f023a380c2924ed58bba177c2004e038e920d24395867d0dbe556c1818663826a1002292d27b045e04742ee85df04be1002117c7490e7204742ee85ad045e047428bc67d04bd08be28b811d0bba310c3a4822f21fa0c0c36f872b07f64db497c422f8a2e08bc08e8749025a04c41d389a90d6e4b7228bc22f023a17741a482f90d0a1494774849f0cb2198c32f86e7248e50ac28b4525868604742ef962702a208bc17f85dd188601e2117d21b2ca204742ee8c430e9208bc1fd904f074d08beb28811d0bba310cbb4921b0d0a5074b28811d0bba04b44bd82fb045e0fec24f8663248e3a0a117c1a10596049434285dd1886177c2e286c11bce5a1c0ec8d8f1bfa5d9a08ec11d0a4a0d2411785b32e9121e6b138878845f1494a0e8349023a08bc17f8e0301aa3b52805d2250809380e10a8645043a380a76ac525045e0bfc3a48343023a3b5439c85db0a5e3feeb4689769dab149411782ff023a0d242d983430a7636362888976845f3b5408e93830a4a507411783ff07d6363401b422f845e1494774c34906860fea76ac22f0a4a50741a48343023a0fec34bc3c71da908be292834901aa08bc08e874926c21a5a706c2d90596496c88c83a49b1b1d2400f80352e9a1ea629a87388d2f1d2439c8525023a08bc1a19383029e14d403c46658d521a5a168c7490d6a3484339422f823a1494117801f006a5d343a482d10a621ce2168c22f05a20f1e312864685a308bc00f811d0a4a00d4ba682f106920b44295927a85a31a143158749244a00d43738663093e362cb53422f8a4a0d2406a852506920474a0e8ed50d0a3b9c9c1822f059616cc29d8537026e))) (q (ReplayFast.packedGroup 6 0x47d6370862d080a14f2068c1db06ba03426d5cdab2d3e000a8f7c25d1a6547ae2c98c8ca35f16d4aa58078a33b0d941ae8a38a323327c64c94fd177145ee34886930c5a1222891c3eb1e45391e7248e469d070ee4741511780ae04e2061c13701863c8a864c8250d2143061b694d49c6704bc09b8037077238ca85cc6cd198d194630c8650a163280c2eb8b16a1572eccb198baca14316448f5506f8de61bdca39504f946a52fc5e3501d80b602e280ad3f529961a6458a4ff797d22fdca218a349f8b1fe4a424fc18e5e3f147e04e45ace617ac7224ff38d321cd27f0d0f32d3a2f1c34c8bbe9f8f076c0684fc58d321a6c66b8b1528e22c0a7e0c71511024c94a65869919ae5b5c5044fa183b63cba7b9cce318e1335e34c869b164930f666b8c3d16613dc637596c29eb3343479f8f6d1e623d947af9303087e4b3a61eccd718793cbe0e98a489c9b303c5ca96c914ad003e72692c10892003a776c4f71dd30fb4b2e4ec38f9256543f986a10fca505cb204ea786ba215439a87f30fd65272751d4512e6d09ee2ec80a104f53a86750816702ba3392750cd0302be3a9a74bc6df08523f8274ac5331c753a1e4d891bf0d1d38f64f2971681a7034c70f49e58a4a502c13689e49c073d7c7b484491a19146e701851a81ef03dc65d4dbf8d3a29724afc95f0d2532a66268ca8997b26c465e80351b7d38eebb0975c9c6704dc93e4a519c7638cc5284e3ba04a352c22290289c6b0ffcb734e33889610f46a64e2b83a228b270fce1f06ea0dbc5df4e1f96d60db45bd4e15a912385481384412049385621e8447205502e605c81aa9c1731cca288c70999b34046668f42817302e4062906a9c070d7c1b18bca9b8b036ca3d451b96420d74598440b90d6102c95a885d0a3532ae3168cab11dd36fe3168a869ae71bf439f93d911492dbe6b9837516de2f0a631c6190c7530f61b28a149683318c34c869b168122ee45d8c3d0d3a2cea699d6d1051533fe67f8d331919318e5a6869d18c5358eba28c890b9a29aa6add0c12e653556ae9836d06de2db269dc69b0d32282458a8b0310e62d12699c3d107aa31e267fc3d307aa319a67ed023064e0ad266cd68b2c05335e1b383631491334eafb95cf0b3240348ea97172e3a57dcae7869b0bae04a485c4ccd887e3d12604c873181125964968cab12c9331e3759486997b10c49da89b101b6425a59ccfc71a012a1eadc868e94a3354421f902c92cb1b8c477892c92ab140c9b548b38b5e17d445948f3adba26da477c4870d2922ce8fc9020907b164c64745178dbe1b941cec57508c215ea08ec6df08e611747f040dda71e0c1a03ac8b301ba145c03a839d135259443da86970e9203741ce9657025a047438782ef0f6a594403a883d2656477cac2889b8ab20cf241ec11d073a1c3c3a480dd2cae04b417787b52ca201d410f91df2b0a1a1419e856929ca1adc1d34697805a087a1cec07513520e7232ed4090422085ca00439d81ba145c1ce8697269e434c06e80750cba0c0c03881ef0262406c7e2465d8d2e01d406e934f05fa434c4968059107a1d2432e483d8e9223cc01383a28d2f4d3c06e8075023a0c04a0486e50dbe1b8c17890d70d2e0ef434a46978e9223bc32ed15507450fe634e94dc81bb01d408e83f90e8e1c1c88580dd2cae1ed41778f1b2526424c837973b067903761fc80dd00ea26a408e87070cfa1d1c88593eb0dc61b9433b934f056a26c424288ef1ee512962f3928287f3037403a811d094a5944b2b87b507f208643a48e29244a1a14387865d0d2d1dc691089d687f3047425287b52cae594406e80750e1e0bbc1fc883d21261dc494943f98a1a04bc0f6958507f2087a41ec2ef27d5129603a8749094a0e9a3a6d72b1d8628e2294ca7d193e2ffca5e8bb8894b226c06e8075269e12944d8874d06120c0c8a085290d8212e23a6c4a505b2037444d874d29e220f402e86c113623f0425c483d894a226c9a7807506021b8c29486470d09129616c934f0e92226c3a68075023a10b4479923b107a0c0c25283a2907b01d416c934f023a1c2c3a6883d023a1c2c16c82d506021b94b4b8de6913701d43a4889b074d24c6322868491df0b643a4941311e5226e03a874d023a1d242da83a312ca4b0a41ec2fd27d60bf447795850dce04443b8c5b522dd1d369b980dc8cbb0bbc94990932e7d037603a811d0e921974383910b0cee0374177963121261454381465d80ea04741ce82d901ba5944b2b87b505de1c3c32e85b521264fac8b792928d2f0bbc2da8f2e8cbb1c3c177850d272607b48fa44a98e1618a433944a5839a16d4b3040dd90060e743a4807501ba036425240dd873a01d416e82d9269e0b5406e923b095201d47be4529aea23a5a254c39d00ea0b6416a82dd269e037491d847f0a6249ea252d2c307450e763a48075074d03de4aa8e0a80eb01d407b81f98bbe49ea0c0c2fb1c3103de03a834904be060403a80f71daa48fa07bc18106860d2408e8075045e16d4aa581f905fe0b5407b95db034507e60c0834905aa0b640fc83070dca1b7cb4b86b72ee107e617d811d00ea08bc1a485b5030250741a182d905aa04c409686850d821adc4bd89810aba0fec24f97090cce07e49e1418180ea06041a4825e830301d40c08ed524f5060603a8181069204742da822f8a1a46ba0c0c3490e92) (q (ReplayFast.packedGroup 6 0x16663d5837506de2f1218cd17111161fe444087e51aaa4734350869104a65a745e092fd162d034e3788a9725be1a84348825306325a741ab80d313d90c665568aa9155e16543d540d382e62a7a037c31900de034a294c6990d362c0a1cdc6990d362a22069c0d30de214a403a917110fe1f6452985cb1dfa16641cd837507060b8c3858429282a4c8c18a86a10bc604ec110857b0dc219ca2ccd1711102216467e96091a762c542cc92ec9a770d9c76083d7145933f68b8888110b201d495a9477272e280c58d8cd38bce4fba2e5ca5322e222043f286f118d645e4a8b93d70de245e42e2917111021f9442c969d2d5e094c2e58ec107924e846f3914498d71a6434d8b1516065a74b5782531bce2d1a529c6f12a42535c8bc8805141a2c2c34e8b9c941b0dd45294529a5b60f9403a872f0b8a49dca6693a107924ad472993c481a714a450680d329ad2d0e9cf85ca81a7034c1c0834b28123e0a506ca0d201a4baa506d5eb0de240347e0917111161fe44028a0d14a745c443f87d911021f948e6941509aa1bc4b5782e32d3a0c5412982231bce1f1434e8c76941b43cc9cf8b0a900b2f7c34e8b1c8a534fdc80683e58de245c48bc88810bca532c34c8a8887373bf4b57947680df4b7403780d30233473435090231c46505a037d047204618841cd8381063231ac1f483f306960c1c80f8e870232034c8e68de9200634f47d1856d1ffe111403740d3a01a5c5c8ea8e1f0d3a034a18cc3e5063259e43a685290dd64642294d4d91122214c2948a3917ea1c462c494fe8d93435c7fa45e595221a7456d456da1363e0a18cc6c907ca17942b6942505c20c644028711228a49dc93c94512d5e080c85847118de245e4b0487111df92016a9090c518fe537218cc6f10e621cbc5a086030e2a220418c86990d3640542808b4710075abc58143198e2a22244298319268e53fc5d643198e2a21fc3ec90670e5e200c5a181290631200e558949b15d915b62b694250bc915b636483e50bca01d437282f1286e0bcc0a782e1047a201417d88030ada3bf4a9092db28ee514411482031d760504b578b188adb1bc42b648038b3e200a402c6f1100a14ec2e2857d1006537477e952125b651dc38a861928a208a4443887f1112080c43187d91072214caaa83150e762832401c6f11a761c542a1947911024b244208e808bcb40341f286f10d921b7c66985e51a7615b6751917887cb1b2496e82f3029e0bc437186df0dca0d2c8118c6b19fa0f94a0580550b6215b2364c6c910065662388d2db28ee394ca2896af07ae5a92364d3830e2114a6a6c852914fa29e45138a7314c21bac1ba95b28a53565c29486eb10ea1f643648bb1261a2ed2364c2e306ea294c95583168a5314a45dc8c9f20261b241ba817321a11c463889599284b19e403a5417ac824a3c13080db275d334e33285792d4d1c4638885e124f61c44a0b838119a616bc30196288e230c1c38881372b321d24295542194e62fd44398bb08a571ce4295831aa82f1c44a0b959900ea0fcc81140b9915a06940d580590171505e3108e82a8271ad424f530f8dea4c3a46ec09703b2372c46e540f90c208eaa05c6411f293d66b7c8f589d474fdca6b8ea32813080c2e55407a7de281208bc1392126045c38153f58c423e5481153f184d6026c69953d9a6a223c481153c389ee11ea96ac08321660a32546ca8b13d62a3496a8a92871f0e3cafe53bd959227cc56592d515a54e1e0c89386a76b26c49da86929a6f27fc56f80a1152534a645b8d29048634da9d8d3ef14b94eae1b294a0919b189c46653878c9a5a2213cc36304f255d49cf4cd9acfa5ddc349477993ee33643bc8aba9fbf0a2cb438fdea6e72fb42bf8bf4a6df4d5409a8cfb07ea0f8c9b6c81f006d4dae5b0835f17f94b2e02c92ca824f049c3a84ad795ae2a829b0c8ad27054d2e42a87db2b792a569a58ac082eb2a5455886f702e94d2e55c8897157505d65568175155541bea6e906f22f14c8e37b82e326453bf6b94835f1df94c0e1148bf8a5ff0d741b289ee9fbf3f7c17c81d8a5f3080c66352dd8cfe01d2911c34b24454b0e11e93092d61150e5f88a3517ee074c2a1521b9d124b0c42b4ad7953a225c54d45018dd222bc38a8ad715ba22042809564a15752346464a6f84a638c2086c3d702190c6653d831914dd413e150830104224d926bac4fb285517969d895031aea17945e7904f05c62f1c90d96c0979f563c5e7504faa06413c2c38c2917e24cc464b504f8e2a21fc3ec8315045230d4a188a7a8bcb563c9d885e5179f2e0c5118bb3179e2eb22f2c5e50b0e413a2f2c5e50e293a069a390ab16e5179643f87d91d021794827cc2906d62fc22f2c88910a6220442085e5232e413c1b597309d0332745fb95bd185d35d657989fb156235d45764c6ba6a238d48114b438e2a22044188e8118d62d549768b4298d71a6c34e8c6aa323464464f8bff02e629f2506c60f03a6283c50090c314194b3e5a288af1695175eb9a85cd0bae2b8a961c7d926cd4b0645692dc9d47536475194d6a03b06ac80e81a4a56b4e0caf7519da33a29241b08bcaa557050464a5283860e177c4b280af03553a0e74186469afb17346be527d8dc624b41fe864699ff0afca4840878182021a1a3ccff068d41563759054a47f168c28694410a75486e5e381d71469) (ReplayFast.packedGroup 6 0x53540258d1516f60634069917125d622043f28bbf1fc20e0cb5782530d425af460c4d158ba2359a67ec253205d063667e8d1515361bdc0258ab90e2e222c3fc88810fca27d4975949f031a45945554d1599fa2a6c37b804b15721c5c069839b11161fe444087e5293a2aaa67ecd670bb24cf23e7c6e92c7a1b3499b422b84561f3a655c59b27c931c62e98a5e97a70f4c6244bcd9b7e284231bc1250c6d279e2c489e696db1744b16481f803e207a5a7c2ef2d312c6601991d085eb18ac17a498984322622477c62d11dd195e386865695c30d848044ad78df64d124e4c2fd1391279e2e98d5c8ebb0d7489e450185b2470a000c24700010b5e2c8875c84df1bec4f3417584de05d434c82cb8bce2d12137c69b02eb179c7b9411d8b3e200a025c2d7009638a416593a305b21d2403a965124f6097408e924b1dce09bc58c86c523f611cc29d411d80ea0b2c16c927b0e9245c443f90672ca21bc4069871316321b1423991fb08ee19e418382e1023a180c7ef817515ae1404a4d8ae090074ee4a588f9085af594416b4543a1963e4424687aa85af0b5c0698b9d22e221fc8338bdf06ea51bc63842d780ea0b5cae3804b01a601d416c93a30596094cb4390530b3e45c443f90670a86200cb298a2304ea29d2401c88910a6220442087e50e625a745d98a2310061e822a1cab10a86168c0ec42d780962d3c02580d305ae38a416593a300ea49ec12d81a12c9e0c1c1b4915525121b9436f9415246a0e74a3c4b4f8596414c04f93a304a601d40698b4f16da27ec5118a352d5e19e453d4b6da7465a1c16c80d31d9e01d48b8888710c62204418965316e62ac45f485910cf207645fe8473025250ac28f86a10da655525a7c0d30e622d3c4fd8a23141a28d25a7c0d31d9e45c444087e50f3e2db4b4e8b4f17492db60698ecf0f3e2fa45a7c129169b074c0cc4b438de23fda58fd42b16331a8475a91cc951742e48bc4a898d3259dc544404baca2012a544c5d10b36440c27783d30bce17a424d91cb089d012e03a867900952a1e1eb863e94a710342b9404b80961c4c03a934f2b6a01ba4cbcd150835200e7c892b1091e06242df43e58b36440a025c6f10096167c06983e529f645c444084971d9205d224bca89115e2a2a1f2c0d329f60f94548835f02e9012e2cf91711102012c24b885910062d3c5f591371d91200e9cb8b052d5e2c5a24bd17111024bb442c8497226e2d1c7648be0892f4e5c4018b148097034c767804b16822d34837835f17d1012e0698ecf0de245c44408831009641bc24b812527b64dac1ee835f17ed125e0698ecf0de2012c837830726d61b8c17883dd06be2a1c23e90cb17ed0f7658596af1639012e8b8888910a6220441880750872034c4cb8f7327b6012c3978e451f22432c24b83dc8bcb1cc46358a5287370e6c2f24a8d8406363a4cbc715110220c45a087ab1ee61a6c96748f3828e1c0a45bc6a12c691de69a8902324620ff22e5c69d25d516660b9904c8b1b036c8874437916e34a468e43ff8dc2536a1fec3ff07d65ce2099c5dd026606aa17ac2f526410fbe9c985b2863317f4ae684e90d8909d61ba946e84df1d24706421b81f60a4207bcb6f1cde10545c240d38e263afc38980f705de034c99986e30c8e38d433f8075244503de07b867f0622034c18392dd024a19d438986212046086c1e491b52b3221842cf938f055623cc38d8ccf0bea2204418852328ae04667cb8fc91ed635ac12296f881ef034c18390230cfe42d4811805f26660c448f7912281a7034c3898ebe81a719d433f90230b3e1c4c80f80f70632034cb2895e30c424fd478d870f09ba1b242d881d881ef19fc81186211d0e0f2408c83fd04de034cb28900d0de2188418c80890b3e03dc2eb932481ef1cbcb2887130e36220441880f7256613fc28e8abb2e461de207bc5b1277a03dc546426f89461ad494740f79f2609bc13a8d9d01ee4e9c8cc411981a65944806831924ee4bac2cc81188633408c069831905de265a18cc3f301a60bbc310939307d610dcb28900d062245c444587f906320fbc770858d25d63fe477785a11799163634e858d0586462c5b643efa2e2222c3fc900d07de5374a6a85cb16850fbe8b8888b0ff2221c40a871307e6407c1e483ef16320db48c591cd057e1a84b20931f0b6607621f7cb1f0d3a2ca459783ef16452c7e60c8c1307de300a58ccb6d16322c7c1f78b1296db1a74715918c8633034c177862127260fcc188871306323b849e88e1c8633034c17783f30c420c445b684030a66407cb2883190d661afc35e923d2df23da41958f651e62343479f973d1ed92db606996510e26578a18cd00d06321664a6e8b6d157217644f84b6d86da4d222e5d0c12a2d0c668e686a1251e0c6436294f5275d16668e9869d15560db455c43ef882a3de218cc6b5211a4a3a069d2dd0e264d44037902307de0f24310900d062245c4440887f11161f9441890670ff2034c18c85990b9616545bc8b691dde2c022e5d17111161fe42cc888110621eac5c08b091dde2dc22cccb7d160a3bbc5b643198e264d440378311201a188481183c907de45c444087e5106221fc83380d3195649f418c85990b2a39bc8e686a10d22094cb4e945f17a516668068621063245c444587f9110220c43f287ab0b324734350869104a65a7458d939f1789)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xac407786330bce2d72319c36f0c66289681c95f326ce429a319d66f1635182640289710de21c5c444885311022104418811d0c6618245008b0923ca487c0eb847d26222c1a4b8c6f10e2e22040c494e729962892402c9ed1bce094c52d8fcf0c4e19240c49171110221fc444888b20ce214c3fc88052ad205d41b793e728d20a6c1c984d5036a1a9c077886d0562241c484877e85630ac41618a08900b25c4a65880494b70624806818929ce45c4975888111121a6c3f28853100a5a745884a259656179ca0349ed8c621c4c34246338de21c5c44587f91102216434d8633272e46340eb8a248c6718cc4f64a45a3aa290ca378a18946338e439d94be900b28045808aff1612166c2f394be8c67174c975418980ea04740c4917110fe419c443886309ee19e4518942b0d4218cc1b093b9100a2dc2319d3b90c662882518c189023a1d2491280750cf213dc39891711462334c8b8811d03121d24912873100ea13dc33c8a3106ce28de1b08b1a946321fc83388811082216451893b90d423e1416a8a37270211f484b4a378da6140c31c8a0b040627da518ca0f13f24e5c53b4a29a77222dc9c049718ba625c2506c3c92cd928262e994e892e3171c5104189a2e2220408e927b00ea171427b94cb25d619e458f8188900b2abc9738bf88c6729dc97389f8831345c4440883110822224429811d24f6176c304807509ee06245058cd3169506268b8888910a6220442088310de21bac40285912cd643bc95886330312280a402c74922e2221c43187bb110220c45ae8a8f141e08a497386a10d8a0afc125863527a918265008b0516121644b3590ef03124ac20bad17111021f941c18e0f2d39047608e863100de07f450686f11c3e45c4440887f0fca419c0ba90790daa460412995fb06a6545c5454175a2e222043f28631141a047470f91cd0d42505439881752d7a094c7f095d51c72181450e8e31145905d63989171110e1eec0378631141a04740ba8e1f239a505426a826303fa17b43048e39157225b44b88b7b183208a4352824b227e0932304d34d1479047603781fd023a1cc4a2887330c6201d450686eb22e2220433c8804823b01bc0fe811d151614a62e2927a823b01d433c8631141a05d48b8887f20ce1824037930900ea0b643a489a905fe1e8408e859f0e920b648b8887f20ce01bc294880318e5047608e8a5a8f4304745cd460985b21d242cf880315b114a64448853110e218c39782290c325554350942b09d64d5c23986151baa064472c41758c6201bc0fe8a0d02ea57fc2948a8b27ae1824a6a45298c62283429441758c62509450687a102ea01bc0fe92eb28a231c20baca0d0d3628240ba93ee8f4301bc0fe873128a21e82506ca0d00de1c4c0fe869928a245c4440887f10b2419c31f83d307b60d2c33c8381170a09d40e98f40941b283403a867905b21d2434c806f03fa45c4a28887f20ce09d4b29811d17f109d65128a7704ea28da506d27b0b8a01bc0fe80750d324baca28867928ed14a6aff869b19ae14a4b778a08900b297cb2a8be08f432d1c1b38a5e831b4aeca76885680df034c025818d00de305c52e836503ae58bc5ef406f80de012c069818d2a0501be069818d29ae01bc975460182aa0c5a037c7a10d3a01bc025818d01a61cbc40282ef0e621bc430083070b3e51f4092928d296a28d2402cc290dea161c2f4947d24cd1806397818d01a62f3462e8b5480df1e84300804b031a034c037971d1009244e5378de6900b52a438b94151102222c3f287f9100a52745f885ef17ed20165d685ef1765180602580d3031a43cc52287310c022f1a3d0c7a1031a034ca6b880480df012c389838101a60634b8e806f1226410cb6f49b9a2c24baa402c04b01a6063450647a18f42063402580d31372143451482ef256651f440282a127064fc2402c73101a657541b6880494531e84025818d1452034cb8e87311c7126e63d0818d01a626e43988d29168526e6389818d0096034c53395e3137229d2514c18d01a6288c842888b0ff222043f28a23179a527451a4a0daa064baa3d0c04b01a60634a3e859f22e2222442992b1185d18065608a0d2ca5063602586012bf618040c682ef060e1e845148d15009628c4832888110fe2104833835d06ca012c518900d026e4e0c39993f10d5e3fc4a8488b720ad28a63008d15009628c4832888111122104429804b0e2228a4521957b069a465a68ac7a10096063430082ef060e04dc9c1939327e240323d0c6010096225c92445818dea1602290c3d70a41180602587a125d65354a8b917110fe419cb1786011a5d1e863978d5d031a0bbc68a804b0de245c444587f91b3a0c1c09287a103ae167ca5a47a1977e1e8460a4d9d99ae1a6c9828b148f0b1e140854d5d9a2a012c51e8d3babd228b2694c1d12c5d1666313894a831b0634025961f0b320d948ea917110fe419ca3786ae8b33012c0c685992c3e1bdc38b887f0fb234a41b082e32ac60e0cb578a47282a0c54350862704421fb452185790bde52045184d2980962dae51485e599a62f122ccc9f106c22a9a0c6cd151a520634304804b143a45c44458e1f1f8906366948d15031a012c8b892eb1102222c3f287f90b320dbc1c9917111161fe444087e501a61794a4e8e2a8b3328742948e1f16d60e4415f828b04a616645cd4d298096) (ReplayFast.packedGroup 6 0x1d41a58745026e0bec9c1852b8e4214aa0f9c66303e601d41c08e6f203e19ba4f2cccb02ca0564672466f8bea32a2331c1f319ba01d41a5866f2ab6198a337c1f305f6337403a834b1d2a38ec29a93e923ee1c8471941f380ea0d2c3948cdd00ea0d2c337955b1dc21e04623830705e607cc0a7858318862792623c66f0f023b8403a834b2ab63374b3886d90b06310c4f280752d0e4e549ff8e6f1fad279603a81d9225e53d42fe8c4d0ec5160e5648a991596363c0a085831dc919be03a8cdd13ca5d1c62383811cde237c18382f303e6053c621866f13c23b7c7c68fb920523d5cad2824328fa18d484449e580ea0d2c36c967119ba279462185f5189a3dac7cb96f9040651f24f2c6d9271e1d1403a93e92d6a22ec52585f5189a32b44f29687272a0062656cacf13e62a6455b96f90dd65b224f2d38f13ca1b0489782ad1cde3a8481a49e5927232b44f24ee78bba33ea144d687272a0a22770d38f0106022c18380c52c1d348600e8d209d9f4e942444d159a2a2b02746c6eb0dda2b9210dc0830436022a6f6c0c7244d33861c08ce09bd7127c3908d7699c329448ea8b851aaa2dbc20a81290b2e3a3266ec0750cfa0d2a656c16702ba3374670826d195934e62208d3892df01e4ad68d932de607444b749e195322adc55489e115950ae60e982b8997337b465c843f1bd53b06033806d1a813ab626a84d3202d2116b0b884506a23c0a002c8ed000a11bc29c4b6d8dba2db2751cfa709a23eba743c12306353a06035829c91e743f402e821511e624ba73fd27f23260a3272ed65100ea39666ea837c9c930b0c13f4e45a9ea1b04ba94e2f843248f2715d72125d22ffa6d5c1d72b41343e1778709196b136c87e812f1a1e48f21ffc6db07fd0a760f2829d1d7116a62d490f8831f36ac65a843b031e3bec0c793271c5d16ae6d585ab087a32d2479c6e10c461c3c47e88f3006d084e31282130c8d2d1e0f68b469c474ac486a93da979b1c3c5e64a3185ee28c270ec3c927bd383e37c90f09337137c4cd44dd83d21372629c5e718a5063634c818c943307a450c4e0d958a0d944ff4e0b966228545ac8b5128722c8205dc12f017529763868a5c9bab1d2433c974e86fb26a41be96510f6a087c80d81ef0e920e9c16ec2dd219136fe37591248da30db42f3817502e61b4262eccf726b60f2423e8f7489b70bbc62e90fd09b6084491e4d9d8b8e55f26bad28b21aa1c426aed2ed109e57e2699c5e90df64a9c8a8440b8dd6102a694d44d10ad345655d83d5156d31761778c7118ba0c144568d0faa8e4454985833b19af035c0a64c7185de48f487e8131025a477caa34c6b8c2e1a4262fc6152cea183262ecf1b09b7136c7dd84f19d5a551a26dc33b0672136c02443378e1213c419b4bf1800639241368e5c86fb0df40a4833697a715649084bcd85ee500a5e4c1d3142919c63388740975b0df41d14b758ba231ea5b6c6e10dca343a086c6eb0baa04324d5c14713552dae90384050a7508e602c823896cf18b4ad74b558c625a8c1eb8bd2968f4c4c69947e38a0e1f8a5a1c6eb224d2c7e2c88c5e960f174c5b64a5da9720444aa344978b9e125a52dd6a7213e1992522d6c5007928c628a95d0944b03f425f4133815a04ca3f6c3c30fd92866afe931d0d89285e1e196a68f371c3c1778301042243f4bb090930f3627b688a833c846738b432d823292e34c2c19f478b825a5aa2279c78b09e5246e4128d74897b0f541e98c10864347d439c86b31d3e1a3c190800487cf176c47783e7090e0a1425e46b98dca26da304c11d0c12177c13a87131236420436186b91ade3b443ea491b823a182413a871326b6121c04e87d48c13182408e85df23fd22be24383e12e19182613a8713023a177c318834b21024cfc30487a10d664b02402c5f50ade40823eac34b0cb91e862ef80af286918ce2ef80af28651826acc8309026225922f2c487006d125e2e38c1e84eb167c3a4811d24961d2403a811d03f2012c0fe86790de21c54440887f10b21f9442090670bca125c16c82750d32200c6398bdd2d5e2b6224bc69b0e6231ac24b45e58c6218e495d86170da628a470588af190d0836106847e859f121c1f0862d2a850ac62ef9355026a53e213ad17110fe419c37887a1100622bc5d141898d364be20bac17321dd047608e8631056209d491086a90c4e5a9c6f38ed11d3e11f4129867907b6062408e9171110221640ba87310e66166c31e92490bb61f5479182ce82eb45c443f906711021f940ba85e506de40e431945e58de245c443f90672bbe2224429859b1462285cb098a2082eb45c44408841031217940ba8b6a8bcb2e0450c8b6702e616fa13ac2750de21c5c43f906703121794b0f86af06de51ba13ac6f10e2e222c3fc887f0fb2419c44087e503120474158826313da1794304836f2ad20e4c1b786f1100a38e413a480581de0dbc51286339c7251bc519460988721bc438b888b0ff221fc833848b0c1209d49828b748c131c5c43f90672bbe182471c966f1441182644587f91112214c440879f23aa0dcc1b6926b03ae246c5b88399288e18422f2c1890c1217945e48a4710e630c22f2c189148a1794b378abf2d5e2f122f2c3750bc9182650c8e7f27dd0ac6402867903124034378871711161fe443f87d920ce22043f289710c120dbc9f395690726)) (q (ReplayFast.packedGroup 6 0x1264093876d116925de81481631ce920b63b980831bca3f947f581631cc24e3c44e80fd1fd21ffc2328fe68ee711e488f924d01065bac9c7808b01123fa46f28fe51cc2031400e849902aa22d4763876d029a4f048a6854128463f9a0a8c3291ba10146231805106960544b26445fa15a54420a8c46300a20d2c03a90ed01f642cc84a8307003a1dcc4b7815124662d3c74b845f2a211dce2318051069611e403a4463810637a40718977249a447c8008ffd093242bca628e69116a1dcc41684630116022444980c501f60074b0b8cca88c7118c2958ffe92ef020c801816302ba39a4765938f22ea21bc07e900112ee11c465449778ad63302028c08312ee014407e8cbf2006058c7348cad271d32fe8578977223e3ff402880fd2002020c65f80fb2c2e03146f494c5199600743418088999705349e0854101d63ffa028c977212a014473481632796400a660c607200932fe029909501fa224c4bb808322ba32b623291491953400c6f490011ffa1ffc7ff4c4d83b6302a623ced902aa39d2621c0031cc208247254b6f9f72058c728420983c2082412196c692ef1ca44bb4ad191263b82514ce5102aa3af24bbc34512ed279e7c58f891b923e1c3ff8f8c93cb42b42b949e19f1a058c725499f9c96055475b4127900240a470a902d007a0eac093499983a65a224bbc683011602249c780c5003a052c4b7c96f02aa057473e496f9c36058c76f48e78ac6053a467c1d71659232e1b194d0918b1774ac697150a22407225dc097013a12ea190c321142e19e446286270e1a4472462c70d0c4e5b74354850d14b6189c74f813320a10c8613a86310e26182431386792dba0d2c09a85dd11d225a410b83208207040c80d805900ba00740f5826101ae57023d0d0672cdd0aa66508bb504522bd2081c67f0552097c80d805905521e8412f901b00ba1a1486986272d4e01d424494f502061aaa3d0c5df118a406c8ff87a0918b097c154c8cb118a01d43a281eb0552098435686c4919723143a281eb04c2036c84084fc918b031c97948bf8b0e520a331c6d50cc51d8e37585d11b7e415439a866f91461b543f5866399fa46021acc3610bce05cc39e88a30fca2104ac183588bfb0b6414693a328561a4c25393568b5707f4af1458b87e64e722c1c35d10d510661018aa4855f591cb4691f7055d0e7e440887f1082419c514431986322b4c19bd17111161fe403a8ab70f922aa218cc3191596360403a8ab7066e049487e83812c3a3d0219bcac90b26388c5664319863216247a543198a820c647a78583073e19dc56884350bfa47b47a280d70396193419b823f1e510e7e18c85831e9e13942708f450cee2b443268f29263e1a4a18cc31909d2160a18cc6a10e46150447388eb0b061ad435b86771e923cdc56892f701e60c648f68f4501ae06b40e58f41073e106419b8299156e2a646de91528b0717a47a6452b8876468a1bfcb9d06de305a0a8c14f02a20074062909480f301e46c9837f1d32058c66d437f9b2632fc66142798d0602a2133cea11fa104ae09581d88307099c6864119858609e2054c075069619dc03a834b0e52046403a818327a60bfc9aa80cb019a006c044802d047a033c04d80a92086310c46e41838232032c03a80cd06fe00ac0a7801b0112025c04c834b03061ca403c8ea11b26330445f88c506d6232a0c1c07506961ca403a834b0cfa01d41a58119003602240c193e9019e030427e858b124e26644cf894713ce233a0c1c02b029e006c09c872912dd046603a834b0e8a060c92581188513177405c411980ea0d2c394811900ea0d2c0c1955b19ba100417f82f911260a246f596271886054403c428980ea33741c08e6f02320d2c0c1955b08020be444993090e4235dc62189e1205235447dc902d048e3fac96586c10d6e37e48189037093250620c7cf5f1eca10fc686418380ea0d2c394811905fe0be44498075069633740c1818f27d25a348fb872112b5063e69085828307046417f82f9112601d41a5818f27d214ec9dd85110866060c3378deb26ae16ac1c091d514a1063e08c82ff05f2224c03a834b1886063c6f5955f19c1063e73783811eae35440b08e7c8233063c03a834b02324e3c80f8c46823301d41a58729031e3374295974702323fec6c692068233063c2959747023201d466e8663240e14441444663ad1a0a260a782888a57063c03a834b025e04dc17d87450a55162e17d81371bd64fa49164289870227942c58b6e831f046403a834b19ba063caad8ee10802310c2d682892abe589c0a891ff0d8201e40a881a105220e0471e8a50851301d41a58deb05e60bec4bb418f823201d41448663011603f47358083203e022400e80c502fe031c1bf834b0e52063c8ea8e148cc70a242d68075060e0bcc2c1c14f12dd0a2608c8cdd00ea0d2c17d938f1c765d8478d8433047a0a2462185ad1bd6504c72291ff23f607647ac4289a71e0bec2d68deb051207ce25981f285135c046f541f38d820a4208cc1f302320c1c10d807505e6053c1c08e6f06961ca44f2956e8233198c03a834b0e8a07cc39c8cdd2ce24e3c08c955b1daa068462185ad0bea313414487630b0504663318861047a4e3c03a834b0e52310c2fa8c4d0231198e03a834b0e8a1ce4331901f0a6a19be73783810cdd198e03a834b0cc6311e39497468cc7) (q (ReplayFast.packedGroup 6 0x1f343bb876b1f3a34641648f6e89f33ca40da91ad1f5d12a679484a9036a06c47d7855f1d7512a622a8fa709a603fc7ce829b0d4203f4691806701f2373c0478f2901be03140608777102e1dac3e684a902c25bf429482c91c9e15642b281471ede07b417e895a8953119c07e8d2301f2373c01d8f2901fe037c0608d190c8a01844e2803321a612a4131868501463fb472784f90b4a061c85a49c5880a3acc24588b51c9d115607e8455138a158cb7e49c581fa348c794878b82ce3eb23b1cd231f56339c22492371f4914a67948d232dfa05848958e4e892f0d7434c83d70ec50966294878b092e09646ce86770cfa2d9489c95591dde530c9cb42599b3a09648b8888b0ff214a424b878b1dde2d923c5cccf16ea5494a6789c500ea0d0c87e923d0f6a084427b878a938b2dd46679525299e2bec4e2825904ea55624e2cb750b8a27125bad52524ae0964a678ccf0e66125c5b283f7a2e20db4440888b0fca1fe47578391057e05c4a8083f68427084c340952696cb173cab04afba8da29fe34080749357075c1b287f90f4a0e6467f945c907b177409a8cfa861f0c3c60045f783fa3a9a187cafb107a26ac53f830f16ca080c5dd430f861e30e42fb87f313d3076c3e445f7907a07f44d58a7f13d2328c2fb86eb061e30e41ae885516ea173c5f88c8e8bef1a6463d85df0bee22c4962825d0d8604c43c549e993563afc53f483d907a29fc4d5c30f18720d741b693050fe632842f3817306a920f675f8bd1061e30e465189e90d3231ec5f88c8f258a049441e81db135527a665186eb061e30e41b6835d13d2323c2e78c0783b60eea4f4cca317a20c3c61c836d06ba27a409a8ee707921d8c63d8bf185621a125e8cafb061e30e41b68b651dde1fcc3f888590fca419c3318ebf19461a6c31c4bbb9d7e328a187c30f18011ebe0e987ae861f2f44650830f17760b8c03a837528de22a442988a31062179c74290c719364a5c647883d268205549584bd194fe328418788731775274e37e8375126926ae7118ca0916f179ca2988b7238119c64e9946e861f1d245e88c8f061e32849a0882f20ce179cb2889ab2cae04b41a189e907460da433891a71cb92f467b389aa971b171c44888472b0126ae6008a7f06c24b7465186eb2ca21ed44d58b6f16ca4b0434d86a110ea32840b9937c96df0d0c4d449ab8b9a32823f1c1031bcd19ee28689ab2e1d16a62c487e289b70d143848075166e19ec2d484da966f46cc03a4acbabee1824b8e4a4f86de2a62514c64508010eb61d684951b1255c405241238dc21b8c09149e783a6174c30a49e197e2391a4cfc99f13c2342c2208d0c93c3110c2228f68933f3d8c683844d1ec925de6958fc28843487421090110c9a3e924b7c1d311c923ae03a838091c3073447d482d8bce43c23e8c6fd062a571487147b786ea3aaa3d7c5931c4514ae0af81670626436c1cb4477ac7244d2232c21901a5118e231846500ea14ac1c084770f5e343a295c52b08ca11dc3d78d0f0d0914ae3d78075180e2b2c2328c4f171a08a41b792c31f4511de3d78075180e2b2c2328c4f08ee38bc9618b8d04520dbc1c08fa288ef2cdc23b8075180e2b2c2328c4f273e1fd433e88830a5511de03a84768f5f01d460384652a662b2c054834518a21c5c44587f90f5e034c10c8b370586238412f8a4e8f5f119405483450d091dce1a280a88a5752cc628447986ea4d9a23bcc0706da2f42232c67708c731445e880752bd2301a22fcf931a3e11342208d1c810f006c0434297981e0db45eb426d9ffa3e8c7ff8d3d1fb2010414b843f048e46aa104c5e9262d06468e38b0e82a301d41a54053958a0db455a405180da025426588088073020c2318051061600e4077914922b60544029845f08f24f2c04480c5003a11940aa81911b9237dc6f88d990652467c9e08dd11bf637cc035829704861d4c0da84d1087623ac890419188ca020c231805100720544029845f08f20224010801d27960324062915b229203bc1858191041214ac194814d0a8209b47c58f8708ee3e22136c26d1ad21db43d887531f6e3ed40758fb28ea70a5c1218e248a57118c01c815100a6020c028845f27960314064847901120074010846502aa08248ad914901de311c4cf8edb1dba35a424c81e0841311e43a993c1086228a44cf864904111196041846300a200e40a8805308be11e40448021003a4f2c06480c522b6452407782bf0006392c73a8e7b04da126492781e11cee1d4c218864918864f04514445f861625bc4f0832916de0a5c1218e250f5e1ec43b587d1059237e40b1800280a7014c84a915d22b6117a0a8d15b2292118c041938f08f211940a882ff13cd05469c7846508f2456c8a4803900a20c2c0418151052e090c71287af0f6e1ec43b5880f0fa20b246fc8df31bee37c484184c5277e15048ba42c981de09b48f181d105910546232847922b6452401c805108c6020c2958151105a25dc24c877292ef3edc818832902ba3b72416d0291f6605741948ed88ee703bc07281e10c1640a20a8c151210514ae7da902d0652057476d4477893246a40f0d1830a55049e1dc89a6807345243b9882d21da03ec859808b212a00e423b903102c639ea01cc97708c601444b7832916de27840f0806b0072020c2328127000639dc3ff8e7c824f13ac0b18df9011e) (ReplayFast.packedGroup 6 0x10665fa814116ed0a1e1438b0e8813551486143df86965152168c3ed0bb6168cae3813523be22b43c189d105a239921e2c67d1d7d0ede09481d10f210eb637c93e08753188c323405b80b60a421bdc5d90d3a1f5a197d4f50d550b26b568d3c853f2c841b68b30850f10645dc42558e161c1c34241dd83ba56840798398843708a400941f78a06202a0f6cd310c9a58ec40641c394a213046ef843f20921cec82541bba01653020c5d23d042e084471782ef0cee343c0c58d6f0f3626dc3169400831748f410b82810d6e4c745e68f808313582c6a44163a586004a0aec8930435054e3418074824f18640c440fb86c60b0c1b793e081eb47f41a040e9805600c44dd40e58196071c0918036816f223c0dd87cc814b136422a40678e8a4caa023c6850d82197a01dd423008e126452240139e5202940098d2300763aec0aa889d1c9d00ee0098d23014a00ec72781631f5a48ac8cf8faf00ce11d40724067814a022a01dc0131a460294437401380ee05840b396fd1c9e3eb408884211f5e004c01d856311ce053452e80d9086a116c072403b802601dc0b38fad08423ebc0b08e4f2dfa3e9c75180fb007602dc84985190a663e949bc804103923e8c7828091036a04440748067060207f407a914124764bd46e78263053e062c8db40f58756010404881b501d2019c7ce8299037620243fe914d007a0f7c20d841d0d3215042a4854b029e2d0c185834f06f502de0e480cb1f5e06d408880e9030e0c0409a80f50ab2159409380b681eb053c2d78709067102de03b93791f4a3a8c7d381110a8215642b280b71b9e015c18d403b81f601dc0b38fad08423a8c0098faf036a058472796fd022203a40338529029a1c3c2a085592c0a00ec6e7809700ae24f404b8fa7060207b487391f3050e256c7cd8f9d1f4a4de407a8294807704440a696050ab21c3c7828faf01d200ec0c58153013e3c1418081312cca05740d3802f013a177c7d483ad0c8610247d2415d83da269c4ad83c51f4a0eb47d4415380ee424c7d785330b464de4a8940fb80ee059c7d684211d46004c0b08e4f2dfa03a40e181531b9e03ec0c3925481f758642ac9253022201dc01d85410e1e02647d3830103da01748d3895b23e63e949bc826313ba4872009c2ef002503d68a6921c8027004c6e7807702ce3eb42108faf036a058472796fd022203a429491b124a659c447380cb1f463c142a08fa71d46062c07a843900fe339c9bc908d1f5216e403a8a9f155e0dac55f40f59e0a3ebc05b8fa500be24b41d483b708363ea440385b91032120a05bcf051f4600ec0478faf00ce0eb490e8fa9229a5d8c4048f9b054e1a2c7d840138dc61b7c03b81671f5a10847d781b502c2393cb7e811101d2019c052805701ea07240e18f0505de59c44738013016e0bf494992910a66168ca32937907f5004e7518fa70a8202447d18057012e061c0d0801303ee00dc1d480fb083645344048299054e3e7435d8fb081f7029421c8ce726f212c4aa440139f4e02447cd829f22665d8c3be8013002245343e182550836098c67388a126f103d61778528814b029427c40e58c0e3eaa052d1ad01f63ca40528fa70ab615ac2548fac814b03947d280f51b9e011c1648fab09321504a1188070ed6029207dc0e51f4a0b247d58d2301f63e9cb7e855f1f5a1ffc2b08dce81f7156c2b5900e81cb0b247d580e5099213142398fb081cb03947d6911f0841039607d845d0afa039436f86e5018201540ae8577076a23f488c415d81ca1b7c372832f023615acad340fb9e523e8c2338d2300aa03ec88f8fac81f7119c69180fb1f3a0a642b08dcf011e1504072848105923eac06280c102c605747278ebb0ad644ac7d388fd00da0ea44cb456181ea348c79484678eb21e2a072c2c91f563ca4072860b1f59029607a8dcf014a3ca2072c4f90ac23e9c3b18dcf08ce1fec7d282c91f56126407d8f9d090222d47d8943f10521dac07248b580da0b247d584c5093222d495e8fa2916b3ca407d8f9d011e12041648fab01be0a640d987748ff7447c233c4f91e52348c3ac91ac814b037c06288b508ce02923b1c4f901ea10823acc55f02b63aea32fc6451a31108679484211a45158627c80c90ab61184baf92d089a711842b085571c2512061648fab09023eb43058f288953057475d446788ce393a240c4a908720b247d580c909a6159c32f8fa50ec626c407d80f51f52337c7ce8dcf01ca1da43fd848089a73ec426984f99f5e0b247d586071e51134e1648fab099212a421c80df0192031492e96b70ab63e947d4842f0892025424680331a4603ec07a93c11e523e746e78ebb01ca0a6c03481b10eb112a621c82c91f56339c7d3843b203e3e92072c0e522ba3dba239c5671f4d119e0c3818b12763c12164c2c90d6a3ec2164c0fd1a463ca42338fad05923ebc210d6fd02c2157c95f8e4e8593119c7d682c901fe3e7435080fd1a46019c07c8dcf1e52031426a81b5275a4534239842126f203f406480c52dfa158c90a44219a463ca4b7e81611c9e01242a0856308423e9a233c0fd08bb3ca40b38d2288ab117444a42c981fa348c794878b08aa3e9c26980ff1f3a0a6c07e8d2300ce03e46e7808f1e52037c23384a909f21ddc3b582c900c200ec32289c521a6098c0538fed0916393c2998a288593023c6918067102e)))) (q (q (ReplayFast.packedGroup 6 0x90c12281d91a7210da0a2c38f1a09030613683f50b460394286814500560304065909502964d3c21380cb0056052c1a5847e828b19e423480e5042209b41f18f23247e5644212942b02a60514129846904da4a5c90f850d160e50dc0fe83f30792039435086890dce1bbc1ac82750e2e21fc83393dd0e2e21fc833873d0706179c5d9435989f229f464f835917fd13e618786190c76215c3f78651055213e4280822906b227fa280c359144d13e655a92e716ed0516234821104da0f8c791923f07ea00dc94b921f01ca05141a584f9103e0314280481f9cce593a27cd2970bf905161f1921f0cf6168c22c8dad28ca0514b3191630d2511a613683f507c64cec490933b252e09b41fa83e3243e47bc79144278e0e5532212c46904db168c07282632742529c9a984f90e6e265c17e84271ade268c4d0834b13124b0c8278425134a0e04136881f2bed26968dd968513c9268e9d08427294e265c39b963e884f265c14090b30d82487c2d1847b084e1adc8bd49a185fe4da24cbc68301ca529c4cb933b0696168c09b85610601265e16c93a126764d4c90f94a70b460a4482991fb08f61094791895f806a18bc12e867a8d8712ec3618d6e90f32ce46668ded10f1179604e85e48cf71a44b698694871f380c22686ba81cb1c3c28682ef05424acc1f4862f0c5a265cb2b867b12be051c51880e527fa0e3c1a0916324fe1a4a1c7d31f071e1a4a4cbc50d256618b431782ef07d20a840978f232146030406580cd267638a4716939905fe47c494d467b8a1a4acc31682ef07d20a843879657132e00ac0a3944b0cf6168c21893b501b24c7c93f8340932f143417782a10e1e0c6c04d8d6f0d6e3e024afd50d0635145656281d713fd0bde0a3851505ee28c438796fb258d0bde17b81470e1e257c22c965892bf11b417bc03305ee04bcbae42f7803a14540a382f700661c3c4af89a3179a2cd443d495f8a2a0bdc4af95231631257e1a291b4925f581494d48cd8b2632222a3cd9f0a8e381240dd687272a0a2a290c11b124a5a348fb892e880f206c369852082371434ad3811b0aed016e02d84068237046c466492f91ce5802466c515006600744669298924b143494c8577128a15d2479c64525dd239e00e80212c0e052a46ec08b01120324b8548cd8dce19045b548bf8b3a164c62448b58c4e5c2434586729143020c8dd82909137494c895814b2152068a447d1ff093d21be1ba8d8290db3efc693844b088a3ef21d0d3ff272a0e8241ecc991c56327a414c70d1199207e08e971c90331a14354977083db0a940f6480d9cb6350a405c219060120268ae938f2529201e2068d968fff0d74a8f47fd8a1a2cca0afcf5f1a0a057c75447fb9a1a3cfc1238f308d77380c685844b1eb9157e1a286830b4a02a2076c1db03a62812070c0e101da039c65840e19a1603846e1455585de1aec2aa855f0e051f368a4938f25311f0e9aa883c8f5f1c1c17d83b91c324fa4a70475b858601fc0ed82510eb646323c5c2ef068601d4b28870d115a3754aa346378d3221642ea83d70c6e45f23bec21105211dae1ae934a8ec7086491c418b868a062a3a9c7590ea650b23acc5e7183d1d4e12c91711112214c4408dbf0b3e59cc5e088410de225e44ba94152176499c153834d2d4221b4353948f091a16fc60f457f8dba14343b9872a871b1ccc2f4857f07191c2e37a87151112214ca1e95050bd241cc35286a32afe183235dc3451a1d1ac60ed84768d570c04337c8f30c3e24ba07dc6fd01f500ee21d803a81d30074074466382521eba32fc6f5117d188e3138b668a431754290460b8bba4dba2ecd6dd219116e6016881e80171ac4005456b81362372238c471211d159637e8ec28ac30bbcb4a454b8b3e47aa294c36f282913e62d1954e871303041c444c98b26206c1eb9462866f1bf4878431980ea2adc18c836d15510c6618c83371552152c03a8ab706ba12c415e8529158e1a6427c81fd09922b246c785d50e6a215433790548a971d149254529866e556c18c44f986320cdcaad84b1057a2b1c34c833724722a6437e8075156e293c2648acd126a0d7455444c986321bac37682bd15924e74322892486330cdc18c84b1057a1a645638745244a2b2403a8ab713e62b343688aa8896319f419b431980ea2adc4f983370e8a07442e9831921f62a6425896c8863327cc2e98075156e0d9419b857d0632118ca4584b18dd619f415e431980ea2adc4f983370b4a2b24376831927560d1452744a986da198a19bc07515a62adc0ed8336800f00fc003875289332f5c52b8c0f0907075c23b42bd97aa26844d28075159e302c1b6835d057a316c37887172b625054aea888b09aa06d43fc918b058e0b043be884b1c2e1a1215ec67700ea302c1b6848309320e045c8874506ba2b3c62c95bd245e1f6c3af87dd057e1f9445587f520724beca4e82530d424c2414686c5057a03e4259954912bd12663a28075068a43ec33b8d0f295e15f46c086f9189a096462990f0890701d4605836d159e2cec77787f120ce52bc37c8c530e81120638482ef068a43eca9e923918e204c423ad1df113647ca0fbc831108207da16ed651068643f43da8103175a0e9c096826b05b911ce45891170521119e027808b203e28921bdc36706f51176961821a88ab0d1438482ef2ea2484a210d3832b4d) (q (ReplayFast.packedGroup 6 0x9d42c08b7d29362f02134c275015e08ac304811d0e26304c1ef8897183908b6116811c84570474115822d84ea1c4c1ef422b815e1bc438b888104b2056443f9067013a359c304822b163e222c3fc888910a61f64a5d94570cf215bc89a80eb173108ae30482751c3e45a45ed41598c1209d41ae86f10e2e21fc444906710a6056444b8d5522d22f920acc35d17b20e345ed40af815e056411582690cf208b2134c699291e0f5c3898275296621fc3ec945103fa0964304863125d60d74b97835d2b320b84add8aac845b08ac0ac80af04b21a6444b88c717d508ae94b811c82b302bc34c8275023a02740ac838326a650bc1e48e53165d056613a81590ea602ba0acc897015f09d4304809d015e2c945bd80c11822164438d887f20ce387ca378c14815f047494b84390cf202ba075c7e506ba0dacaf995bd207207741158390815f18240578b9706de50542f38c60815f18242c8871b110221fc444884120ce214c0578b9f125224ac5cd93b921de3e44958966f0d4a06e4b1b40af8b221c6c43f90670c120dbca3780af06ba2f72057c59124a1029e2c3871b1112214c2f483e510fe20e4a828761054e153c32f95e1081e207204ec0a7015e09d47b380eb015e09d48b88881014e027434d82630c621ba403781fd28a2595c1a182ef2cf605641f48a5c82b351dc9e68a5e81d702bc13a830b0de2029c04e869b04c618c4075965100ea595c1a187b505de07f4b3d821f0872487ca28907914ba004c0ef859f14e21b4c30d95050bd207b466240eb815e09d47b380a6815f029c34d82630e2603ac0ac91711102216411685dd0c6204d4af181fd035618fc05783c912820b44668422d814e03ac2ee82630c621c4c09a80b92bc5056607580a704c61c4c080c34b11d103ae34d86f104c640348bc94e722e221fc833809d0d3603ac4f780fd8eba17fc69740eba2e2222c3fc8eef2da9029e07e827504c618c4b289657068607f4b3d812505de029c12c869b0de245c4975907928a222041af86d31062428428f8a5d17d5029e12c869b04c618c4053870f01fa594403a96570f6a422c0fe967b024a087c1b481ef01d651441af859f0e3641dc44086d31062147c5f580ff885241b207ec59f01d60d7c1b18aa701fa03ac38d888110b2098c9cb8679225103f612c869b0e2603f44d6951881fb096434d871b11023b24075836301fa080c83b86170da62ef444082590d3618f41cf8c1e81fb0c6431e8aba814f096434d82630c621c4c13a811d01fa03fc05386a91bce1f8c91095992d0e568c09892830f9e2a3454540ff84ea1c4c1b1951904b21a6c13186310c120fec25e94972c4503f633c80a784ea182405380eb8de2096434d9178814f1a6c3188363014e51441018a94814f308c44b8c18813b1a6c04e820306ce4bac0c38a08813b0d9c34d85d31515021604286990de217448069178810b02145088b2d119e418c15e809d260a2c7204ec7f5110652cc33c8b60810b1a7424594d713710206a979761213101960c9883f1a2d010e072834b00860e0c072835880ab29840eb8c1a8087010c212838301820394653806501020af45258055023a1a6472640818182538c04e8db907060394131808109ae13f407e8879199a1df41de8f22810315040408f4880cb10946dc804307060304072854104c63d1c0328f4909220154040c0811e8a11040758f4b1d2a3d0a040cf4901ce023c0408f431672493c22387691e9654dc2b1855b1d16567c7528f4d1e6e3d04034822c81030ed4a7040659e8e10946dc80430706030407280651e8a480407f959f01fa0a447a08d0100ba44ec7a1849506fe04748ff8c41183614c422595d880cb3d1c2128db900860e0c06080e52dea10348ff85351e86333424a8055857a047462040438a820394060838301020d2c1ac8e37084a36e40808f4500aa3d1c0ac83af0086098c28c82691e8602147a480e70922029c3b6914d00ca5d2c96640858696589c04283f284d336e424a803b1e92589c6f6838702fe3d04713837f023a29820acc34b020b00c4015801d00664d9202ac0e5070602041ac834b084a04047a28db90182150428c805500665a346c58f4300763d2202ac0e501820e0c0408359069610940808f451b7214342a0851900aa14f47a1803b1e9209a407e8ccd07f501568fb8327211a015496683fa82030304072854104c6158c2ad85790202480407e8f7c82033d1c7528f4d037e38dc08280691b72010c0808f4901ce22642488293014e1db43c3814306f24914a62408187060304072850d2532056421b8573080a020221bc0c125325a341c1850d01ca10940ac8437029510166e283b509b21014030806f2bee544221bc0d92c4e4ebc040925306b20d2c080ce271c6e3d247a68db91de604047a340818ae602042ba41598706039421b81cb06960d6471b8f4b02b23a9221bc0c10a1a17ec272843724be1a1221bc0e501824a64b469232884b0e0c82980c101ca10946bc8d7b018a10dc895845f06b22ce41fd445f8a6611fa21bc0e506951096072834b070603040729053084a0d641fd8b39199a109e07c9200884b414cb46925b018a0fce0a58f7c871f030403a4383826a0e0c2ee81a4870704d4060807501ca03042ee95670696494c0d5804f1ef90d667d0811d28f905160a28e03088e1aea136c45f12ee) (ReplayFast.packedGroup 6 0x3b12090c185039608c43838649011e024c1348ddb070207140908dd91e2a15d494e85a7136109a6165826905650b2e1b791a48567248c1b6891c84d3023c04983451bb108c61188091012617a437c8951282225f2118c6492cfa072c0c2823105661cec0498f3504d2181c7ea42b383960614324967d0462066ca9e83808463023c0498ddd0c9a373411891871bb508c6047809305a21534b0c8d94839706140e580030d0608c4aad8ded0ef508c634187452102589a0e5c68d00061d147e68261006a0cbcadf4185830a1a2c0c280030122023c34681cb1b6a09a411841cb8396024404782691b460acc3028db28567024404787291b4d09a626b84a701f21a0c27e41cb830a1a340018091011e072c6d882318e8a1b147e691988397061434680030e8a024404786070d8a3f348cc8da2830b061400187452ab652ac8bd41858122024c786809101263bc430386b51e15047e33b88d680070b2c08f8095011e36bc0c28d9b2572067400181551b81047e0e582cb011e0acc06d80d909c6137c1c282d70666061408f8121090a1a3437382690e121c1418e88d720ba0cfc11842b383960b2c15982d71b4a023c04991c51bb6556c049808f1b4a06146ca8de10af209a46ee854d05a10b5e1658da505ae465414642d78596072c19342b383960b2c047868b05661c1c38487050702235cb3e905d066608c40c282d68667072c1658091011e36d41998db685671a2caad82b285af0cfc18e42b383960b2c0478579275e1224767803305ae06148968269063a0b4419f8e051bfe151c9e382a7109a183421d93c7054e2134417874524961a0c159899c867f0b44047873b1c0e15346d0431d811e37ec6f98d990a9a179c4e042d783960b2c048808f1b6a36dc39d8da9063a369a0e5c2cb0122023c84e82d7018a03640e381cb1b5e3abc0d18da31b2217d4ac485a72a6e056c65742d785963dfc84e8daf20d6047c9e480310dce17ec047809501b613a4272862705ae235a199c73b1b510c9e04780931bc6378439d8dda85af380411d8dd285a325f41b6895085971d14925825901660a9c417884d056626bc4c18957136a0d7437688750d3219f44e642b38e8a024404a85bf0bce211c45482b3128625e4a3585030c96248a159c091012a16fc42487eb0bce024c8268f611299067e3a2819e854f02440499157054e260c156d04d12ad0a9e8668091012a16fa134c1850af21c1c3ab857b1d9e0364090419f833e1ce2118cdd71c22193470241bd920a1bf4af841b792862474a9888e2835b054c4ec85c70122025404780750b7e21243d281ad139606dc4de80c1252e245c46d8367254506de0a989d9012202542df88471152210c41985e70b8e140c2c9851f024a595c49f946b12cd06b60a989d9012202542df8841109e210c41d85e70b12141c20486fb0cd21c442a8893f11b605541a19665250e26f2000c1590d0a43f402e82ef045659941188159061e1bc415382ad0e2e22243c7800123be09a477680b5223647f419f4001acca10e409286dd11ae098c15987370a6e15f44cc816902de3d0c09d80770d661af435f84611dae3cf479b8f45053600048a78013035a06dc0de833302fe3c42159c7390a62167c40242ad82b20c3c3a483a306d215bca0a42a7a1fa59940ac830f05de14d41f183ed24f609a4827898d2bd22582134c085183257a45f0423185de32d2115c02b0066413c456420b855a286419c41599a1e1d1487d87091b020bbc91e822b07fe0564aad909282b31c243a290fb247a08ac30b90fd024a36042be820b02b108ae177892f17a627b2105d23d21fa01743a290fb0e121a0c4048d8108aa136c17786e107fe47cc08881490ac6424c95c8ef9034237b473f8970835f06bc0da8f1682b31a0ca578c49293230fa099c1db256103ae44587f910fe419c89a90de808b18c43898275023a182405780450bba03ac34c815900864d5405182b307920fec2e8859b09de04cc38d415981d6027402280af04162c0442886f102b1082e13a86f702b221442948b2282b3047451585d10d3217741e984ef0e2e04ce44088210942027caa940eb813a182407582cb013a09d430480eb16061bdc38b887f20ce4f9c59240eb815e18c438983fb023a1824022827526aa028c2ee86310e26010c05780eb0b663e62075c11d0e2602bc02282750c1218c4021935501460acc2cd91f72d1a0c9c135868f0d2a1a84129950518262f6c7188b9881471444287895f026600da022c045112e02bc31883db008a0f5416b86d30b221c6c44088590c7608ac44587f91112214c12c94970e62077443f87d90a061b5c304809d1736028c30484ed0a5217b4ab490b7135e082a051c2d70b221c6c440888b0ff22224429887f0fb21b5c367860901d656ec5554045845602bc304804518762e5c0518bd926622b52051c59b0c122e5c6328de714de2f62022c045015e18c41ed40458d3208ac12c811d030e02742cd885107a613bc655871b291e056444088871112150442c8821102a214c1e5863f0936128422795f5099a038c02280a324b2108a115c259015e182413a87132a3208ac6088b7d180a1a6411886f709de394c38a8c2311022084413849a8457182413a889718060b5c2818c14815f09d4057822b045a56ac134950f10fe419c3048275054e2deca4d8bbe854f))) (q (ReplayFast.packedGroup 6 0x256c81e803680c700841da807505de48340ec81cf00c60cbc19f4063817a0ed490682ef00ea5d5c0308062817b0ed490682ef00ea0bd405e80db0b1a5e2c1a042f5876a4834177807505ea0cbe06d858d085a5bda17ac3b52bca007401582ef0862187c69080e506b64e0a0e7c021076a483417781cf2c220bd42b492b2839f00840e786592b39073e01081d9028e54ec1da920d05de01d406781cf2145076601083b5241a0bbc00f802d00620764315893d03de10cc4d884312486484c8fb926d019203942ed8e9085eb02f406c814c83b3007c1da82ef03b210c421783e919e5076601680c901b2266a0e7c95b00c7017c91c95e28043018c01983c100420bbc0178035136e0efc96c843501b20534064808b248e1c2434286470b660354106406380c601d40e7858d05de0736269842e80c70cbc03181cf064a0d1417781d9018a03640e6808b085e22540a2850d2a9633bcaa5815b1aca181c6b54277949a578a0ecc32f039e0c9490682ef04ee076498a857483b309dc1978345039e01d40ec95e311260daa0ecc32f068a1434aa582ff271e1b8403181cf064601d471686470d0a464c93f81d905ea051403896f884ef073c03a8277085d073e90682ef039e10bc21980d90cce19644df41cfa41a0bbc1ac85630aae0d040e7843101b621ea1acc063065e0d1403a8359067e033c21686851632097c0a288f101a63e821acc08b01920cfe089843080c7480c92180630225073e17785632e3219b4b5f411385de42942b486672d7d018e360833f00ea38b4921920305de0d6403181cf038a044c1bc835b006244b21bcc0751cfd044e26c833f039e265403a8e2d00c60cbc921834505ea00dc08995e2839f0cbc19f835900ea38b49219203039e0de417f807105ea49fc94285df2c4d0de65189690839f073c03a8e2d065e018c92197a324064834177836b0176196494941cf85de073a1b5c32500f1018e197833f09b20d64901924306d6018c47d8de680c70bbc1bc801f064a0c8c03a8e2d06d25e8c1a2837f00c60a4409280bb217e16d4aa581d91b965be45478a8515062b844f5437faf460bfcb1383450a4e46ba1bcc13103450dae00e912c86b7157430f821e86b312cc900433f867e490c90182ef00ea47f4b5f856901490cfe3339242865f4834177832f06660bbc34284330862033c3554333a41a0bbc3a2867721f610cc2b185570e050cbe85286590cce4b84aee94b9039215a40a64327a10245ea18ed30910350b5e53e887317fd0b460ed8b2a859732dc61942a1854223b2159c18913624a3a156c3490cee058a153d4a3153d09a65518aef02823aac2f486d722d508c639481510d0a1904af283fd0b69073e26c84d32e09072e06091f9018217d40b981d31dfd06f61b18126835b0d9c093419783ee31744279274830b19e4187412180ea047e33c8127061d02561c78042812717ac351942c8123174c0e785ed0c1d023e37881cf0bda58aa046c34b0025000e00188810359000e0de879f0242000c0468091011e072c232811f032e084410b88ed030a07f43f2809310b2000c046809507ce18243c185990792318c46b4095908204841c580030e26024404a804312a24aa44ab419782420e2c00187132bc60484048808f030b049409a88c306ca06140cb41cb84621f9404987c70242023c08f890926fe238a049c1210122024c0e542318f8e0484001808f0126034c0fe811f12125454471411f8fca047c09041bd837a0254048884124c61f9409080930559072e826895c837b1f940908091012641344a641b787921f0a090c121035b45c4001412182424b7444088410fca216400181b72ca209d449b81ad12b906de0488095036e16fc4ab41b7800606dc13a81ad126d06de93d85c503fa1d24048809501260d0c1d1836906ae0d6c39886d50dae18e42e089cc835b02440499264833f1c3408a83c3006d04860018091012a45c444088410241061646185cd12ad000e0018091012a067c46985bf10921fac0c2419f835a067c1b083651285067e2e981ad01220254047819f130616fc42487a52545067e0d6926b054e1e720cdc6eb1fe5061600181ad0122024c461904d1191047e04880932099000e00189d9000606b44c881db023e245c04880950b7e179c2d488411396213c1c18f611379047e00181ad1322024404a89d911fe0b0c2df92e32a55000e0d68003068a000c08f8091012a023c6f782311e25000e08f8003012202540478381030a066c48e836f1e32067c6fa419b8006047c0c2838101220254047836d1e3237d40cd8e791ea60244049904d0fd2211c04a81b70b7e24ca0dbc091012641343f387dd06da1bf41718600830b024404a890b1286248c1af91650fd2211c090c5bf1305047e0018091023e178c09081851216250c491835f22ca4624a3541858242047c2f18003012202540498185036e4134af887e90d9e1bf442385c3126506160488093037a2422090c121023e4ff4384808d0122023ca9e812d068a0bbc91c8da7274a23c48734121823e4ff40488093024206141a28f06830b250c04880930702248c1ba8f088243047c9fe80910126076c778411f811e024c0c281cb023e067c6f0411f8242047a118c19b2a7904860c28121033608c4165953d056508c60c281210336072c049953d07023cd472f925302aa) (q (ReplayFast.packedGroup 6 0x566a030c70905de01d4030918506750186384872b004248f4177830300ba0cc4088804901ca24bc2ac81390cb621ec84080c701b613f450c40218e120bbc01087450cee0c0403a86c1225e0bbc1054021801a19f401082bd0e120c64177807500c216348fe808b017a080c06587450cee05642408cbd012e445483d82b727324a54793911b1b8d032e006867d057a0c6405e820300ea01848fe808b0e120bbc7bd8d3501960cf48ef805d27e5032e33e800d057a0c6405e82031ef6434c456807500c247f42c680210e120bbc19881c9246a004c93f82bb1f963f8c0f280cb019a475c78e40cd9fc60c2c7ee94f303da256c1d58fda819710c40ac864d1fb902f603a806123fa1634006867d00421c2418c82ef06162c8c58980cb03fa434c05e918b0fea1ee41258221067a072491a927f05260aec7e58fe304ae07943e087b1046a221432484311fb9032e00686d9252902f6006867d0cee056404580210e120c6417790d3222a0ccc04bc33d0026072412388250311018633e870905de40ec19c40239e1e3f2c1a88fd8804301d404c802d0136006c04b8e2d128e243c821821f1089003e2d980e50b690036011834500ea0034010800f00c2224c17f849f09d602f406e80ed019a3e8477b871b04b222244298c5f017a01d40118345001e003403082ff01ba03b47d080211126127c17780e901961a1417a95730d82084410b8d6f006d032e007802101d2008c03a800d068a018417f80dd1126127c8d380cb019e38b435a85fb0385037606a92992a9503360078021001a008c0308893093e504c03a8ded0d8202f49ab82ff01da5be40668675261621b47048cbb1abe35b49c38cd4819b003c006802100460184449834500ea02f40768fa1093e504c360962726ae0bbc34282f529e6085c6b7828d13ae49fcae681c2817b003c0118345001a2504aa5802100c2224c24f9413041a11ac19281c280c3003c0118345001a008403a80612a9602f456895e3093e033406e85df111d0376360825f23fe0d1c8fd8dfd1ab20a4488940cd801e00340108023017a2b441a280752bc6049424f82ef0f5a037407480612a96096406986850d8247fc06691fb0bbe13fc14880e2817b008c1a280612a96003c006802100ea03b4031815d017a127a076c00d0042063c7af8f652f4610ec7b440dd801e003401082ef01da037424f40ed804200340118345001e0184aa597a3017a097c2fa8021001a008c1a2800f00c2552cbd180bd00ea578c09682ef0f5a1a1438694130d82033437086730646070a071c71b110220c428f8b412c465372066c70d05de1b9c96c865b0ad502f603a818f1f42018c0f9806e80c3003c0118345001a008403a87812e8e4e3c24f806101aa063c7d08e5500dd0186387850d0aee11ac2b8400f80460d14006802105de01d42d985b5045e03949c98061060e4e3c298806323fe003a031cfa101a60c12030c5b30b6a190c1f48684804700340108061199a48f487e805d001a008403085451df2008c65c809700c608e409a85ad0cde0332031d23d00c200340108ef90a8a43f40118cb900c60bbc40580b30179018e8fd80f9294a04d44d94023800643f40118135013e018c071923d00ba003401080610a8a3be476085ad0b6a1c3c33e80cd04c64ae433b819d0d821ad4985855502b25d9480c8ead035e062414d807f22a5033638782ef08e9008e04f8063001a008403085450afa3be491e80752df202f471780ed295a5d9413882c304e619f479785b329ba008c33740bda1fa003401080610a8a3be417791ff0a624d0c2d685b527d619dc3cd4063a47a43f4006802100c2151477c8063019a017403a8ded017a16cc7d085b50cde039417a40bd85de1c249f48677022d018e87e800d0042018477c8063033a0034010806123fe3be2031c1a70bbe37b2030c8932479003605e8675017a1c34006802105de01d40308063252a017c0888e190a5a1b9c11992d880c7008405e806105de1c341dc806305de008405e806103b21af40dd41d985de008400680bd00c249b419483450376407c03a86bf2bc646d419f826d2df106ee3d4830680c75d74183406184560d1417f80610e1a0bbc1dc88f3055e06ec03185db0d6653cc10f81d91a8d08ae030870d05de0ee44798657045653cc031803683b303942d940bd804201d40ec80bd0c8a19f412f80d31f420cfa1acd577060d06ee03081ba83b3344405ec685068a1d1422a910b1a1d003601082ef00ea407c0068345017a076434280d30c82097c7d0833f235e0fbc03c433fa03e46d44cf91ff0a6a12bc85a432f87723c8c70c41d983b202f419782ef24da1c3433a8e18865f01d419786751c750cbe02f870d05de04bc296832f068238b496c432f8e1a0bbc7cf43059f420bd6076809d28f9076605e8d08839f4dc411d40bd801a0d1405e870d126102f600683451262018417786452426191401080bd00c2477c10f95870c56176c8f48672817b0034322806305fe0bbc10880bd2d1a256a05ec2ef05420d1407285b3240d018e030802d2c8e087c2ed86c2801b0bbc03a80630e1a52e419d8e2d060208dc38682ef001a23cc17792690455018e177806306761c2449896d880c7407c177806312620c148da847e80c70bbc384833d222a48e2010c1cf03b200841da920d05de01d405e80631c5a) (ReplayFast.packedGroup 6 0x324c1ae89d2807f45c409e830e805300a45ab803f192e1a6c00a8c2b027a2bbc5d78203063e0dbc07d87f302321a84129885916ae00fc64b82030d3631ac31c4029861e00a45ab403f96ae19f41878029a2fe2bbc00a8c2b1dde2fca00ac153002a4b7464b4015861e00546408591008a595c092871919250056022863106860004b28400f983e179c0ac8c25001e045c3108113184652cca0a839f09fe1d0c9598d54801f1d640ac8c250226308c55d94b3285a505444388890d420da4431878f1d3e355402f870f002a07f415580d318420bbcaf183410b3e049409d800f02d60914a22401582561194610400f8226308c0ac8c25157650b43528093282a2f041bb897504b21be485e926701e200a43d38063101e098c007805f0a8252cc44387bb0c9e508c8c7824f007e110c030841b291e0054107405f82b230940898c2315765054a168bc106ee52cc44387bb0d4a024c13186f904b225d460e95ab11ca42f40788081001e00ac02f864f082e463c12781fd007e034c0ad8c21261e07fc285802280bf309455d94b310fe20e444388630f7625d466280e30dfe1424285815b044a017c128820503fa034c61041598eb2044c6118abb027a2df41148bc11aaa0b8c3e8412b8226308c095815f0c321cc431c88570fb205620afc12b16fa01146128113184618643a28259198e1a646089081147e2f044398c1e82b32df45e08abb1aaa4d9a095c12b184a04f6341800a8257044c61186190c621bcc08b917119d6220460888590c760f2400584f719ee307c6698a3e822f3084593869b0226308c6c28aba822719dc08986751841044e61280f9808a03b633c800a81d30fac1d440e38dea154a070c67f00150376449901f0c8d033655a8ab1013a2a0a065c2290c921b7c372964500260b84380807505e61dcc73783150fbe1ca443188072b4d02fe10181fd0c9218c43758b0100ea2de405f80cb0dca0b8437196452c3a2da41ae92b90b8a033412983530fd61f94455873503361fcc97d86351712462c35085db1da20afc121805b1f65033637c828b057e43fc9f040cb80ea2de41018b0103fa1924b0e8b6906ba1d1495c881b03fa080c5808307271e24342e281fd060e18c403a8b79124e1bac84486990c6a2e240fd9081065e0ae47a840bf8dbe1c1c3b98300817b39bc1c094c48007000c91440bb80061c2a05bc003016d0266001874a812f000c09e408180065b3a031c0032d410186001877480bf000c3a7405d80061dfa017c003017d00ae00187768053000c40b402380061d42010c0030f6500660019152801f000c166400b801a00841a2831900ea003c00588930032118c01186850432085412f86c90b1216cc15c87fa8047006400780288033002c0078021068a0bbc38780190d0a206431386a9013607ac4db8673042e42fc089401985de087410a864326a226da005c00f00420d141778019060e008c38780e500161a14811862104be3e52005c0e50e1e00840ae82ef060e07ec99d800d068a0c6403a95730c4e1dc403892b300ae0a3cb5386a9116a19cc0058569039a552c15c81828047003c0108345001a118c01180298d5220a2011c075005100660108345001a01d400c8463004600a634280d304be1262011c0190e1a296a00cc0190c4e4acc17795730e1e003c006831900ea19942168569039a044c8fe92e5011604aa00cc70f001a00841a280750d0a097c06990230ef218842da954b00c63e5452b8e431895003e0068021068a0bbc19480230052003c83d8819241e5dc4069902326a21de43308b3f203e08c495086b70031003e1778021068a008c01480e5060e003c33095fd0d0a097c78d400f804205741778345004600a4183933b01ca0ca474f82ab0cce275c02f80570f5a0a4436086bf0e72098c0068021068a01d4007954b057217840af85251ed23d94070848b03c2493a014d1e103d25dc404d907b263e085c4eb402380420d1401191e1005241ecbb840298042008c17f968303d2478419483450432085c342865b27661fb482885b100f1008e006846300420cac1a282ef00464cec18380290d0a198432d82370fda1b9c038808080530c1c8118621080604541888e8280470c6403a83b320f620640699641181e2cfc14b86a10df60b0c9f0402185de0c04010805d21f9008601491e10042008c342931f0c861a42011c02923c207a4015802305de1c3432d86e711da285c7e9402b8136006c015802e804700a41778023060243f4098812d23c207a4030809b005f00bcb5e81ce80c300a41778023060207a487e812d026200844db91a70cb61a12011c70f0052008487e80231c5e039491e8685042e196c9494023a1fa00a400682ef0046018491e805d03d20d6c88a4061801a008c87e802905de4a6c0a3830100ba469c8ef4023863201d404c809b1c5a251c4b5890f20860b0c011402985de0c0c014807505de018438783391c5a2f340109631255a02ec09b893d0d0900a603a82ef00c21c3c19c8e2d067a05245e6802900420c0487e8131234e1a148f9897b0ad24564a404061a1fa018401082ef14ba4ce2030c00d08c6008403a85890b660ae47a5402980420bbc03a83031c5e48f402e868504221c34a5c8339022238b40e480370c5255cc014402180420184072818a80c30bbc384830309e21d1491e806101ae))))) (q (q (q (ReplayFast.packedGroup 6 0x222c3fc888910a622043cf800b08721bc498281d7283e51744a98aaf17ce0e64aea962b2e5a06e407382c100c1070e8b8888910a61e3c44088310f3e0c2c131819f038609645b78a43001e16440e989e70e2204a4b338193033205a43c2924e838745c4444885301ca2dbc5218711184d023603a800b017a067c33a808d157e27e498d8a9e811b11948b8888b0ff202345108b81279e2c22046c0d303fa11940cf81c3011a0b0c1b79307141d0236389808d1861072632a86530e764c620e1d17111161fe48c7956920d106eea128c9c833f070c35781c906c22abc5e2819f17f6136c156867726062dc20cfc1c906c2070c5fb86af178a25640dd87310de20474b2b96510f6a07f4108907928a2185c5fc84cf033e0da40e6d3fb0d1d07260dd86af03861ccc39888d5148629d40e48a790de2047417796572ca21ed409281fd042241e4a28861714ee275c3868a6d0dce4cb41508a64839327e40e184db055a19dc510822914ed070e35781bb08ca070c1b08a4314fe29e20e1cbc514fe2fea0ddc1bb146e283a0ddc35f06ce28ca0d7c0750cfe01d40d78c9f0d362d7c5b7942505b213dc5da82a91f0a0b8c1ba86a11ae506be59b83490e8e19dcb5d84db074206ec0d78ba3013e2eaa0ddcaeb013e2b8a0d7c2e304361edc00a41ad810a57fa0d2cf7319c61a6c5a24197861604740cb9503178e0b8c18586f715825c74b578c351bce094c4608716833b30a419a8bc6832f0c2c08e836f0dee1c5ca0a888b0ff2542c2f38a74831f03bc0da8018831720f453e4189898644220c1c00b00ea024c562416b8f5e1dca0b2cc7f215505661eb840a80bb203c02e412b8b26038a08bc35d2dc5027e0948d74800b264c002919d1492537c08b8c1b0bb60fb490f8c2d1dda027c0958b3119f60494797898b0e2104ae08b8c1b243e30b40028a490cfe30dc375869b2d9a213c3884117800a537c524867f186e1bac56281171662080c0d68413023356dc18741178cfe30dc002919d1b7e213c52480c10e2230b2002d297185a1becae381350bba264c2f481171836174408c8211042e00142c481a502e230cc2fa956b0b52056c9f64119822e571c09a85dd0cfe02e208bd297185a04d42ee867f186e1bac158851b166230cc34d8b8c81d702f4005974b00fe57dc1c08d3c817b002c05e40e38bce065a05fc6ed0bce04aa05ec0eb017e038c08c82bd02b202f434c93e9187d02f605f8b9302320af403a8c0d02b2045c1b786eb01c64eac52a85dd070604d43b989c30179045e1b786eb0dfa02fc59e83630d36045a0acc259017e2e4c03a8c0d06de1bf462a81db117e20b208bc93518a9032e375869b119502fe18c80bf0196038c3a2908100ea002c51d8b7918122ef2065c0e30cfa0af405f811700ea002c0ac8b79177a4d9c06587db180601d4071867d057a1bac3a2869910aa18dc45e924b180901862f5806082bf1a6444f412b8a06219a05fc38b063204ac08b864901c6002c08c82bd0c3205643a28381017e07f40af822916d20d746638699171242049128a1b171e1b445c5415f80164c240b1815d05fe48146928e5102ca3ee205fc38b0016038c09583810e8a1ce40ac83190c924cec05f82290196058c183815d0ee61c1c0af82bf2dfe349429587291f71057e148828b00ae47ec12e89872eea1b1205fc38b00160e0418c86190256045c0718b69017e0d747c18cc70e521a647c6815d1712346c840816502ce286c5708b8e82b3002c737412b81c619f418c8117057a04ac0de800b160208a437c86eb02b222ec3b58b1282b3038c3a2800b16020dbc1c59081140e237c0e891c905c62c4a095c07502320af4591811706320ecc09341198cfa038a08bc5c52572038a075c67701c7038c0754113853203cc03040bb8b0e02ea07dc5030bce38743d540e3801601d40718b79096219d48238c0d011b08a404640e381f612c4232800b04be45c444587f901c6044c8c6836f03ae286a089d39f01c503ee08980fb167d044e62b807500160c646078b9501fb179ca9840fb805203ae00583fa815742fc83d8e6480b7530402d4093954a0f1457a838b0a2a383462240918e2a222c3fc888910a603acb108b0d140202440498227015503ae1b7822928ea38e450940e39602542c50340ab8b36174c0eb9177239e18548c6919b0d3e03cc481805c80c747e47d08f6a80bf5b6c3624029843219fc33e92dd00524cecb81800b0696202a01fc03f0a29011e16d80aa805319fc005867d25ba0d2c014403f861e08a45c381d7144d00a633a881b005211c433f867d04be19fc069867d0cea00a4009803f00260c3c1148047172a2e84277880c807f034c33e867525ba2a945628e0d0a2a43ac2f382a8805319f496e96f0802b00a401f8c97138e0864232830f002a2624b7680e91c6a1dcc8274015805200fc64b821908ca0c3c02f8213055600546158763175e0dbc57780630ee65d2c1c0856c80c700fc64b802908ca1a04187405f807e325c01489c704321194b81830f10161d8c13c403f802a30ac02f869918da00fc5d78609061e018caad88ab17e629c43fc930480c70054615836f28de324a01fc05f0d3231b40148731002a30ac09e803f061e2fcc1fb80ea80bf005461586eb00be04f401f830f17e621fc441835d20ce03f43eb405f975e005461586eb17e6) (q (ReplayFast.packedGroup 6 0x4084a12856e81ff021c07382750c6200cc03a87b52ca2087c0f7811b0e1a1ed41a196512116477c638836901fd046e04380e7013a2d72073c0e7078a00ca08cc465010d039e5fb8af3010e00cc03a80e705b21d2433c81f9193a012cb578bb32c7e595a073c075139e2bcc04380330e920b745d986792d5e3272043c0e729ee021c5af8bfb06be046c64f8af502320b0c0908c328233021c5af8bfb06be046c64f8af50406039c63a86990dd6049c08c90748153002c0544087828a2bd408f8075010d047e08f8184828b047c0a0c0ed061d047e5fd8af501ce31d408d8c9f0d3200cc08f81fd2576215c83387d908f22ed40a083831ece325489a8c3282832bd45fd80e718ea046c64f8699023e07f495d88570fb211e45da885d0c321bac64495930b0630ccb2b8125119a526208fcaf501ce31d408d8c9f0d321bac019811f10ae21743ec8479176a0bbcb28926d1866564c2c1411f8236327c30c80e718ea00cc9c591dd017a571c644411b9d7e00ca073c03301ce3afc64f40e797f6039c5da86fd05c60dd408d8c3306ba047c57a81410c9205143e490eb2b2a47243f984d504461f943e29038828b046c0ed8c32828300cc0738bb517f6046c619811f16be2bd4187933502e23aba08fcbfb023630cc0738bb5023e40e41298de7061e1ef457a411f8fca1fcc18f8af4823707e401940e78066177c93d80e68217420401940e797f630cc01985df01ce2d7c059800b09ee0ac44668cf7191209640ed83c90f921fcc41892710a45039e6198bfb0066039c12c800b252e1ac464a40e78d362fec619836d0dd6232c57a40c387aa02f2046d5e5136e09743be84ad131d00ce04686830065023601980e7011a067c64f8a790dd653bc0618c750d3236fc435884f10ba042c08d8c8907ae3a240c2410b811a53bc0738c9f15ea00cc0cf810a81870234a7780e7193e2bd4019819f0186042e08f8b5e818702340618c3314f2042c0d78bfa8217098c245808d29de039c64f86eb13aa2bd453c8033033e2154427811b19121bac39a87a50fae20cc3ee878d03a6164c04f8129032659a4b33868702de05a43b78199037e0f641e786d70a0a21c43b687690f0e008c3c9810b044605f41ba8314823703043888c948187023457a80c316be0b0c0738c9f0d360e2c3758a79033e53bc16540c3811a29e406187f5260a2fea061c08d0066030c0608c9514f2074423b8bfa8187023457a80c300f620cc3ee878d10b629e40e8838b01ce327c4ed80330872358c644812926ea101c64a8c7509ee233429181690a3e04ec27f86d70cf20c3cadd8bb505de1c3c959879b0c5e046c17f82171c823a1c1ce818927fa38fa08dc70f05560d0413e839c81870234061836d17f5030e3c6808d14f20744019819f07261fc483380c3018257b2061c08d14f2322409488cd02dd00ce046800b00ea00cc57a808782a203aa019c03300ea002c05e80e7010e030c53a8bb3185e32140e8807f0b2e04a40b79551293d030e019808700ea02f403f80c31486356c00783d50b2e04a40e98790818702f4019808700fe002c0618a212b162e8c0e883d50b2e4d62061c1db06de02f4019808700fe067c87583930bc61fcc3fa88310f1a204c0618a6507aa165c228816d081a04ec0a08a6d04b21c1c25a851c818702f42ce803304b202f4019808700fe067c1b783930fea1e340b7812901962d2c0ae945a810f01d400580bd01ce27e45798abf15c6175c54f81d107aa165c094939b293d00ce019800b017a039c3a286770186157c05487210afe1f3404381d302364a640a282fb26021ff208dc721001602a42af816b2aee481c08d8925060e591c1da88e71259030e3a2803322165d2c05e85f5010e074c7a68d0100fe575a043c075017a039c4fc8a75141e290c101875a806701d400580bd006638b4994808711ea261446a891f00fe0744750945a806700cc90481bb042200cc17f82fd1126030c39b871d1c65030e005910b2ce211fa019c0e70376030c10b821111da224c01985390a761cdc0a78721055d053e90b83028067002c2af85a526ca00cc0a78f7c8187085c10888ed018655b4903855f0605030e0ec80c2837706ec0e741d98e4648920e7c309039e482418082f124321cdc29f41cf8a6a4ae20ddd3830016157c05487210e4a15fcad392250af206ec18397470dc6159c34741bb826e0bec4c08b47248e4eda073c029011a19f45af8af50cfe02f40058075176a30cc18f82c30fea1ee433a82a900fe093a046c08d001619fc8b8888b0ff2039c0dd81c3013a283c58d93051655070e5798bf716b63bbc61741bb811a0bbc00581c301ce0d0cb28874919d23bb49f5408d823a073c0468bb317ee065cb5781ba811b19fc823808c839f04740e180e711ea0a9c57980d3043a0854abd8aeb0c42259433f855d09ba02320e1cb070386067c97541c380de039c0d282150386002c04686750481070e073867f0349039e23282630de2067c073811d17662fdc579819705c60dd4b5780752af632440608c850b2241849649111110221fc2f587e50fb25a748ec831481cf11948b8888b0ff2039c5fb8a75260a2dbc61740e7a2e2222c3fc888910a6070c07380e5039e074c3e4871117dd039e0e1917111161fe40cf825925d61a640e781d30f922f9c09480e6839f57a451940e7a2e2) (ReplayFast.packedGroup 6 0xd2c5659004809302bca3c404186963e847a6403d832e2f3a00fcaf1015e2bb2003c4f7000e3ba41f685db016212dca278cfb025e17948f48e9e800f001c1f68ee9007a1e0c02b801f025e3e0201ec0070dc21a4400fc5db23d1001e1f685db289e001c29e85112cae007c319826503d6571a00fc5db07da14f428884b7289e3ba42438145243e007c1308cd70155007e36e801f03e202d4062804901e9001e1f685db096e1a2ca278ee9090e020c006830b243e1464245843900ae0534886938d0b32046c98f8135016a446ca7880df009224ecb558f23025e077c0f593d92ca247f41828e9b12720334020803d1a0e3cb479d80071e41010678f8d051e72001c795403d8756010404c803d02ee20047808efb01023bd2020c041009a33e20a6cee900ae0fb42ed84b7289e121c0a2921f0dba23b40f581f116da571c02b80b5223601241a180f4828b1b9447e80570f05046e1f685db243e116cb25404980920534288853c82331b8435c40dd818214348f940d38e320032048c08701a60874310846500ea1c4c05e8091208e19149ce8675197a037435a86c121220d2c0099765199a5be44cc82470565037603a80bd0696037477c409182d605a408c808708ca01d43188713017a097c33a90470de245c42d0801311161fe40a2811b063e02420a2c713010e097c23280752c4205a433a917111161fe408c90470026096405e85a10de205ac31892eb0236024434e814482d705a408c80870e2602f43788717110221fc444883120ce214c12f816b0b4200342f394bf27ce287a0b4c11900ea02f4378800f0b2a1c54440883102d205ae043935108ca034c10e8965017a16548b6800c82d301d437880bd010e1194007859502321c4c12f867527f2411c0b4801302d6410455c416b8b2a45c4444885310fe1f644438863110220c444186e907a2147436986d702da0dec542816b165d05b68b8888910a621fc3ec888710c627c4523816b8452555415183e482d32dec57f962107f1051658193cf1439046e043846500ea1c4c05e825f27ee4bc42d094dd02361a74540950b13d5046e54d950b13e904663898150810f01140434101a9a647ca056c1330019021e043807502320404b8e811b0bba4d5409a87c3258a06acb4680ad095609ac0e641218dca0a82080c11900ea040408dc19701cf288c0e880e6820301d43898101010d046603a8713010e2e0c0cb810100ea021c5c1819707060672085c5e70019039e0cb86f114462e0c1b2971d24dd028e0778018810f039c3898075017a16841a580a306ba0d2c05e974b010e01fc55840e780ea039c5c1971d2699039e05e85a124a201d405e85a10e260d2c051cac12e9601fc043c5b51a8900ce3a482d9005f200c0064011952e4982006c0110cfa00cc017800d010e02f405184ef1829028e0088745021500ce017800d185e00340178abf00221d14051924b0065028e04380bd00fe00bc0068033001e0f542cb8453102220c497690812e4d00be0438074801b028c008867d001a076c01787c917ed00be0068c9d01ce2ecc57987f50fba11e45fb400d801a00bc5b880e7827a0042065c1a71eee0a32043c683002100360088087005e10e4006838b00220e0454f835d06da00cc03f81db0b3a1f243f98dbf1736177c23390811a7a1c9c6a8402f806600443a29081005e2b649258ae30b26032a017c02f0616039c324831d045200441b7838b0702004c3418729017a16747dc40e7806600441b7802f24ae1d143758677249642046438c730d322fe42fb849681971a0c6ae80bc814719dc00840878d0602f2017c02f0b8a4ae4008402f80220dbc019802f0d0602f404380cb21ca16745a58d5d2ab62d12043c1db151e00963758024805f0dbc37e86eb071600bc1b1869b0196575c8a8402f96a6479c168858921e100862ce80bc8023021c017801104c600cc75f802080230044051802f010e11945fb4011810e004401980a3005e039c1b68119176655ec6488af307064cc46428c9d0b22244a073c02f010e039c0088c2f17022afc33a96af1861028e01780331d7e2d6a017c08700220112010c0a322e10046043917111161fe443f9067110e218c44087e506161bc40738033030e00bc08d8b2b12222c6c1ae962f231656c469781b5053603bc26a802100563ae43ca801103ce05ec898411b810e45c401780331d7e0274051c88b0ff2039c0e1402f810e45c443f906701ce00cc08c802f0706028c6178c91226a2fda051c033005e028c0598eed0015028e08d8033005e0e0c0439355014645c443f906702422f7489a8c68824300cc2ee91711112214c44388151102208442c8699151202f4a2a95792b8d046e017808700660c840738c31182a06dca47402f805e046408d8bf70066021c8b8888110622164073800b09ee2f9c67b927307921b4ca8e863b024a16aa08dc02f02322fdc043802f05de45c44408bdd0c6e2f9a017c119005e57a4043402f8066021c8b8888110b2039c617800f112e30542ef80b32c1a49cc8ff84bf117222c2010c36d06ba40bc1ab86d505d60ba40bd87990f2e212c010802f0d4e03fe036865281cf039c07f808704ea18c4019965103fa51445b781f9034903fe04380e704ea18c407f811b023f59441a1807505b235bc72c411b8066021c073827506863d9c2fa85af18fa))) (q (ReplayFast.packedGroup 6 0xe4c1cc84c70382044a024c05f011a07f40308217042202ac8b8888110b20594023859f0092222442980ac80930bbc8b88881108225cc7ad80490e1e046418d812d146205c405a40aba2e2017c4448853001e167c056408d80be0bbc1838125001a02348b8888910a602762cf92b0811b45c444088310b3e4f6c0ed800e80bf2dbc0304047811a027402684f700c2001c38985af008e02bc02f4047809a001c03087130b5e180c27b800d19ee096430482ef22e22204418888b2ca20c1c0238125113a4f6c9e1800f135610346528a6280bf19e405584f701620a143e984b90d16017a058ccd925aa11ea055d0b305024f0c6f38cd8811b013427b809d2e8600340308cf7000e1824177917111161fe444088310c621c4c38782cf0cf2047c04684850156045416988f9016208ec0a4800f0b3e0d049ed81c5024a28c413b4115800e0b3c05586790f361c3c1778115042e0bfc08c8037028e28c49fe839c822b0c1c239828b0d1a0452058c70f05de0afc16988f9029202c41b483412616503a058c1db072d0236030804d0c1213dc04e97430c62047c33c870f001a33dc00382ef22e2222c3fc8881106212dc25c80b10b3e023415f82d322820a0c1838861131e049411d814727b60d0400792492929023639b86790e1e13dc04686c50dc218bc13595fd028e10441ce409d809a018400386090c620f2404e811f001a04442cf9171110220c43d5800f2c26253a088c3e107e2001c08885df01661ce40d580718cba0bfc03895c31d3d044617b813926d9027602680072dc2003402683c9000e18248b88881106201843d5809d16de003a04ec04d00c20f248b88881106200343d5809d08fa001c43f906702221a8481f4111809a13dc030935b2d4e001c30483f107920964177917111022164445868f0d261b8430b86db01364c7c18d863b03fa0c1c092811113560d047698a62813b0134003800d09ee45c4444885310fe419c440884120b640fc350813328560202030c0610e9209d431896510f6a0d0c456901b1f021a8495391cc80c3058c318817d22e22224445809d10a61fe40268085087205ec501890716222a0c58a81d70de2001c1cc8393162e0a6416383730b2236ac030962a82f705f4318809d02c61c4c0bd8a05060a58ba0bdc04d22e2222c3fc888110824c140bd8007001e06260ba800c82fb05f404e92af02c606246df8b14831305f4af4817a830f177493680b9826a02e20bed2af108220c40be800722e2222442981870b3e03ee006961301f6003a0c3c09d162e16440c2c0fb001905f6005804482f7058c04e9171164a36fc4404177a0ce12a20b6c007009905ae33c804c82c7058c177816b0e62588c378816d225251440fe817682db05acb11816305de1bc40b68177860e0494883800c82db1f8c806416382c62bf20b5c631009a001c0d695c7026a0a220b2c699150d058e1858044823755ec57640dd823a065c5c140cd87a202f2032c00d023629f403280cd186e01d416b86631772323438796510f6a037208dd711019a30dc03a8065252e046c1a18bb917fe0b8c1ba86fd001a32342e4854b02c5046e00680cd186e01d40329297191a17245ff89e30a96046c32e85130c5a4acc5dc86fd06ea0b8c0b1d0c721e20554874934080cb2ffc0668c371932404c0b18bb92cae0d0c3da806514fa3d9c0b288b280cb049400681870b9a0d840b98f8f1e2e01948d692bf212a3a740ad8cf482c72ffc17183751d56326207ac30b08ba0c3a066c16314fa03d41c580cd16c505a601a85b882c7058c00685cd030e0e2cb8890450cc62ee4646800b000e59e4021818a82c7074400685cd06ca0e2cb88972102d103d60b181db01ea31e41c182592c8632345ff87c9022e1fcc3fb884110a60034b8885030b76123c30840f5870603d20b4c39307763a4c3f84163a87632642f49169115622a43fc885303b6162486e414d8fe61fc4420906721ed051609a89410eca56344628d7f286e32ca08dc11b14fa32340a0c6630019046e5b1811b019b03345ff411b83f25c44b3c8c790a963234b218b63001a03e41af8bfe81f3140c2e7849281eb003412c8c8d0cc604ac53e40df91561fe44f440cd986e0db457c939f0fe2419c006946f2cde05045dc40b5a1de0032057c4872e4a23ba055c21110c1026614d82a5049502462b680108107127c23d80bc810302040418081012219dc00a4091957a08a4324830b010209e40b14083827a2dfa040cc2d00931c4c02491711102020c6148081001e56a49768c13178600342e48ec903ee2ca2040c083010230a2041c3c50091020602486310106571c00381fd18261a6404094510029020e0058086810319dc07c8c2c80932904024800f00c71bc4a21800c80930124026c00b01210126520800700de304c024811d0cfe30a2024d171110607f4374897f05de1bc41bd8b2908ca0844150821718521a64a288ceb002a185c50b894a807b1bac3188007233a01242f1825921b246b43018fa11eae00f47a59363159639b434d82bf1c16014c4508d0d048e09247988f2506520832024c0070c06018a01ec00f185a027c52440078d0619fc90f8007009a02bc02485db24f600f2026c049000e176c90f85f523f249ec02040498b16001c90f85f5009207e40264057aa5a41c2026c3810099012602491f8809b) (q (ReplayFast.packedGroup 6 0x4e6000967882670004afb412d8002585208fc0012b95047600094ee8237000446c411980022452089c001190503ee0008bb081e300045fa40e780022f2a06ec00118cd036e0008ba081a700045a440bb800231ba05cc001183502d600089fe8163000453040af80022852056c001170d02ae0008ba8814f0004480409d80022d4204dc001166102660008918811f00045f1408d80022c82043c00116ed02160008bec80f700044b1406f80022c3a031c001149101860008a3880af000455a404d80022b7a025c00116b101260008af0808f0004549404580022b12019c00114e500be0008a26803f00045744015800229aa004c5d10b260562001c4a325490006001846500021d240044001802a167c000800d0e362204420883100121cdc017966b0bce140c0928056802b013401780032b8e085c1088032800300045f495e9001d0026004802f001a42049258001003e220400a8831182e003cb4d8542803f00bc925816b00021c4ca59967f0e350056017800d0bce0024925800110fe2224833885322025c7c2c881328013000c16c800928561a84b12964c8013000c16c802f2102012c02684f5002a58fc004401584b61ab48bd4009800600bc840804b009a13d416c859f1c5213ecb268369004e0a14766917a800701240228047005e007c000800316e600241af888b0ff23bbc5c1927b03f217142e58b9c8007011c0228087005e05ac000871300062ff41ba957b002a4a5cb3f810b2591000e0248047008a021c21c802f003e0004a5996af1102221c444888b10621eec42987f9063e2f1c3a481f92496167c025800d17d207f40014049808a011c0b5801f00020f745b04047805e0f148b8888b0ff200bc00f80010092177c93d8047163a54fc5e34047808e00bc2cf80490bbe49ec8b8888910a62204420883101f5012600080492286011c8b888810dd2096442a80610d3a2cb4af48b1c80c300045ef95e9182d000e7c887ab2892432c958848d0005012601787490f6a594434b82dc808f05b401787131d7e177402680b92b8d00260b5800129662eda001c4c3003e06cc30380f1285a5c1c04c8009000500be0178061008e01bc017804d00921ed433f90d32036087c317867a8093011c006806f22e22224429804d0002017c02492f301b61ab4244928f28fa027202fc67f21a5012600680010cf6188404285e72761011e0178001009a001c33f859f22e22224429804700be299a023c001009a19fc2cf91711112214c024947d008d018600084650b3e2dbca3e91711112214c023d2b1001900be0228001005e065c07380dc805f0184017804d0002011c0609479296621fc833816b0e263ad49974047803e0184000804714465abc51a404780c2007c378800d00c65abc000804680c70004a218ba480c300040b58a7b005e01342e980610182325c2f4896e80c300040b58062805f0134017800702d60004030806394f6018c645406180020134017800700c2288c0318ba480c300048b8888910a6007cb57859f146a017e8ed800c805f0184000816b003e1ba48b88881005e08a453d8b6122be31da017c01f00be1d248b8887f20ce01bc0fe918f057e167c01740618de200045858b9d1446531c34e875480bf01bc0fe80010dd2065c06e8b0b173a39245114049acae04940694047a8862fa2019d3550f86177409a846d1a8d007e022803300021c4c558804d000e2b6c023801f158202141b680430235007e00089fb009a001c56d85d10de21c4c2cf9171105622241cd885316de0304388801e808f01340008ab1252e2bb4af4833515823d9c550403380020964023804513f62ac457280330b221bc438a888910a622044208831030900ce2c886f10e2a222c3fc888910a621fc833800111ee2b6c02494dd0d3a0e6c0198ac11a5e0db48c581dd0bd617b439f829b00310126378871510fe419c000835d06be2b040198a90808f000402380451561011e02385910e3622044208188808f000457280458cfe0132000c061008e011400086e10dca143c024806f042201ec33d4049809207f402f4049809245c402280611102216434c81b70c7d017e00088d1008900060228631000208b4043400180921a64022804700c218c48b880e51102216402682ef011a01bc0fe86392576185c02f92d70001017e030804500921a648b8888110b20134046805f008e01bc0fe863f079218e430d861d0c2e4aec21c82ef10fe20e483380e506160bfc29d905f001a15f4373870d0656266400a856f1e6654240f6854e811b1774ae395792cc901ee04d82a080930124022804700c201ec1c183212416304c60c896d001a53ac05380ba80f70474023804500c201245b791711112214c0728a3d0e22304a024d5e9008e0114318871300c20e2c0218bdb22e22224429888110b217a42c394bf145a0c845f08619009a1f0c50695c6808b011402f804900f6023434c917111061ba400692492a81023602f807b001e011c0248a5922e2222c3fc930517b101ee024804d087202348b8888110b207f4023816500f634ec44587f901564c144a4407b8b22173c023805f011a45c4440885903fa01240b2804d08722224429878f10620c2c3188a95147a023c094937503a6279c9f7851f02de1d9c263850500f613cc0a140ab86ca222c3fc888910a616440eb94bf1b56) (ReplayFast.packedGroup 6 0x29403c803b01320d2c02181850bb603948ae91ff1a0203040f081dd1e8a3d0c2b181ee81d3029401b80790076143412a868502025a9c6f386a90c4e176c2bc907b2901039601d80211e95029601d8037013201d40998381069625a4ba58d3d00fe02d402281d11e81020e7a08d3d24c205848958e6880f3020c03c864526a210aa03cc03b006e020c04c850d0a7a054405280e501d201e4449902281d3456c7be40e5813200dc01d80830cea4a6405292d3001a0544ba585e71ce50296041850d0a7a4a6494f803b006e02642b180a5018a589c9e58078814b0544082814a8107020c052803b006e0264072938f00ea07ba072c0e9078e4d4479140c1869606147a440a7807601d2052c099007600dc0a88301014a0264994937a814b4adc04c9329014a143429b91a12c09029604c8535014a020c32383a90c4a4ca47914083807600dc04140a5807614c48b785350c8e14c417f974b08fd020e17f807501d6060a01dc67f0cf200dc06085a321c2050c01b85a321c2047403281710c321bac00380c102720264052818b0e6a1f5c44887a510ca214c71080370b46438408e86f90182001c28c854107924a6400681250106080c11480af02da365c308803b0331020e08e80830169029601b85a321c2047403281710c32001c0608139198d020e0b78b4c806f1a0c33b85a501321c1c07287fd0a1a00dc1da80a7237900de2d2815301321c1c07287fd271e04bc09b90e50a1a541c3f0873722160bfc17d9247112a029401b94f5010503960de867701c906f62d292990cfa1c1c04c850d01821164abb842081cb169473192990cfa1c1c04c8520814f03648959426806f4cec5a380368133038438780e50a1a06f409b820b23e6594403280e500164a5c286870f037a04dc105816300164a5c28680e50e1e06f409b820b023a04bc17792b307d209ac0b880a7024e0262105d1f3247106f638780e50a1a0bbc0058359294d06de2e385e706ba06dc1aa80f58d9e03d20a6c00d0bbe17740a6810b041a06f4007820b01710836085814d001a17742ef808f010a082e37680f98b2603e20dec36d0b8a05342ee83c52c86301a0a6c00d0bce17742ef800d037a039c0478085078a01941eb814c837b083c2ef835d01721774007800d012a0f5c2c988271ee9043608680e7029b164c106410d869a555a04ac171041605c404a800d021a02540068737037a489405c80b10bce4c141b68173029906f60b8800d012a06f4031836d2cde22ac3fc8213830a1f220dec00d012a05cc331800f025a179c0a69304821b1a6424581650b8a17847b881a1000a1a6437586f906da24d204ac00d02e2018404a85db0cc6021204ac0570b8a039c0de808d00c205943758631011e1a640868891010a214c04a871101e1082e30c800d0bbe1774105821109920212108c20b0c320844264812c84231be434c86eb126a59bc1ae88a3001e21648ee420b81ba023c05c85e706da082cb3741fb9122211c0fd420f9d7e0192106d55d1ec1082e45488531ec107ee30b86cd116d07de82d808083e7171c0e180e2819f036406480cf133507c604680a1011d07be1a5847f0a663df2049c67d012507b643a90cd116e514c37c81eb88fa5a9c0b841c58bd20714a5f41e9887210720f3c439083502f622080bc83cb10fc05e41e1888602f20efc4450179077622480bc80fb01f405e41d9889602f203fc07f0179073e21e80bc839b113405e41cb882a02f20e2c5850179070e2c780bc828b4e440a241c186ba48ba0ddc5d3037506fe2e789de83770d94a2e41b78b7a212442387eb1152546a0d7c00b026501368c6804c835b01d40c241ab80c2039c822808683430f4c05e4093812601120cbcde702e1062627780bc824700a403241098cf205c2041c6c509ce020a03cc0bd02a21c7c2978ef8804f01d4084812304b606ac06c9087004e482c060800d0292593c0608369132a01e407881890a0e16248b540798182065c01791730065009e01381090246096c0d5964f06d2421c03c867902e21be496e80650c3249ec00681a70cc602fc03082e3005d01e6245927b0bc2009e084812304b606ac06c927b1c520b643a483a51142238491a83a7004e0a440d0830700f2145c2d74027850a0bfc01341ab9c52246a0c6c04d003e1a640044123835a421c16c828b035a036406b828d00b2042493d8e290e92063425686952c9e48d48b3963f0245063633c8171035a036416c828b03fa042496e80650c321d249d483a5064e0da4350818d0355048e091826a835b042493d8e29104a17642fe942b0d2618b42ef84f50911042606280c713520d0c08441ab81b60134437808e834f069c2ed80ab002a21cc04241a78162036c439808e834b15f4a9c40f591461d02077c2e30dfa0db41ae885510ea4544b5c87ff0fb6455c2f985f101de0c5414e90388003000407a406580020192020c001008103ae00080ea807b000401e41838002060a0cfc001284100160008004833b00045da403f800200fa049c0010125065e00081ca83270004b0d41918002145202ac00100a9062e00082868313000420c418580023e820bec001053d05ee000819082e3000418740538002014a0b7c0011a6d05b60008bc882d700049b94165800246720b1c0011879056600094c8829300048fc41478002146a0a1c0010e99)))) (q (q (ReplayFast.packedGroup 6 0x24c00b802700125944b3d837c8013005c03a800906020c2400f86790afa1584098802e8013024c0328017004e096403a801521a600a40a193eb05c219e44e4892d02e2002402c86f9091613dc00684bf12aa069a014c01700ea07e433c8009802e009c049806503fa00a400a8001015601bc00480868053005c013804700ae0d7c0c6401f8126019400b8075061219e4092802f03f201c4014801e80e305c430c8309024a0004055949901b500be0388001015605040174071803e050405a405f8cf2000201ec03d002e007c013809d00ea0964042835f0cfe01940938108807b1bb400b834300ea009c00a85cf007a04a402f802f016a050c03087350ebe19e423c817080bf005c2c9803d024a009c2e786ed0686507403a8679078a00340b880650bce140c37c861900be0c1c37282e10dbe1b8c920847d0569017e3a4800d0bce42041c480750206017c8dd88ad00e211f42448cc901b213840aa889b1d6101c600685e7024a1a4c4c786a1104a01646b8815502c25a4c0d181c719e1010ea12801680130d7c00480da806700bc019917300c100f600b80750cf2005c1a18029801a05c437c8593002e1d2401385e7094a4d0423e882f20ce4cbc39e83690d420e9416a9096802f005400b802900ca590c021808501ce01ec01e811d02ca018442a88751122213c86687a300e20f640948263001a4eac0eb81bb28a60dc41b988990c2101c600a886b10ba21543f98e8902e2542c0768086807b005c02180850052590c00a8259001a00f4095808e807b00a403283d7013e01c4005803d010d027e2f3810d01f101c61eb867902e23a248a5966e8087010c0388015029a002c00680170052590c04f82bf015a19e405340ad84b2005442a887511221fcc8668835231602b204fc071001a005c014809f02e2096400a814d2c8601940538875112243348ab8835015a0db406580b3042102b6007859305bd029e0b8825900ca0d74007812b0421027e076804280e3005c0149643002a04740b288550fe601c4109806280e3005c0149643001a059400a811d10aa1fcc0389305001d01c609481d31af9010e00b8029001a010c0b29643002a098c08e88550fe601c40569305005d01c608e94bd00c6046c0774043802e0034014964300ca00540a6809f001e02b44e98739008601c204fc259002a04cc1ae8c0680e3005c0b2835d017201c404f4099830a045a021c04507ae18c42458015015a04cc1c0921b02e219e420081890d7a409a00bc259014e051c00b809d003e010c36386cb2c863afc33f800b035a19d4055817106de2232021c01f002a52da00bc259028e0054376809904b200540a386ed10ea433405381710df2037408c8047002e030403240178df21bb4435885d10ea433430c8e89198e07fc006804328a624d4877810f002e0dbc1b682ec81bb05c437c8259002a051c37688550fe6029c06e8065024e0034029893481bb3afc33f8183035a4632053c147002a003c37680a700ca096444888470cea05c437c80c18c4222dc00640bf8b920032053c00f0dda011404d8147002a096409381710133189c0f6800c812b049c0f5841e807f1cd43e588550fe63bbc0f8937e802b005401f8139012a1a741e292dd013602640064095802a00fc09c83c5002a00fc09c867f001601d406d80b900aa1594047403f801a009c00a803f00b6023a01fc03f002a016c06e403f802a1cc402d80b906da00fa02dc699024500fe2f380b903b643d47b0403d838619c200ac093007a029c00a86852102177c3548ed123fe1afc02d8cf6802b02fc04a803f002a02ac439800c807f029c0138095017e04cc01e809300ca030c0e1872f007e02b408f81ad066d00fe01f819d005e05cc0db403f8e6200fc41b87ab001900fe17187f90ebe1fac3e490b72d3a56dc01f40bf807a002a053c095007a024c032869b013a3b8c06180a72d4e05c430c800d0df21cbc28185e70f564d74a94882f069e1e82053c47d1eea003204ac09300ca1a6c046803d0016025204fc1f3001902560138085007a070c043809300ca030c0998671001900f601e809300ca1a6c04680950096027c2ef927b0d62026a04fc04b013a027c057403d812a009c01e80a700c203c4073808503ae04a47f740a7810a13dc0b58c5d001901c601384f70bbe4cfc45787d4807b009c04a809300ca01c4089803d0e5e003430180e280e3009c3988071001e04b423b91350412075c45182bf002a1f942ef80b3019501c604a809300ca009c27b8603007a177c84080b3267e22bc9ad8cf700e211f400683c9219e06a201ec5af007902560608095004e04cc33c81710df2003439880a701ce39c404340a782e2029c17180ad01be59ba053c09300ca186407280a7017e02aa072c0bf003d030604a809300ca19e40b886f90c321a6c046817b00de011c053c2e30e5a1cc411493670fa202963ed85b7001902560498095004e1d2484082ef06864faa04ac09300ca1a6c04a809b02fa003404980650d3619e40b8872f2cbe179c0ed8e0e812b024c032867909ee025439c84bb022233dc25b86bf0229024e1e2867f00ea002c014800d01260294073806310e602b2052c13301324e7c3f980fd108202ac0178175010d026604e808d0da202ba03cc1851e95010e28181fb20f900ee08e8cc6806f029c01b80e90706) (q (ReplayFast.packedGroup 6 0x23ac012900700ce158c00a80750d820b2400840258016005469e8649004e46fc7fe81dd0049009e00580151a7a3ffc0f080258d6a4002011c00100461a0c475402381ae002c00280150105007e0ee9000801700040a98001027a000433e8001003e000400280152e3a2a5c3a2800b006e4cac6aa80c300fe34fc200908123aa3a540e981291985002e3248005002a2a5c005807f2abe4b44309401f8cee2e1200ec01d003e35340ec902c803f073c0f28d50803b40a46a581df2049006e0a98000802f19dc000400b802a002c03a8a9701ee01fc6a04015ae960004027800b00ea0e04054889315a24e3c044808b2dd600dc383801d018e03140bf83070dca0a44b4b80151b760cb4505803903861ca47ab40159aaa4754b8b812913c1002600086830002002439b80230e561b7429d80370e1259c49c7847e8013000401b8773000214d439b814e800f19f400040058d0600060008037000a001c999867f131238d4054880a800f001400380010cfe038400480370696035401340078002001433f8028800b002400a8017028e006c0068005000e01943758001026a171c2f381a51189005e00a801b000a001c03286eb001204740b1801706da014c0be803f00c1005e00a800902c6047400d800d000a001c03286eb000200dca3f80250095005600d800d002e01943758009000200dc00a811d02ca007ca3f802f01e1007e00a80650dd6001400481650036047442a884f06da00ca00ac00126aa00dc00685e70bea177400b8007002a04d43e1814508ae11bc74789d11ac2055c775401b800a001c0328001006e1a6405d86b1011d005e00f8009000200dc0058017032606aa00bc00b0012059408e8005000e01940008037002e1a6405d80b126ee036a00bc005000e019437580170342006a00fc001000e00dc9aa85b30289006e1ae86eb0e6a21d471087eb02ed001600480070172000401b80810ba2001443e8189005a09ba002c009000a0002003c001006e00342f385f50036001c004800b0081006e0008007006e4d5409a956d01520c0a00ac015000200dc00f801b11d1007e01d801f0002005409a9355001205a43e18121007a0054000813526aa05a4090958d006e16ca01ed45507ea0f8c2cc834a803f000400a8065001200dc0b8803d01e2039c04681cb0f86001c1e481930b12007c04781db0d3233b4307403d82e2000400a8009007a072c3588004807b01940b886190002002401b808106ba1a1400395c7017607f434c85d1198d00ee000801504c623a401b801b803602a2014c8e9004700dc054401b8002571c456801a802b047403286eb0012005401181650052023c02d8855109e00ce000803701e21c440304029802a00240008037005202e405d8483016100a601480650dd6008c02d802f80120004002811d013100a6011800900ca1bac08e816500b621d4833886b10ba066c3f58263000200dc0d0802d0016565c74491510e7e388431f84d10daa078c3e28352804700a4004817d00520024011806306da0182011c015027200240b1811d00ca1bac01180b90e6a1fe4026800900a9008e0148015027200240b1811d00da01943758001006e028401181a1079a21ac39a887510ba208c3fc87a5219a00cc24e84c5005e06540dc800d20b207dca11837107320b1402e403380ca1bac0048163023a005409c802310aa213c435885d079a068401484cb091a00bc308800c805f002403686eb036606449cb820303d2104c13f81d5229a0a52011c029002a04e40048163023a01b403286eb004621ac04a938910ba131405b827b04a63a240cb40238052005409c800902c6047403280a100da1bac0048735012a4e2420f87f90f4a13141d78195033206e4083802f040e0804011803307320112019c29901e60142017c6eb2712104c13f905501e618743df4029802a00a409c800902c6047403286eb000200dc012808128fe0032012c139023a019437588cb016a047403281d1004900a609c800900ca1bac04d80d30f1202ba00ac029002a00240b18001000e04740328037006600bc01d817103964e5c024403b80ca1a6c37596a708fa00342f394cb01ea41fa017c001006e012c01786fb109a419c0a487408067217c429885b0012058c08e80650dd64414017c001000e002401b809b00960714057402d801206ba00ac0290012000400385db006e002c1c091ff005a003400a85ef0bea354c0f09032805b001c0ae40298012000400381ae804f002400080370b6601e200fc5d1011d005e00080370176036c56b808e802b000401b819e8013000401b8075000e19fc03280092ca20d0cb3281fd004e1e2c09c81710c32050c01d4009804e01d400080170036050c33f80070272019437580150011006e000867f000e571c305945505f2061a00bc00100ea19fc0139360802b047400080371122214c388819f0019002600080370065000600b80750cfe00f40048259002e1d2401380152c86000402380491a660d7c02b4001802e00f43a483a3002e006c03a80270002017c037400186d2006c0328009008605c400093971a5203ea00dc0090c06002412c80170e92009c00a801b013a044c04996431a660d7c042401b802e595c092800904b21d240138015037e012c078835f02b24a02004c017004e024c004802d00364d3c10f923c8013) (ReplayFast.packedGroup 6 0xac022401184b21bf40ed8021021643c2005c03700450026001801700962a8c02e803b000a00cc00a8037004e2e9a001c005000e002400f800b002201dc03f8033006e23ac02a803b153a2a8403180c300ea007401680031a421b84ad340118c920014350801f1362014401d866b00221a3c34986c50dc21b8c31686230052225414080d922560c1a005c0050d421924004801f0016001c01d802511ba23ac018805700423542018c03b11ba00c401788eb0186070c6ac89450981002e00f803b001200140058015006300cc4758063006e35440e18a9c8017001400a8007000a007c01d8009001600be023803311d600dcb8d80271749002e002800b03fa007c02a803b0012080c017803311d600dc58280272bce0122017c6490d423a7c11e8033006e2d3ca06933b280a0c1c01e975d018601ca005c00b000a007c324930900aa00ec00a803311d600dca068007298201cc02f801c8017007c002801500761924005905d047a08fc0fa803101ae1762014c05100aa19ac92386c500b210c2008c4352836033a006c011145d002e689864d1a39002600480050076001c0288033006e003c0058015061623ac00680630036070c0168029210201ec02681291cf9003601b800f06161924114802f00be01fc0e18d59001a34b2017c0370057009c007401980fe070c01d8d50801b5ba411e4009800a002400c8363006600dc017869b00562ab40e180c3270a0032015c2e3005e18640038009003200cc01b8e8d06de005418588eb06c61be4015813b062e0294863402f86de005418588eb006600dc00580090032001c131864915ca32f40e1802b2d0200ecb89402b86de00ec1334019863e08a416187f50f72093c002807e80130dbc00c802b061600bc003800500120d74475801500de5b947e78b1700fe3b540618d4a805700641ae836f061619240118037000e001418e88eb002a00ac55892ff155a1864000800d09922aaa015c22900fe349200cc0070031009e03f802680331a8435286a300561be400c822900760c2c32480050066005401b8053163a2fa40e1807f063a34b2029c005006608a401d836f0c9207041719367057e1f443ed85e30fca5a741298053197a51843484053861600144758015006600dc028803b0e720a3436297410966109c00e4019807600141b7830b006623ac00a8037000e2ac457288f705c6070c02983151aa20c5c03e813f02b63a0400c8394805700ec1b786a30d4a1be43758619010a00ac002806b00d204ec0418053010201b42f187f310ee0c340e48a53006501ae002861900a20dbc37c806b00a60c5c17181db07261fcc4188033006e2ab439c80c30386171428e406d86de21a443187f9114e0e441c9818f27cd01ae035806c805718641b786f9045200ac034806d80da5b2a015c08504520dbc044831300461bac30c808705c60b9c172822906de1a8c35286f90056194c43487f903b60e4a015c13b007610342b985e3001a43ac9f193e703620b1c45188a503a2056c01588410f7209343ca820502f2361c2e1408986de1d7c455966f0019021e37c88770fb656ea042c61900aa00ec1b786a30d4a1be427f86d7010a08a4add87d123921f7c3ee85e3036a218c3fa8d970722103403683b10a92025c2b8914d03ce00ca042c6d706de1be404283170fbe014c431806b01fd021600284ff00aa00ec034813b0106178c2ba803281030e4c0408390810743ac9f180818362028a029c75f0fba22ac3fa87410726063c1c8400b80a6002a03dc1810015015602a800a80f3007c475407580f201d40e680bd1a9901e66a7902b03be40c203acd5103c240b2018c01f019200d400b8431018a00c4019814b13c901c60088a68807300e4038807f1aad014e02980a880e3007c025805f206207646a7405f80ae030c02f404f801e030c066804e8037006c68a406f8036450a033c01b2c3d019600d92de80c7006c54b40618036475202fc01b2e39017600d8b8480b7006cb7c4059803653d202bc01b1aa90006aad800080ab1c8400040538e0e0002028c7450001003e00d800e809f006c60b404d803627c2025c01b0701012600d8afe808f006c5c1404580362b0a01fc001007a1d1433e8ba50d3200fa021c01114cd010600889f6807f42045cb403d8022287a01dc0010e52002a01cc01b002a007c4758a971a9e40c40b38f54806702a4005402fa5720002004c0010016157c004402980360e04014402d803623ac0e1840100532a5c814402783863542012c009006e5674b24402380160014054401f827a0002009c0010cfa2b92008c0010036003c0eb813d0d0600544758d551a06004403f8a9c8023006c00781d706ca042c875400b800204f40008683000219dc475800b002a34f403a8011004608fc00980251ffe007c01b8259004e3ff40ec81dd20021b041648ac301a22aca013c00b11d6005469e80251ffe007c01b8023047e01d42fc9001039a400c2b1914701210096011823f002623ac00580151a7a01d400881df03c2400436082c915862acc1ae8269006e09647e340118046002c324823f0026001400a88eb1a7a004400f8027200d007eace955f003e3ff2008c001001600144758649004608fc0098025200e005469e867d00ce158c008900103ba3ff41da8eb329890046000800b0046192411f8013000a))) (q (ReplayFast.packedGroup 4 0xedc0008060801b186401180030df2007c39f800111462294033885910ca0eb4a2c863a8017007c0238007000200f40058041001a000c0104011803e004400e80070052004c01280490066186438080031cae452c0324029803e011c37c80030e7e008c4518029006200fc42c81a11d1100760088015003e001c01b801d00c6015403f81c3004f00ec6ac401d800e00dc03c8015003e009c01680c31a9600ec00e9029039a00e436092431fca00d4123823d1f6500b6011803700f2005400f8b9d00fe03346a54027800e007c024803b0059004600f805d0022009c5518ab315ba001c37680090dfa0d742ea815f15ed004600f805d00f20054021800700fe004401b80531a95010e00f805d00f200540038037008601fc6a54043819a012a005c00b008500e6005803880ab002c02f404f8016013a01fc00b007d00f6005803c8027002c009402d801600b2020c00b0081006e005801a80a7002c5aa4051801638ea025c00b2d4501260058d8e808f002c02b403780161002007c00b001d00ce0058ad48063002c5cb402b801601c2006c00b001900a60058ba4804f002c573402580162a72011c00304520dbca348d73114a1b548dc40218c32360a008c00b191500260018009002e004200cc01500310046025805d000a002c00a803b0022) (q (ReplayFast.packedGroup 2 0x18c02a81c300fe009c01b800100c20144094803b19a9002600b801100160024000802a8013007c008800b00ba00040098aa3156627f400486fd2d1d002e005801f001a018c37c800300ca000445592ff0ff2016c1c9401380f20062006c007002a007c011800d007600ba006c01f0186003403f81c3017e) (ReplayFast.packedGroup 1 0x2800900f2003c00580070386000c0008037009e00ec8144003801e070c00b800b000e004c02680450036599c37c800326bd002e0038015003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38244 : (runProg 6 (evenMask 217) (s38244,get4 s38244 0) p38244).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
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
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h48 h63 h64 h76 h80 h84 h90 h93 h94 h109 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s38244 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7736 u28 28),(R u1 Z3 1)⟩,⟨Z871,Z4922,Z871,Z871⟩,⟨Z1759,(R Z5579 u93 93),Z1759,Z1759⟩,⟨(R u48 Z2458 48),Z7016,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z164,Z3859,Z164,Z164⟩,⟨Z1103,(R Z5058 u84 84),Z1103,Z1103⟩,⟨(R Z1894 u53 53),Z5756,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2706 116),Z7145,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4184 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5210,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u57 Z2086 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3033 57),(R Z7306 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4438 u109 109),(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5435 u109 109),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2245,Z6892,Z2245,Z2245⟩,⟨Z3413,Z7518,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3672,(R Z7763 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R Z4958 u109 109),Z917,Z917⟩,⟨Z1790,Z5611,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7048,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z267,Z3881,Z267,Z267⟩,⟨(R u7 Z1145 7),(R Z5096 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1950,(R Z5830 u109 109),Z1950,Z1950⟩,⟨Z2825,(R Z7189 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z431 65),Z4318,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1370,(R Z5233 u93 93),Z1370,Z1370⟩,⟨Z2161,Z6802,Z2161,Z2161⟩,⟨(R u116 Z3106 116),(R Z7404 u80 80),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z696,Z4489,Z696,Z696⟩,⟨(R Z1654 u94 94),Z5462,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u12 Z2262 12),Z6916,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3454,Z7584,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,Z7812,(R u1 Z39 1)⟩,⟨Z969,Z4982,Z969,Z969⟩,⟨Z1823,Z5661,Z1823,Z1823⟩,⟨(R u116 Z2589 116),(R Z7077 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4066 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1187,(R Z5121 u84 84),Z1187,Z1187⟩,⟨Z1977,Z6732,Z1977,Z1977⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7224,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4370 u93 93),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1393,Z5258,Z1393,Z1393⟩,⟨Z2189,(R Z6841 u28 28),Z2189,Z2189⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7444 u28 28) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4591 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R Z5511 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2320 u61 61),(R Z6940 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3521,Z7613,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u93 93),Z5010,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u116 Z1852 116),(R Z5709 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u116 Z2646 116),Z7119,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4134 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,(R Z5148 u84 84),Z1235,Z1235⟩,⟨(R u71 Z2018 71),Z6753,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7265,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4404 u93 93),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u62 Z1510 62),Z5298,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2223,Z6866,Z2223,Z2223⟩,⟨Z3341,(R Z7467 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5537 u93 93),Z1739,Z1739⟩,⟨(R (R Z2396 u109 109) u112 112),Z6979,(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3579,(R Z7694 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3645,(R Z7741 u28 28),(R u1 Z11 1)⟩,⟨(R Z885 u26 26),Z4926,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1763,(R Z5590 u109 109),Z1763,Z1763⟩,⟨(R u48 Z2467 48),Z7026,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3863,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1123 u94 94),(R Z5062 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1919 u109 109),(R Z5766 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2758 117),Z7151,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4199 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5214 u109 109),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u57 Z2097 57),(R Z6787 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3048 121),Z7334,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z653,Z4450,Z653,Z653⟩,⟨(R (R Z1605 u93 93) u127 127),Z5443,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6896,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3427,Z7532,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,Z7772,(R u65 Z27 65)⟩,⟨Z926,(R Z4966 u93 93),Z926,Z926⟩,⟨Z1799,Z5619,Z1799,Z1799⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z287,Z3885,Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5103 u84 84) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1955,(R Z6533 u28 28),Z1955,Z1955⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7194 u80 80),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u12 Z453 12),Z4325,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1375,Z5238,Z1375,Z1375⟩,⟨Z2166,Z6811,Z2166,Z2166⟩,⟨(R u116 Z3117 116),(R (R Z7413 u28 28) u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z703 u94 94),Z4495,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨Z2282,Z6923,Z2282,Z2282⟩,⟨Z3489,(R Z7591 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3741,Z7827,(R u1 Z43 1)⟩,⟨Z982,Z4989,Z982,Z982⟩,⟨Z1831,Z5667,Z1831,Z1831⟩,⟨Z2613,Z7084,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z322 71),Z4071,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1203,(R Z5128 u84 84),Z1203,Z1203⟩,⟨(R u7 Z1987 7),(R Z6738 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2936 57),Z7244,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z538,(R Z4377 u93 93),Z538,Z538⟩,⟨(R u90 Z1433 90),Z5266,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2200,(R Z6847 u28 28),Z2200,Z2200⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7448 u28 28) u80 80),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4614,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,(R Z5516 u93 93),Z1712,Z1712⟩,⟨(R u62 Z2354 62),Z6950,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3531,Z7627,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3792,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,Z5016,Z1080,Z1080⟩,⟨(R u116 Z1856 116),(R Z5717 u109 109),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2651,(R Z7128 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R Z5155 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2023 71),Z6757,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7274,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4422,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1553,(R Z5419 u93 93),Z1553,Z1553⟩,⟨Z2230,Z6877,Z2230,Z2230⟩,⟨Z3372,(R Z7479 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4704,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,(R Z5545 u93 93),Z1744,Z1744⟩,⟨(R u63 (R u48 Z2407 48) 63),(R Z6992 u28 28),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3595,Z7700,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3653,(R Z7747 u28 28),(R u1 Z15 1)⟩,⟨(R u90 Z895 90),Z4931,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1768,Z5598,Z1768,Z1768⟩,⟨(R (R u48 Z2478 48) u64 64),Z7035,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3873,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5067 u84 84),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1928,(R Z5790 u109 109),Z1928,Z1928⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7158,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4221 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5222 u93 93),Z1361,Z1361⟩,⟨(R u121 Z2119 121),(R Z6792 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3069 u127 127),(R Z7353 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z663,Z4463,Z663,Z663⟩,⟨(R (R Z1628 u28 28) u64 64),Z5448,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u48 Z2254 48),Z6901,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,Z7547,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,Z7787,(R u65 Z31 65)⟩,⟨Z941,(R Z4970 u93 93),Z941,Z941⟩,⟨Z1814,(R Z5627 u109 109),Z1814,Z1814⟩,⟨Z2560,Z7064,Z2560,Z2560⟩⟩,⟨⟨Z292,Z3923,Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5109 u84 84) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1963,(R Z6716 u80 80),Z1963,Z1963⟩,⟨(R u117 Z2863 117),(R Z7199 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4338 u109 109),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1384,Z5245,Z1384,Z1384⟩,⟨Z2175,Z6818,Z2175,Z2175⟩,⟨(R u62 Z3192 62),(R Z7419 u80 80),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z710 7),Z4535,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1674 1),Z5479,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2292 u76 76),Z6927,(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3501,(R Z7596 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4994 u109 109),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1842 u52 52),Z5678,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R Z2635 u52 52),Z7098,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z4086,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u56 56),(R Z5133 u84 84),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u7 Z1995 7),Z6742,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2941 57),(R Z7252 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4387 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1461,Z5275,Z1461,Z1461⟩,⟨Z2212,Z6852,Z2212,Z2212⟩,⟨Z3321,(R Z7453 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z770 12),(R Z4630 u109 109),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1723,(R Z5523 u93 93),Z1723,Z1723⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6962,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3547,(R Z7643 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3825,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1090,Z5024,Z1090,Z1090⟩,⟨(R u116 Z1860 116),(R Z5726 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2657,(R Z7133 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z343 7),(R Z4154 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5163 u84 84),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u48 Z2048 48),Z6761,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7295 u80 80),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z599,Z4427,Z599,Z599⟩,⟨(R u63 Z1562 63),(R (R Z5423 u93 93) u109 109),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2236,Z6884,Z2236,Z2236⟩,⟨Z3378,Z7494,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z849 65),(R Z4908 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1751,(R Z5553 u93 93),Z1751,Z1751⟩,⟨(R u63 Z2415 63),Z7001,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3614,Z7713,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3663,(R Z7753 u28 28),(R u65 Z19 65)⟩,⟨(R u90 Z908 90),Z4953,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1782,Z5603,Z1782,Z1782⟩,⟨(R u57 Z2509 57),(R Z7043 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3877,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5090 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1937,Z5805,Z1937,Z1937⟩,⟨(R u62 Z2789 62),Z7167,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z5226 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2136,(R Z6796 u28 28),Z2136,Z2136⟩,⟨(R (R Z3094 u28 28) u64 64),Z7364,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z678,Z4480,Z678,Z678⟩,⟨(R (R Z1632 u28 28) u64 64),Z5455,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u12 Z2258 12),Z6908,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3447,Z7563,Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z35,Z3716,Z7795,Z35⟩,⟨(R Z964 u84 84),(R Z4977 u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1818,Z5645,Z1818,Z1818⟩,⟨(R Z2582 u52 52),(R Z7073 u80 80),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z296,Z3967,Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5116 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1973 u118 118),(R Z6721 u28 28),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u120 Z2912 120),Z7211,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z488 u76 76),Z4350,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1389,(R Z5250 u109 109),Z1389,Z1389⟩,⟨(R Z2185 u122 122),Z6834,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R Z7436 u80 80),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4571,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5497,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,(R (R Z6936 u28 28) u80 80),Z2310,Z2310⟩,⟨Z3510,Z7601,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1049 u53 53),Z5002,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u116 Z1847 116),Z5693,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2642 116),Z7103,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z331 71),Z4113,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),(R (R Z5140 u84 84) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u71 Z2010 71),Z6747,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7257,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4392 u93 93) u109 109),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1472 u61 61),Z5283,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2219,Z6859,Z2219,Z2219⟩,⟨Z3328,(R Z7458 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u48 (R u12 Z776 12) 48),(R Z4643 u109 109),(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨Z1732,(R Z5532 u93 93),Z1732,Z1732⟩,⟨(R u62 Z2368 62),(R Z6972 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3572,(R Z7688 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3837,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1098,(R Z5034 u109 109),Z1098,Z1098⟩,⟨(R u116 Z1864 116),Z5741,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7139,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4166 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u90 Z1316 90),(R Z5181 u84 84),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u120 Z2072 120),(R Z6779 u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7300 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z620,Z4431,Z620,Z620⟩,⟨(R u63 Z1571 63),Z5431,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2240,Z6888,Z2240,Z2240⟩,⟨Z3385,Z7508,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4913 u84 84) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1755,(R (R Z5561 u93 93) u109 109),Z1755,Z1755⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),Z7005,(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3619,Z7727,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R Z7737 u28 28),(R u1 Z4 1)⟩,⟨Z877,(R Z4923 u93 93),Z877,Z877⟩,⟨Z1760,Z5587,Z1760,Z1760⟩,⟨(R u48 Z2459 48),Z7018,(R u48 Z2459 48),(R u48 Z2459 48)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3860,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R (R Z5059 u84 84) u93 93),Z1105,Z1105⟩,⟨(R Z1897 u53 53),Z5759,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7146,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z387,Z4193,Z387,Z387⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5211,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u57 Z2089 57),(R Z6784 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3034 57),(R Z7310 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4439 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5437,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u12 Z2246 12),Z6893,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3417,(R Z7522 u28 28),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3675,(R Z7765 u28 28),(R u65 Z24 65)⟩,⟨Z919,Z4960,Z919,Z919⟩,⟨Z1791,Z5612,Z1791,Z1791⟩,⟨(R u121 Z2541 121),Z7049,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z268,Z3882,Z268,Z268⟩,⟨(R u7 Z1146 7),(R Z5097 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1951,Z5855,Z1951,Z1951⟩,⟨(R u63 Z2842 63),(R Z7191 u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z436,Z4319,Z436,Z436⟩,⟨Z1372,Z5235,Z1372,Z1372⟩,⟨Z2162,(R Z6808 u28 28),Z2162,Z2162⟩,⟨(R u116 Z3114 116),(R Z7406 u80 80),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4490,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5465 u109 109),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2270,(R Z6917 u80 80),Z2270,Z2270⟩,⟨Z3456,(R Z7588 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,Z7814,(R u1 Z40 1)⟩,⟨Z971,(R Z4983 u109 109),Z971,Z971⟩,⟨Z1825,Z5663,Z1825,Z1825⟩,⟨(R u116 Z2590 116),(R Z7078 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4067 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5122 u84 84),Z1193,Z1193⟩,⟨(R u7 Z1981 7),(R Z6733 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 Z2924 120),Z7227,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z519,(R Z4371 u93 93),Z519,Z519⟩,⟨(R u90 Z1421 90),Z5259,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2194,(R Z6843 u28 28),Z2194,Z2194⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7445 u28 28) u80 80),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4602,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),(R Z5512 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),(R Z6941 u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3524,Z7614,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,⟨Z1076,Z5012,Z1076,Z1076⟩,⟨Z1853,Z5711,Z1853,Z1853⟩,⟨(R u116 Z2647 116),Z7121,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4135 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1248 57),(R (R Z5149 u84 84) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),(R Z6754 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7267,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4413 u93 93),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u62 Z1515 62),Z5301,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2224,Z6870,Z2224,Z2224⟩,⟨Z3351,(R Z7469 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z821 1),Z4688,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1740,(R Z5540 u93 93),Z1740,Z1740⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,⟨Z3589,(R Z7696 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R Z7742 u28 28),(R u1 Z12 1)⟩,⟨Z887,Z4927,Z887,Z887⟩,⟨Z1764,Z5592,Z1764,Z1764⟩,⟨(R u48 Z2472 48),Z7027,(R u48 Z2472 48),(R u48 Z2472 48)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3864,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5063 u84 84),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1924,Z5774,Z1924,Z1924⟩,⟨(R u117 Z2761 117),Z7153,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4203,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨(R u57 Z2099 57),(R Z6788 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3058 121),Z7338,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z654,Z4451,Z654,Z654⟩,⟨Z1606,Z5444,Z1606,Z1606⟩,⟨(R u12 Z2251 12),Z6897,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3430,Z7534,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7777,(R u65 Z28 65)⟩,⟨Z932,(R Z4967 u93 93),Z932,Z932⟩,⟨Z1805,Z5620,Z1805,Z1805⟩,⟨(R u121 Z2548 121),Z7060,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3886,Z289,Z289⟩,⟨(R u71 Z1161 71),(R (R Z5104 u84 84) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z7195 u80 80),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R Z465 u26 26),Z4327,(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1376,(R Z5239 u109 109),Z1376,Z1376⟩,⟨Z2169,Z6813,Z2169,Z2169⟩,⟨(R Z3120 u122 122),(R Z7415 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4506,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u1 Z1663 1),(R Z5473 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2289 u112 112),Z6924,(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3493,(R Z7592 u28 28),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7829,(R u1 Z44 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z4991,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1833,Z5670,Z1833,Z1833⟩,⟨Z2629,Z7086,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z324 71),Z4072,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u56 56),(R Z5129 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1990 7),Z6739,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2937 57),(R Z7248 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4382 u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5269 u109 109),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2206,Z6848,Z2206,Z2206⟩,⟨Z3317,(R (R Z7449 u28 28) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4615,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1715,(R Z5519 u93 93),Z1715,Z1715⟩,⟨(R u62 Z2356 62),Z6955,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3534,(R Z7633 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3817,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5019,Z1082,Z1082⟩,⟨Z1857,Z5719,Z1857,Z1857⟩,⟨Z2652,(R Z7129 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),(R Z4143 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R Z5157 u84 84) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,Z6758,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7275,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z4424,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1554,(R Z5420 u93 93),Z1554,Z1554⟩,⟨Z2233,Z6878,Z2233,Z2233⟩,⟨Z3373,(R Z7483 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z843 65),(R Z4904 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1746,(R Z5546 u93 93),Z1746,Z1746⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z6993 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3596,Z7701,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3654,(R Z7749 u28 28),(R u1 Z16 1)⟩,⟨Z897,Z4932,Z897,Z897⟩,⟨Z1771,Z5599,Z1771,Z1771⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7038 u80 80),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3874,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨Z1930,(R Z5791 u109 109),Z1930,Z1930⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7159,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),Z4232,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1362 u28 28),(R Z5223 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u121 Z2123 121),Z6793,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3071,(R Z7356 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z675,Z4464,Z675,Z675⟩,⟨(R (R Z1629 u28 28) u64 64),Z5449,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z6903,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,⟨Z3441,Z7548,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3710,Z7788,(R u65 Z32 65)⟩,⟨Z942,(R (R Z4971 u93 93) u109 109),Z942,Z942⟩,⟨Z1815,(R Z5630 u109 109),Z1815,Z1815⟩,⟨Z2566,(R Z7069 u80 80),Z2566,Z2566⟩⟩,⟨⟨Z293,Z3935,Z293,Z293⟩,⟨(R u71 Z1169 71),(R (R Z5110 u84 84) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1965,Z6717,Z1965,Z1965⟩,⟨(R u120 (R u116 Z2909 116) 120),Z7203,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z484,(R Z4339 u109 109),Z484,Z484⟩,⟨Z1385,Z5247,Z1385,Z1385⟩,⟨Z2177,Z6825,Z2177,Z2177⟩,⟨(R u62 Z3193 62),(R Z7420 u80 80),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z713 7),Z4554,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1675 1),(R Z5482 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2293 u76 76) u112 112),Z6928,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3503,Z7597,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z4996,Z1023,Z1023⟩,⟨(R Z1844 u52 52),(R Z5681 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2637 u52 52),Z7099,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4091 u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5136 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u7 Z1996 7),Z6743,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7253 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z545,(R (R Z4389 u93 93) u109 109),Z545,Z545⟩,⟨(R Z1469 u61 61),(R Z5277 u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2214,Z6853,Z2214,Z2214⟩,⟨Z3322,(R Z7455 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u12 Z771 12) 48),(R Z4631 u109 109),(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1724,(R (R Z5524 u93 93) u109 109),Z1724,Z1724⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6965,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3548,(R Z7649 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3830,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1092,Z5027,Z1092,Z1092⟩,⟨(R u116 Z1861 116),(R Z5727 u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨Z2665,(R Z7134 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4158 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5166 u84 84) u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2053 u56 56),(R Z6764 u80 80),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3020 57),(R (R Z7297 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z609,Z4428,Z609,Z609⟩,⟨(R u63 Z1563 63),(R Z5425 u93 93),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2237,Z6885,Z2237,Z2237⟩,⟨Z3380,Z7497,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z851 65),(R Z4909 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1752,(R Z5554 u93 93),Z1752,Z1752⟩,⟨(R u63 Z2417 63),Z7002,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3615,Z7714,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3665,(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨Z909,Z4954,Z909,Z909⟩,⟨Z1787,Z5606,Z1787,Z1787⟩,⟨(R u57 Z2515 57),Z7044,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3878,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5091 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1945,Z5809,Z1945,Z1945⟩,⟨(R u62 Z2790 62),(R Z7173 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4313 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1366 u28 28),(R (R Z5227 u93 93) u109 109),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2145,Z6797,Z2145,Z2145⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z7398 u80 80),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z683,(R Z4482 u109 109),Z683,Z683⟩,⟨Z1637,(R Z5456 u109 109),Z1637,Z1637⟩,⟨(R u48 Z2259 48),Z6911,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3449,(R Z7568 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,Z7798,(R u1 Z36 1)⟩,⟨(R Z966 u84 84),Z4979,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1819,Z5653,Z1819,Z1819⟩,⟨(R Z2584 u52 52),(R Z7074 u80 80),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z298,(R Z4050 u84 84),Z298,Z298⟩,⟨(R u71 Z1175 71),(R Z5117 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z1974 u118 118),Z6727,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u120 Z2913 120),(R Z7217 u28 28),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z493,Z4351,Z493,Z493⟩,⟨Z1390,Z5252,Z1390,Z1390⟩,⟨(R Z2186 u122 122),Z6835,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u63 Z3231 63),(R Z7437 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4582,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),Z5501,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2316 u61 61),(R Z6937 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3512,Z7602,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1053 117),(R Z5004 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1849,Z5696,Z1849,Z1849⟩,⟨(R u116 Z2643 116),Z7106,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4115,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5142 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2012 71),(R Z6749 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2955 121),Z7258,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4398 u93 93),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R Z1473 u61 61),(R Z5286 u109 109),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2220,Z6860,Z2220,Z2220⟩,⟨Z3333,(R Z7461 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u48 (R u12 Z777 12) 48),(R Z4644 u109 109),(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨Z1734,(R Z5533 u93 93),Z1734,Z1734⟩,⟨(R u126 Z2391 126),Z6973,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3574,(R Z7689 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3840,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1100,Z5042,Z1100,Z1100⟩,⟨Z1866,Z5745,Z1866,Z1866⟩,⟨(R u116 Z2700 116),Z7140,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4170 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u90 Z1317 90),(R Z5185 u84 84),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u120 Z2075 120),(R Z6780 u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7302 u80 80),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z621,Z4434,Z621,Z621⟩,⟨Z1574,Z5432,Z1574,Z1574⟩,⟨Z2241,Z6889,Z2241,Z2241⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z859,(R Z4915 u84 84),Z859,Z859⟩,⟨Z1756,(R (R Z5564 u93 93) u109 109),Z1756,Z1756⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),Z7006,(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3620,Z7729,Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7738 u28 28),(R u1 Z6 1)⟩,⟨Z880,Z4924,Z880,Z880⟩,⟨Z1761,Z5588,Z1761,Z1761⟩,⟨(R u48 Z2461 48),Z7019,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z189 u76 76),Z3861,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,(R Z5060 u84 84),Z1108,Z1108⟩,⟨(R u117 Z1900 117),(R Z5762 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7147,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4195,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5212,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u57 Z2093 57),(R Z6785 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3046 121),(R Z7322 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4440 u109 109),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5438,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u48 Z2247 48),Z6894,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3422,(R Z7526 u28 28),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,Z7769,(R u65 Z25 65)⟩,⟨Z921,Z4961,Z921,Z921⟩,⟨Z1793,Z5615,Z1793,Z1793⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z269,Z3883,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5100 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1952,Z6009,Z1952,Z1952⟩,⟨(R u63 Z2843 63),(R (R Z7192 u28 28) u80 80),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z440,Z4322,Z440,Z440⟩,⟨Z1373,Z5236,Z1373,Z1373⟩,⟨Z2163,Z6809,Z2163,Z2163⟩,⟨(R u116 Z3115 116),(R Z7407 u80 80),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4491,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5467,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2271,Z6920,Z2271,Z2271⟩,⟨Z3458,(R Z7589 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,Z7823,(R u1 Z41 1)⟩,⟨Z973,Z4985,Z973,Z973⟩,⟨Z1827,(R Z5664 u109 109),Z1827,Z1827⟩,⟨(R u116 Z2602 116),(R Z7079 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4068 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1196,(R Z5125 u84 84),Z1196,Z1196⟩,⟨(R u7 Z1984 7),Z6735,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7229,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z532,(R Z4374 u93 93),Z532,Z532⟩,⟨(R u90 Z1424 90),(R Z5260 u109 109),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2196,(R Z6844 u28 28),Z2196,Z2196⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4603,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),(R (R Z5513 u93 93) u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,(R Z6942 u80 80),Z2348,Z2348⟩,⟨Z3525,Z7619,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3787,Z88,Z88⟩,⟨Z1077,(R Z5013 u109 109),Z1077,Z1077⟩,⟨(R u116 Z1854 116),Z5712,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2648 116),Z7123,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4138 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),(R Z5151 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u71 Z2021 71),Z6755,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7268,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4414 u93 93),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u62 Z1516 62),Z5305,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2225,Z6874,Z2225,Z2225⟩,⟨Z3352,(R Z7470 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z823 1),Z4702,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R Z5542 u93 93),Z1741,Z1741⟩,⟨(R u48 Z2402 48),Z6983,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3591,Z7697,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R Z7743 u28 28),(R u1 Z13 1)⟩,⟨(R Z888 u26 26),Z4928,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨(R (R u48 Z2475 48) u64 64),Z7031,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩⟩,⟨⟨Z194,Z3866,Z194,Z194⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5064 u84 84),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1925,Z5777,Z1925,Z1925⟩,⟨(R u117 Z2764 117),Z7154,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u1 Z402 1),Z4206,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1355,Z5217,Z1355,Z1355⟩,⟨(R u121 Z2112 121),(R Z6789 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3059 121),Z7340,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z656,Z4452,Z656,Z656⟩,⟨Z1609,Z5445,Z1609,Z1609⟩,⟨(R u12 Z2252 12),Z6898,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3434,Z7535,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3696,Z7778,(R u65 Z29 65)⟩,⟨Z938,(R Z4968 u93 93),Z938,Z938⟩,⟨Z1808,Z5623,Z1808,Z1808⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7061,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z290,(R Z3903 u84 84),Z290,Z290⟩,⟨(R u71 Z1163 71),(R (R Z5105 u84 84) u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1959,Z6714,Z1959,Z1959⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7197 u80 80),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u90 Z472 90),Z4330,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1377,Z5241,Z1377,Z1377⟩,⟨Z2171,Z6814,Z2171,Z2171⟩,⟨(R u62 Z3188 62),(R Z7416 u80 80),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z705,Z4508,Z705,Z705⟩,⟨(R u1 Z1666 1),Z5475,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2290 u76 76) u112 112),Z6925,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3498,(R Z7593 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3758,Z7837,(R u1 Z45 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z4992,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1836,(R Z5672 u109 109),Z1836,Z1836⟩,⟨Z2632,Z7090,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z325 71),Z4074,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1206 u56 56),(R (R Z5130 u84 84) u109 109),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u7 Z1992 7),Z6740,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4383 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1450,Z5271,Z1450,Z1450⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,⟨Z3318,(R (R Z7450 u28 28) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),(R Z4627 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1718,(R Z5521 u93 93),Z1718,Z1718⟩,⟨(R u62 Z2358 62),Z6959,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3545,Z7634,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3823,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R Z5021 u109 109),Z1088,Z1088⟩,⟨(R u116 Z1858 116),Z5720,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2655,(R Z7130 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),(R Z4146 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1256 u26 26),(R Z5159 u84 84),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u48 Z2035 48),Z6759,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7283,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4425,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u63 Z1557 63),(R Z5421 u93 93),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2234,Z6880,Z2234,Z2234⟩,⟨Z3375,(R Z7485 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u65 Z845 65),(R Z4906 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1749,(R Z5549 u93 93),Z1749,Z1749⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6994 u28 28),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨Z3611,Z7705,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3656,(R Z7750 u28 28),(R u1 Z17 1)⟩,⟨(R u90 Z899 90),Z4935,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1773,(R Z5600 u109 109),Z1773,Z1773⟩,⟨(R (R u48 Z2480 48) u64 64),Z7040,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5088 u84 84) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5794 u109 109),Z1931,Z1931⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7163,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),Z4245,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u28 28),(R Z5224 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),Z6794,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7357 u28 28),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z676,Z4474,Z676,Z676⟩,⟨(R Z1630 u64 64),Z5452,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2256,Z6905,Z2256,Z2256⟩,⟨Z3443,Z7557,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3713,Z7791,(R u65 Z33 65)⟩,⟨Z943,(R Z4973 u93 93),Z943,Z943⟩,⟨Z1816,Z5638,Z1816,Z1816⟩,⟨Z2579,(R Z7071 u80 80),Z2579,Z2579⟩⟩,⟨⟨Z294,Z3939,Z294,Z294⟩,⟨(R u71 Z1171 71),(R (R Z5113 u84 84) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1968,Z6719,Z1968,Z1968⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7204,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u90 Z485 90),Z4346,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1386,Z5248,Z1386,Z1386⟩,⟨Z2180,(R Z6829 u28 28),Z2180,Z2180⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z7425 u80 80),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4559 u109 109),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1689 65),(R Z5486 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6929,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3505,Z7598,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3763,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1044,Z4997,Z1044,Z1044⟩,⟨Z1845,(R Z5682 u109 109),Z1845,Z1845⟩,⟨(R Z2638 u52 52),Z7100,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4092 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5138 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u7 Z1997 7),Z6744,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),(R Z7254 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4390 u93 93) u109 109),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1470 u61 61),Z5279,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2216,Z6856,Z2216,Z2216⟩,⟨Z3323,(R Z7456 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u48 Z773 48),(R Z4641 u109 109),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1726,(R Z5526 u93 93),Z1726,Z1726⟩,⟨(R u62 Z2365 62),Z6967,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3550,Z7655,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3833,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1095,(R Z5030 u109 109),Z1095,Z1095⟩,⟨Z1862,(R Z5730 u109 109),Z1862,Z1862⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7137,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4160 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5170 u84 84) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u120 Z2062 120),(R Z6769 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3021 57),(R Z7298 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z615,Z4429,Z615,Z615⟩,⟨(R u63 Z1566 63),(R Z5426 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2238,(R Z6886 u80 80),Z2238,Z2238⟩,⟨Z3382,(R Z7502 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z853 65),(R Z4910 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1753,(R Z5557 u93 93),Z1753,Z1753⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z7003,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3616,Z7719,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3668,(R Z7759 u28 28),(R u65 Z21 65)⟩,⟨(R u90 Z910 90),Z4955,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1788,Z5608,Z1788,Z1788⟩,⟨(R u57 Z2516 57),Z7045,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3879,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5092 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1948,(R Z5823 u109 109),Z1948,Z1948⟩,⟨(R u62 Z2792 62),(R Z7178 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4315 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1368,(R Z5229 u93 93),Z1368,Z1368⟩,⟨Z2157,Z6799,Z2157,Z2157⟩,⟨(R u116 Z3102 116),(R Z7400 u80 80),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z685,(R Z4483 u109 109),Z685,Z685⟩,⟨Z1650,Z5458,Z1650,Z1650⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6913,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3451,(R Z7578 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,Z7799,(R u1 Z37 1)⟩,⟨(R Z967 u84 84),Z4980,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1820,Z5657,Z1820,Z1820⟩,⟨Z2585,(R Z7075 u80 80),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z315 7),Z4062,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1177,(R Z5118 u84 84),Z1177,Z1177⟩,⟨(R Z1975 u118 118),Z6728,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u120 (R u116 Z2921 116) 120),Z7218,(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u12 Z496 12),Z4362,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1391,Z5253,Z1391,Z1391⟩,⟨(R Z2187 u122 122),(R Z6839 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7439 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4583,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5509 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2318 u61 61),(R Z6938 u80 80),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3515,Z7605,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u117 Z1056 117),Z5006,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u116 Z1850 116),Z5700,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2644 116),Z7107,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4124 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),(R Z5143 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u71 Z2013 71),Z6750,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2956 121),Z7260,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u12 Z553 12),(R Z4399 u93 93),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u62 Z1504 62),(R Z5287 u109 109),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2221,Z6864,Z2221,Z2221⟩,⟨Z3337,(R Z7463 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u48 Z778 48),Z4674,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1735,(R (R Z5534 u93 93) u109 109),Z1735,Z1735⟩,⟨(R u126 Z2393 126),Z6975,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3575,(R Z7690 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3854,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1101,Z5045,Z1101,Z1101⟩,⟨Z1871,(R Z5753 u109 109),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7141,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4182 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u90 Z1322 90),(R Z5208 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R Z2078 u112 112),(R Z6781 u80 80),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7303 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z625,Z4435,Z625,Z625⟩,⟨Z1585,Z5433,Z1585,Z1585⟩,⟨Z2242,Z6890,Z2242,Z2242⟩,⟨Z3388,Z7513,Z3388,Z3388⟩⟩,⟨⟨Z864,(R Z4916 u84 84),Z864,Z864⟩,⟨Z1757,(R Z5572 u93 93),Z1757,Z1757⟩,⟨(R (R Z2452 u112 112) u127 127),Z7012,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3632,(R Z7733 u28 28),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R Z7740 u28 28),(R u1 Z7 1)⟩,⟨Z883,Z4925,Z883,Z883⟩,⟨Z1762,Z5589,Z1762,Z1762⟩,⟨(R u48 Z2463 48),Z7021,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨(R Z190 u84 84),Z3862,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R Z5061 u84 84),Z1114,Z1114⟩,⟨(R u117 Z1903 117),(R Z5763 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z7148,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4197 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5213,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u57 Z2095 57),(R Z6786 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3047 121),(R Z7333 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z652,Z4446,Z652,Z652⟩,⟨(R Z1604 u127 127),Z5441,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u48 Z2248 48),Z6895,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3425,Z7531,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,Z7771,(R u65 Z26 65)⟩,⟨Z924,Z4964,Z924,Z924⟩,⟨Z1796,(R Z5617 u109 109),Z1796,Z1796⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7058 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨(R u7 Z1149 7),(R (R Z5102 u84 84) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1954,(R (R Z6309 u28 28) u80 80),Z1954,Z1954⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7193 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u12 Z444 12),Z4324,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1374,Z5237,Z1374,Z1374⟩,⟨Z2164,Z6810,Z2164,Z2164⟩,⟨Z3116,(R Z7412 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4494,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5468,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2276,(R Z6922 u28 28),Z2276,Z2276⟩,⟨Z3488,(R Z7590 u28 28),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,Z7824,(R u1 Z42 1)⟩,⟨Z976,Z4986,Z976,Z976⟩,⟨Z1829,Z5666,Z1829,Z1829⟩,⟨(R (R Z2611 u118 118) u122 122),Z7083,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4070,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1199,(R Z5127 u84 84),Z1199,Z1199⟩,⟨(R u7 Z1986 7),Z6737,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2933 57),Z7239,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z535,(R Z4376 u93 93),Z535,Z535⟩,⟨Z1427,Z5263,Z1427,Z1427⟩,⟨Z2198,(R Z6845 u28 28),Z2198,Z2198⟩,⟨(R u126 Z3303 126),(R (R Z7447 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4604,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1706,(R Z5515 u93 93),Z1706,Z1706⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6949 u28 28),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3528,Z7623,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3789,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5015,Z1079,Z1079⟩,⟨Z1855,Z5715,Z1855,Z1855⟩,⟨(R u116 Z2649 116),Z7124,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4141 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R Z5152 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u71 Z2022 71),Z6756,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7273,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4415 u93 93),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u62 Z1520 62),(R Z5418 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2226,Z6875,Z2226,Z2226⟩,⟨Z3353,(R Z7474 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z828 1),Z4703,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1743,(R (R Z5543 u93 93) u109 109),Z1743,Z1743⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6988,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3593,Z7698,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R Z7744 u28 28),(R u1 Z14 1)⟩,⟨(R Z889 u26 26),(R Z4929 u109 109),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1767,Z5596,Z1767,Z1767⟩,⟨(R (R u48 Z2477 48) u64 64),Z7033,(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5065 u84 84) u109 109),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1927,Z5781,Z1927,Z1927⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7155,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z404 1),Z4208,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1358,Z5220,Z1358,Z1358⟩,⟨(R u121 Z2117 121),(R Z6790 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3060 121),(R Z7343 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z657,Z4462,Z657,Z657⟩,⟨Z1614,(R Z5446 u109 109),Z1614,Z1614⟩,⟨(R u48 Z2253 48),Z6900,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3437,Z7542,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,Z7779,(R u65 Z30 65)⟩,⟨Z940,(R Z4969 u93 93),Z940,Z940⟩,⟨Z1813,(R Z5626 u109 109),Z1813,Z1813⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7063,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3915,Z291,Z291⟩,⟨(R u71 Z1165 71),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1961,Z6715,Z1961,Z1961⟩,⟨(R u120 Z2858 120),(R Z7198 u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u90 Z476 90),Z4334,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1379,Z5242,Z1379,Z1379⟩,⟨Z2173,Z6815,Z2173,Z2173⟩,⟨(R u62 Z3191 62),(R Z7418 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4523 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1672 1),Z5476,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6926,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3500,(R Z7594 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3759,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z4993,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1839 u52 52),Z5675,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2633,(R Z7097 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z326 71),Z4076,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u56 56),(R Z5132 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u7 Z1993 7),Z6741,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4384 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1459,Z5272,Z1459,Z1459⟩,⟨Z2210,Z6851,Z2210,Z2210⟩,⟨Z3319,(R (R Z7452 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u48 Z762 48),(R Z4628 u109 109),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1720,(R Z5522 u93 93),Z1720,Z1720⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6961 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3546,Z7639,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3824,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1089,Z5023,Z1089,Z1089⟩,⟨Z1859,Z5723,Z1859,Z1859⟩,⟨Z2656,(R Z7132 u28 28),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z342 7),(R Z4150 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5160 u84 84),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u48 Z2041 48),Z6760,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3018,Z7287,Z3018,Z3018⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4426,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u63 Z1560 63),(R Z5422 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2235,Z6882,Z2235,Z2235⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4907 u84 84) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1750,(R (R Z5551 u93 93) u109 109),Z1750,Z1750⟩,⟨(R u63 Z2413 63),(R Z6995 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3613,Z7708,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3661,(R Z7751 u28 28),(R u1 Z18 1)⟩,⟨(R u90 Z907 90),(R Z4952 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1779,Z5602,Z1779,Z1779⟩,⟨Z2507,Z7042,Z2507,Z2507⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3876,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5089 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1936,Z5802,Z1936,Z1936⟩,⟨(R (R u117 Z2771 117) u125 125),Z7166,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u28 28),(R Z5225 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2131 u109 109),Z6795,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7359 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z677,Z4478,Z677,Z677⟩,⟨(R (R Z1631 u28 28) u64 64),Z5454,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u12 Z2257 12),Z6906,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3446,Z7561,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3715,Z7793,(R u65 Z34 65)⟩,⟨Z958,(R Z4974 u93 93),Z958,Z958⟩,⟨Z1817,Z5641,Z1817,Z1817⟩,⟨(R Z2581 u52 52),(R (R Z7072 u28 28) u80 80),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨Z295,Z3955,Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5115 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z1971 u118 118),Z6720,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7206,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u90 Z486 90),Z4347,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1388,Z5249,Z1388,Z1388⟩,⟨(R Z2183 u122 122),Z6832,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u126 Z3202 126),(R (R Z7434 u28 28) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4570,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2308,Z6931,Z2308,Z2308⟩,⟨Z3506,Z7600,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1046 u53 53),Z5000,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1846,(R Z5685 u109 109),Z1846,Z1846⟩,⟨(R u116 Z2640 116),Z7102,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u71 Z330 71),Z4103,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5139 u84 84),Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z6745,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),(R Z7256 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4391 u93 93) u109 109),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1471 u61 61),Z5280,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2217,Z6858,Z2217,Z2217⟩,⟨Z3326,(R Z7457 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u48 Z774 48),(R Z4642 u109 109),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1729,(R Z5530 u93 93),Z1729,Z1729⟩,⟨(R u62 Z2367 62),Z6968,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3559,Z7656,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3835,Z141,Z141⟩,⟨Z1097,(R Z5031 u109 109),Z1097,Z1097⟩,⟨(R u116 Z1863 116),Z5738,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7138,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4165 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R Z5178 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 Z2068 120),Z6776,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3022 57),(R Z7299 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z618,Z4430,Z618,Z618⟩,⟨(R u63 Z1569 63),(R Z5429 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2239,Z6887,Z2239,Z2239⟩,⟨Z3384,Z7503,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z854 65),(R Z4911 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1754,(R (R Z5560 u93 93) u109 109),Z1754,Z1754⟩,⟨(R (R Z2449 u109 109) u112 112),Z7004,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3618,Z7723,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3670,(R Z7760 u28 28),(R u65 Z22 65)⟩,⟨(R Z913 u84 84),Z4956,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1789,(R Z5609 u109 109),Z1789,Z1789⟩,⟨(R u121 Z2535 121),Z7046,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z247,Z3880,Z247,Z247⟩,⟨(R u7 Z1143 7),(R (R Z5094 u84 84) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1949,(R Z5826 u109 109),Z1949,Z1949⟩,⟨(R (R Z2795 u53 53) u56 56),Z7179,(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4316 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,(R Z5230 u93 93),Z1369,Z1369⟩,⟨Z2159,Z6801,Z2159,Z2159⟩,⟨(R u116 Z3105 116),(R Z7403 u80 80),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z687,(R Z4484 u109 109),Z687,Z687⟩,⟨(R (R Z1653 u80 80) u94 94),Z5459,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u48 (R u12 Z2261 12) 48),Z6914,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3452,Z7581,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,Z7808,(R u1 Z38 1)⟩,⟨(R Z968 u84 84),Z4981,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1822,Z5658,Z1822,Z1822⟩,⟨(R Z2586 u52 52),(R Z7076 u80 80),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4064,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R Z5119 u84 84) u109 109),Z1182,Z1182⟩,⟨(R Z1976 u118 118),Z6731,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7223,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u12 Z499 12),Z4363,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1392,Z5256,Z1392,Z1392⟩,⟨(R Z2188 u122 122),(R Z6840 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7440 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4590 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5510 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2319 u61 61),(R Z6939 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3519,Z7608,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1062 117),Z5007,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1851,Z5708,Z1851,Z1851⟩,⟨(R u116 Z2645 116),Z7109,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z334,(R Z4130 u84 84),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5146 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u71 Z2016 71),Z6751,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),Z7261,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4402 u93 93),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u62 Z1509 62),(R Z5290 u109 109),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2222,Z6865,Z2222,Z2222⟩,⟨Z3339,(R Z7464 u80 80),Z3339,Z3339⟩⟩,⟨⟨Z811,Z4675,Z811,Z811⟩,⟨Z1736,(R Z5536 u93 93),Z1736,Z1736⟩,⟨(R u126 Z2394 126),Z6978,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3577,(R Z7693 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3858,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1102,Z5049,Z1102,Z1102⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7142,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4183 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u90 Z1328 90),Z5209,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2083,(R Z6782 u80 80),Z2083,Z2083⟩,⟨(R u57 Z3032 57),(R Z7304 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z646 u93 93),Z4436,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1600 u93 93),Z5434,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u48 Z2243 48),(R Z6891 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3390,Z7515,Z3390,Z3390⟩⟩,⟨⟨Z868,(R Z4919 u84 84),Z868,Z868⟩,⟨Z1758,(R Z5575 u93 93),Z1758,Z1758⟩,⟨(R u48 Z2455 48),Z7013,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3633,(R Z7734 u28 28),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38244 ok38244)
