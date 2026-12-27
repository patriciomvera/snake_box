import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s26413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053944576715079738) (lf 90117) (lf 90117)) (node (lf 1400875) (lf 1080987063388209192) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248672278) (lf 1117015866581385312) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424537) (lf 101165807747104) (lf 3424537) (lf 3424537))) (node (node (lf 112711552835717) (lf 1035951066443415563) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695672361) (lf 9150566939844758159404) (lf 62125695672361) (lf 62125695672361)) (node (lf 6913024067) (lf 8855491117547673960538) (lf 6913024067) (lf 6913024067)) (lf 3293521)) (node (node (lf 47832447000599) (lf 864793387331960856) (lf 47832447000599) (lf 47832447000599)) (node (lf 12550824091) (lf 8486511180285328752694) (lf 12550824091) (lf 12550824091)) (node (lf 16175177963) (lf 765702099425329160) (lf 16175177963) (lf 16175177963)) (lf 3539321)) (node (node (lf 6509830161) (lf 1008900880973791272) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456714) (lf 9150666026733141884986) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147447) (lf 101165002522644) (lf 8121147447) (lf 8121147447)) (lf 126453166161960))) (node (node (node (lf 1204359) (lf 1053947874981527616) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 819749695953223724) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 122610245066955) (lf 1117009263874195540) (lf 122610245066955) (lf 122610245066955)) (node (lf 3457321) (lf 1071957877390688292) (lf 3457321) (lf 3457321))) (node (node (lf 1302663) (lf 1080990363466727526) (lf 1302663) (lf 1302663)) (node (lf 1080961229026328720) (lf 7822257256844736544822) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 13134604257418382180388) (lf 9150666049822886068324) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490139)) (node (node (lf 1269787) (lf 1035933474257109016) (lf 1269787) (lf 1269787)) (node (lf 1532063) (lf 8043645209526441345082) (lf 1532063) (lf 1532063)) (node (lf 13503521126143666798638) (lf 5534689831825006821388) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 9060401163)) (node (node (lf 3422871587) (lf 112162668757032) (lf 3422871587) (lf 3422871587)) (node (lf 6375989323) (lf 8855392024062220468288) (lf 6375989323) (lf 6375989323)) (node (lf 1007707) (lf 6494001593950499291158) (lf 1007707) (lf 1007707)) (lf 981879286095626284))) (node (node (node (lf 4630683653) (lf 136353133158520) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 9150422824656682041388) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832853205) (lf 8855491114249139077204) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 101166881472560) (lf 3522871) (lf 3522871))) (node (node (lf 5436219409) (lf 5771690008) (lf 5436219409) (lf 5436219409)) (node (lf 12416606357) (lf 8633941017687197483062) (lf 12416606357) (lf 12416606357)) (node (lf 16711999717) (lf 101166881873968) (lf 16711999717) (lf 16711999717)) (lf 3539301)) (node (node (lf 4093911061) (lf 123151745466392) (lf 4093911061) (lf 4093911061)) (node (lf 5033730115) (lf 8043735281518988918842) (lf 5033730115) (lf 5033730115)) (node (lf 1657386792662171728) (lf 6125039685380314759180) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 119855827861528)) (node (node (lf 55528088969221) (lf 1080969471201902632) (lf 55528088969221) (lf 55528088969221)) (node (lf 5704933443) (lf 9150593972437638709312) (lf 5704933443) (lf 5704933443)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075)) (lf 112162400985142))) (node (node (node (lf 9740061023700435124228) (lf 126452897726550) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 1053954474534322220) (lf 3154468903) (lf 3154468903)) (node (lf 1008928926708908190) (lf 1080990361923141718) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195205)) (node (node (lf 14161207443) (lf 1035922479140667416) (lf 14161207443) (lf 14161207443)) (node (lf 11437512780695877238806) (lf 8634031089679745056822) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 109412288167125515646877738) (lf 720658405899026440) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441009)) (node (node (lf 1319071) (lf 1035953265466703896) (lf 1319071) (lf 1319071)) (node (lf 1663051) (lf 8634058113476532584506) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 5903651739295679725588) (lf 1007667) (lf 1007667)) (lf 102263909990440)) (node (node (lf 56628540203047) (lf 1053958868151468072) (lf 56628540203047) (lf 56628540203047)) (node (lf 12544308438262509879316) (lf 1080980472492589140) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3244301) (lf 8191147086930162090010) (lf 3244301) (lf 3244301)) (lf 1053942377691824182)))) (node (node (node (node (lf 155659) (lf 1116994971498381370) (lf 155659) (lf 155659)) (node (lf 90067113590792198824411146) (lf 1080989262411497512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 2040033) (lf 1117018065604640868) (lf 2040033) (lf 2040033)) (node (lf 3375389) (lf 1071957877122252832) (lf 3375389) (lf 3375389))) (node (node (lf 918828891447050372) (lf 1117015861950873696) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91880723694654925561987088) (lf 9150593961442522431532) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15369789635) (lf 8634103170363527299168) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 84023517438318590189256710) (lf 981886979388424216) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362575931) (lf 8486529194683838267446) (lf 4362575931) (lf 4362575931)) (node (lf 16175177957) (lf 101166210138120) (lf 16175177957) (lf 16175177957)) (lf 3391869)) (node (node (lf 53330676293649) (lf 864791188308672552) (lf 53330676293649) (lf 53330676293649)) (node (lf 129757137707210) (lf 1008918479602712640) (lf 129757137707210) (lf 129757137707210)) (node (lf 2040055) (lf 6125012669280108625942) (lf 2040055) (lf 2040055)) (lf 131950724382760))) (node (node (node (lf 1335435) (lf 1116998269764829248) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 8855256905078282829868) (lf 26941055131661) (lf 26941055131661)) (node (lf 999920078253867162) (lf 8855419056655101018196) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3309867) (lf 792724798580326438) (lf 3309867) (lf 3309867))) (node (node (lf 1695903) (lf 1080992562489983082) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8412553067204515938358) (lf 1466419) (lf 1466419)) (node (lf 129757741858980) (lf 9150666053121420951658) (lf 129757741858980) (lf 129757741858980)) (lf 3375457)) (node (node (lf 837756402512576650) (lf 119860458373144) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1581121) (lf 8855301948771138011194) (lf 1581121) (lf 1581121)) (node (lf 16175194347) (lf 828743704692031500) (lf 16175194347) (lf 16175194347)) (lf 94567328481304)) (node (node (lf 11476967587) (lf 1008908577555300392) (lf 11476967587) (lf 11476967587)) (node (lf 14966972619) (lf 1026926274868330560) (lf 14966972619) (lf 14966972619)) (node (lf 958525) (lf 6494019608349008805910) (lf 958525) (lf 958525)) (lf 1053936879865249836))) (node (node (node (lf 11074183301) (lf 981901276328181844) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 8265006130714777223212) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804045) (lf 1035947767908483158) (lf 14832804045) (lf 14832804045)) (node (lf 3473723) (lf 96761721421872) (lf 3473723) (lf 3473723))) (node (node (lf 96767761850508) (lf 126450682626072) (lf 96767761850508) (lf 96767761850508)) (node (lf 12349489300) (lf 112162400550966) (lf 12349489300) (lf 12349489300)) (node (lf 2040039) (lf 693631310173929480) (lf 2040039) (lf 2040039)) (lf 3457383)) (node (node (lf 10478164998020239933460) (lf 136347495612440) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 14161633475) (lf 8634031091878768312378) (lf 14161633475) (lf 14161633475)) (node (lf 16175194349) (lf 6272631652368769122316) (lf 16175194349) (lf 16175194349)) (lf 125353386082328)) (node (node (lf 15369281699) (lf 119860458373160) (lf 15369281699) (lf 15369281699)) (node (lf 6107586627) (lf 9150611986836148224064) (lf 6107586627) (lf 6107586627)) (node (lf 3482023) (lf 6272613645666841002010) (lf 3482023) (lf 3482023)) (lf 100061329932299))) (node (node (node (lf 221195) (lf 136348502523990) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 8043735273822407524396) (lf 16040468655) (lf 16040468655)) (node (lf 1585320401457348688) (lf 1117024657037197398) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3211591)) (node (node (lf 1220629) (lf 837769590141796376) (lf 1220629) (lf 1220629)) (node (lf 12282388631) (lf 1008906378532274230) (lf 12282388631) (lf 12282388631)) (node (lf 1071986469458690250) (lf 82468069883912) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3391859)) (node (node (lf 14966579355) (lf 1053968763756265496) (lf 14966579355) (lf 14966579355)) (node (lf 12175328513094792527882) (lf 8486511182484352008250) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2023635) (lf 828747003763834900) (lf 2023635) (lf 2023635)) (lf 116557292929064)) (node (node (lf 127005875298467) (lf 123151745466408) (lf 127005875298467) (lf 127005875298467)) (node (lf 14832804051) (lf 126457528238166) (lf 14832804051) (lf 14832804051)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535)) (lf 1116992772475125814)))) (node (node (node (node (lf 548883) (lf 981890280943468608) (lf 548883) (lf 548883)) (node (lf 102815948431523) (lf 1117019159478976552) (lf 102815948431523) (lf 102815948431523)) (node (lf 51133398278171) (lf 1080992567120494698) (lf 51133398278171) (lf 51133398278171)) (node (lf 3522845) (lf 747687702794911780) (lf 3522845) (lf 3522845))) (node (node (lf 1187979) (lf 1053967666190827620) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 8634112148975479734316) (lf 132503030849709) (lf 132503030849709)) (node (lf 15504007331) (lf 8855473106447699329120) (lf 15504007331) (lf 15504007331)) (lf 3539285)) (node (node (lf 100066162565254) (lf 1053944574500093976) (lf 100066162565254) (lf 100066162565254)) (node (lf 532541) (lf 8855473083357955145782) (lf 532541) (lf 532541)) (node (lf 15906676909) (lf 96761721257992) (lf 15906676909) (lf 15906676909)) (lf 3506557)) (node (node (lf 105563922088080) (lf 981884780365135912) (lf 105563922088080) (lf 105563922088080)) (node (lf 1062970472097464460) (lf 1080976073640771648) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16577781943) (lf 6125039690877872898070) (lf 16577781943) (lf 16577781943)) (lf 819749699509993516))) (node (node (node (lf 1597603) (lf 13691314262) (lf 1597603) (lf 1597603)) (node (lf 59926403964941) (lf 7822257251347178405932) (lf 59926403964941) (lf 59926403964941)) (node (lf 1810525) (lf 8634085149367948017748) (lf 1810525) (lf 1810525)) (node (lf 3522861) (lf 101166210400294) (lf 3522861) (lf 3522861))) (node (node (lf 1140957193) (lf 1117024658043895920) (lf 1140957193) (lf 1140957193)) (node (lf 3959840803) (lf 9150422830154240180278) (lf 3959840803) (lf 3959840803)) (node (lf 13208400242012121219110) (lf 765696606900404250) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3490145)) (node (node (lf 8043618172539877081226) (lf 128656551526424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 175926222913568) (lf 981896881435787322) (lf 175926222913568) (lf 175926222913568)) (node (lf 16040943847) (lf 6493929530858903093260) (lf 16040943847) (lf 16040943847)) (lf 102263641554968)) (node (node (lf 12013854883) (lf 1116994970222805032) (lf 12013854883) (lf 12013854883)) (node (lf 62128917192721) (lf 8265123235300205346880) (lf 62128917192721) (lf 62128917192721)) (node (lf 14020074998952721350716) (lf 792716003158392854) (lf 14020074998952721350716) (lf 14020074998952721350716)) (lf 1116987273641295879))) (node (node (node (lf 319495) (lf 1053958870366240852) (lf 319495) (lf 319495)) (node (lf 1062946280693907620) (lf 8855301941074556616748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332690001999) (lf 1035951066443415638) (lf 53332690001999) (lf 53332690001999)) (node (lf 3375425) (lf 999895880608383024) (lf 3375425) (lf 3375425))) (node (node (lf 5570224147) (lf 819749693805658136) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 1053954475205410870) (lf 1499191) (lf 1499191)) (node (lf 2040049) (lf 792710503452475400) (lf 2040049) (lf 2040049)) (lf 3441003)) (node (node (lf 2214846491) (lf 1053962166686400536) (lf 2214846491) (lf 2214846491)) (node (lf 55531042021381) (lf 1008908577555529786) (lf 55531042021381) (lf 55531042021381)) (node (lf 974965) (lf 828759097855049740) (lf 974965) (lf 974965)) (lf 128651921014808)) (node (node (lf 1026915284114751620) (lf 128656551526440) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 8855491103254022799424) (lf 14295916739) (lf 14295916739)) (node (lf 3178761) (lf 6493992588950267789338) (lf 3178761) (lf 3178761)) (lf 1008906381149601846))) (node (node (node (lf 1269899) (lf 1026940571136852058) (lf 1269899) (lf 1269899)) (node (lf 1433767) (lf 8855392013067104190508) (lf 1433767) (lf 1433767)) (node (lf 15101321377) (lf 8855446081551400173658) (lf 15101321377) (lf 15101321377)) (lf 3342663)) (node (node (lf 46730922074117) (lf 100061329932312) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711688377) (lf 1080963973643943990) (lf 16711688377) (lf 16711688377)) (node (lf 1071985919098699946) (lf 765696601867108360) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3539315)) (node (node (lf 1318945) (lf 1117021358502264856) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 8486529196882861523002) (lf 120410282221763) (lf 120410282221763)) (node (lf 1728691) (lf 6493974571253223391252) (lf 1728691) (lf 1728691)) (lf 9328836648)) (node (node (lf 1035927981061849222) (lf 131948912230440) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120960574963860) (lf 1035947774753685594) (lf 120960574963860) (lf 120960574963860)) (node (lf 3326223) (lf 747685504442744864) (lf 3326223) (lf 3326223)) (lf 102263910219834)))) (node (node (node (node (lf 1138821) (lf 1026926274868150283) (lf 1138821) (lf 1138821)) (node (lf 6862972516324592599178) (lf 6863008545114027376684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 104576584816600607743361050) (lf 1026937269984608340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3211559) (lf 792723699068698660) (lf 3211559) (lf 3211559))) (node (node (lf 1695889) (lf 1117018060974129252) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 9150638997438796218412) (lf 132503030833297) (lf 132503030833297)) (node (lf 1876069) (lf 9150666047623862812768) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 18143619768329) (lf 954868679756480536) (lf 18143619768329) (lf 18143619768329)) (node (lf 1581231) (lf 9150666024534118629430) (lf 1581231) (lf 1581231)) (node (lf 62129856929895) (lf 111063023042568) (lf 62129856929895) (lf 62129856929895)) (lf 9060024331)) (node (node (lf 1008911880453079184) (lf 1053942375476805672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 8191075027137100775446) (lf 206716307161204) (lf 206716307161204)) (lf 112161729896492))) (node (node (node (lf 2483101701) (lf 126457528238091) (lf 2483101701) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 8412553061706957799468) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510321749) (lf 8634103163766457532500) (lf 6510321749) (lf 6510321749)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873))) (node (node (lf 3288473609) (lf 102258474024984) (lf 3288473609) (lf 3288473609)) (node (lf 1466531) (lf 8043645207327418089526) (lf 1466531) (lf 1466531)) (node (lf 16577847527) (lf 792721503602212896) (lf 16577847527) (lf 16577847527)) (lf 3391845)) (node (node (lf 6241394715) (lf 1026937269984591896) (lf 6241394715) (lf 6241394715)) (node (lf 12953460897) (lf 1053954475473846330) (lf 12953460897) (lf 12953460897)) (node (lf 8855513644349823500462) (lf 6272586616372495335436) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 13691314200)) (node (node (lf 8338730055520019054755) (lf 981890277923356712) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1513271053890756624) (lf 8412724209487914467392) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 2023647) (lf 101165136658454) (lf 2023647) (lf 2023647)) (lf 837769595577647158))) (node (node (node (lf 22541666164741) (lf 119855827861590) (lf 22541666164741) (lf 22541666164741)) (node (lf 1433647) (lf 981896880496263212) (lf 1433647) (lf 1433647)) (node (lf 15101321435) (lf 1053967664244621398) (lf 15101321435) (lf 15101321435)) (node (lf 3506497) (lf 122058139484240) (lf 3506497) (lf 3506497))) (node (node (lf 12013707411) (lf 954857684640038936) (lf 12013707411) (lf 12013707411)) (node (lf 1396180759362289702) (lf 8043735279319965663286) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 59930565173291) (lf 747678904554258440) (lf 59930565173291) (lf 59930565173291)) (lf 3285391)) (node (node (lf 6375596059) (lf 1035951066443415576) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 1116994970223034426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 974931) (lf 6124994653782087483412) (lf 974931) (lf 974931)) (lf 136348770959384)) (node (node (lf 30239724216359) (lf 981901273039798312) (lf 30239724216359) (lf 30239724216359)) (node (lf 981901281160872082) (lf 1008922878454530132) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449)) (lf 1026920779927552054))) (node (node (node (lf 3020038157) (lf 1117012563684425818) (lf 3020038157) (lf 3020038157)) (node (lf 26941189365801) (lf 1116987273641639980) (lf 26941189365801) (lf 26941189365801)) (node (lf 6913040483) (lf 8855464095949909688410) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 30238247673875) (lf 1035927976698888216) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104750433446281242) (lf 8634058111277509328950) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 7315742765) (lf 765699900402040840) (lf 7315742765) (lf 7315742765)) (lf 3424633)) (node (node (lf 53328528793625) (lf 864785690750451752) (lf 53328528793625) (lf 53328528793625)) (node (lf 129206509461699) (lf 8634112156672061128762) (lf 129206509461699) (lf 129206509461699)) (node (lf 958549) (lf 6493992585651732906004) (lf 958549) (lf 958549)) (lf 125353386082344)) (node (node (lf 26940786663433) (lf 1117012562409111592) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 1026943874033811552) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293463) (lf 7453277327278972731424) (lf 3293463) (lf 3293463)) (lf 1026922978950807610))))) (node (node (node (node (node (lf 155653) (lf 1080966174210916410) (lf 155653) (lf 155653)) (node (lf 58827831877675) (lf 1117015860944044072) (lf 58827831877675) (lf 58827831877675)) (node (lf 1843413) (lf 1035953272311824484) (lf 1843413) (lf 1843413)) (node (lf 3490073) (lf 909828290536620064) (lf 3490073) (lf 3490073))) (node (node (lf 774698310208405636) (lf 1053965467167572064) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62126769446957) (lf 8412724198492798189612) (lf 62126769446957) (lf 62126769446957)) (node (lf 6913024035) (lf 9150639022727563657306) (lf 6913024035) (lf 6913024035)) (lf 3342673)) (node (node (lf 47832446984211) (lf 112162668757016) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550758555) (lf 8634085132875273601078) (lf 12550758555) (lf 12550758555)) (node (lf 15906726117) (lf 792723697592205320) (lf 15906726117) (lf 15906726117)) (lf 3187075)) (node (node (lf 6510092321) (lf 1053936877918584872) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 954875284074168384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 999900282278887444) (lf 7986798679) (lf 7986798679)) (lf 128651921014824))) (node (node (node (lf 1335431) (lf 1053947873035026443) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 8043600165833586163756) (lf 1417261) (lf 1417261)) (node (lf 122610245001371) (lf 8265123246295321624660) (lf 122610245001371) (lf 122610245001371)) (node (lf 3522857) (lf 6494019617145101828134) (lf 3522857) (lf 3522857))) (node (node (lf 1433735) (lf 1080990363735162982) (lf 1433735) (lf 1433735)) (node (lf 8855301943827497320592) (lf 837769592020877366) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15906676963) (lf 8855491124144743727206) (lf 15906676963) (lf 15906676963)) (lf 3162463)) (node (node (lf 6107389979) (lf 1053947873035026456) (lf 6107389979) (lf 6107389979)) (node (lf 1499311) (lf 8265006138411358617658) (lf 1499311) (lf 1499311)) (node (lf 13503521126143398363182) (lf 6051198665889813790732) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 123154362793995)) (node (node (lf 6644097059) (lf 954865381221548072) (lf 6644097059) (lf 6644097059)) (node (lf 7449731147) (lf 9150539929242110165056) (lf 7449731147) (lf 7449731147)) (node (lf 1007675) (lf 828753600967917590) (lf 1007675) (lf 1007675)) (lf 1008900883591462956))) (node (node (node (lf 4630814725) (lf 136353133191288) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 918839888643096620) (lf 130303739125925) (lf 130303739125925)) (node (lf 14832853197) (lf 9150639019429028773972) (lf 14832853197) (lf 14832853197)) (node (lf 3359035) (lf 101166881488944) (lf 3359035) (lf 3359035))) (node (node (lf 10805715085) (lf 119852807553048) (lf 10805715085) (lf 10805715085)) (node (lf 12013838485) (lf 8855301946572114755638) (lf 12013838485) (lf 12013838485)) (node (lf 1892581) (lf 101166881923120) (lf 1892581) (lf 1892581)) (lf 3359079)) (node (node (lf 6241394709) (lf 126450683002904) (lf 6241394709) (lf 6241394709)) (node (lf 5570601027) (lf 8265096210403906191418) (lf 5570601027) (lf 5570601027)) (node (lf 1657386792662171696) (lf 6272613637970259607564) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 119856096296984)) (node (node (lf 10773096719422698307588) (lf 1116998268757737512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 5704933395) (lf 8486529200181396406336) (lf 5704933395) (lf 5704933395)) (node (lf 3195139) (lf 82468741365782) (lf 3195139) (lf 3195139)) (lf 954863185621057590))) (node (node (node (lf 9740061028098951421958) (lf 126453166162006) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7449468967) (lf 1080976072298594348) (lf 7449468967) (lf 7449468967)) (node (lf 1843297) (lf 1117019159478976598) (lf 1843297) (lf 1843297)) (lf 3227973)) (node (node (lf 12013756563) (lf 1053936877918584856) (lf 12013756563) (lf 12013756563)) (node (lf 12416639143) (lf 8855392018564662329398) (lf 12416639143) (lf 12416639143)) (node (lf 131407411962059) (lf 747680004065902600) (lf 131407411962059) (lf 131407411962059)) (lf 3457393)) (node (node (lf 14966595743) (lf 1053967664244621336) (lf 14966595743) (lf 14966595743)) (node (lf 58829979639883) (lf 8855419042361449857082) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 6051225691885624573972) (lf 811059) (lf 811059)) (lf 105562176487464)) (node (node (lf 88858040197222780681601030) (lf 1080980466318344232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12544308434414017740820) (lf 1117009269511618644) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3293453) (lf 101165405175834) (lf 3293453) (lf 3293453)) (lf 1080963975187660854)))) (node (node (node (node (lf 286731) (lf 112163072041024) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16644833492) (lf 1053968770332967014) (lf 16644833492) (lf 16644833492)) (node (lf 3391773) (lf 6272640672762163413028) (lf 3391773) (lf 3391773))) (node (node (lf 253969) (lf 1117015862219309152) (lf 253969) (lf 253969)) (node (lf 91882494582086001678942224) (lf 8634103141776224976940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15369789603) (lf 8855464099248444571744) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 84023517546408279781031942) (lf 1008908577555300376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 8855464076158700388406) (lf 4094124077) (lf 4094124077)) (node (lf 16175177933) (lf 91264163037192) (lf 16175177933) (lf 16175177933)) (lf 3416479)) (node (node (lf 87046201075363972919787536) (lf 112162400288808) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 120960038027404) (lf 1026932878112227392) (lf 120960038027404) (lf 120960038027404)) (node (lf 16712130743) (lf 6272586621870053474326) (lf 16712130743) (lf 16712130743)) (lf 136348502523944))) (node (node (node (lf 1597579) (lf 1116998270033264704) (lf 1597579) (lf 1597579)) (node (lf 33538124898341) (lf 9150404810258172526636) (lf 33538124898341) (lf 33538124898341)) (node (lf 999920078253801626) (lf 9150566961834990714964) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3375405) (lf 7453277330577507614758) (lf 3375405) (lf 3375405))) (node (node (lf 1695919) (lf 1080992562758418538) (lf 1695919) (lf 1695919)) (node (lf 3959873587) (lf 8486340043499488362550) (lf 3959873587) (lf 3959873587)) (node (lf 1892455) (lf 12349038600) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 981871590588432522) (lf 123158993305624) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 175926223011888) (lf 9150449853951027707962) (lf 175926223011888) (lf 175926223011888)) (node (lf 132507192090799) (lf 5903633720499123699724) (lf 132507192090799) (lf 132507192090799)) (lf 100064618266648)) (node (node (lf 12013838499) (lf 1026922976333217832) (lf 12013838499) (lf 12013838499)) (node (lf 16040714443) (lf 1053947873035206720) (lf 16040714443) (lf 16040714443)) (node (lf 893021) (lf 828755799991205910) (lf 893021) (lf 893021)) (lf 1053936880133685292))) (node (node (node (lf 1105927) (lf 1008922874092453972) (lf 1105927) (lf 1105927)) (node (lf 130304007577741) (lf 8412580083304722071596) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008927827197329612) (lf 1053962166686400598) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3506491) (lf 1071953475719954480) (lf 3506491) (lf 3506491))) (node (node (lf 1204243) (lf 128649974317080) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 1008918478931623990) (lf 101167016476820) (lf 101167016476820)) (node (lf 16712081637) (lf 720652908340805640) (lf 16712081637) (lf 16712081637)) (lf 3539303)) (node (node (lf 10478164998020239933452) (lf 1008926169741606936) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 15235375299) (lf 8855392020763685584954) (lf 15235375299) (lf 15235375299)) (node (lf 16175194289) (lf 828752500785184780) (lf 16175194289) (lf 16175194289)) (lf 126452897726488)) (node (node (lf 11611185285) (lf 123158993305640) (lf 11611185285) (lf 11611185285)) (node (lf 6107586579) (lf 8634112159970596012096) (lf 6107586579) (lf 6107586579)) (node (lf 3514795) (lf 6493974574551758274586) (lf 3514795) (lf 3514795)) (lf 100064886964278))) (node (node (node (lf 352267) (lf 136348770959446) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 1585320401457348640) (lf 8412724223781565628506) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3227975)) (node (node (lf 46730922074131) (lf 864791188308672536) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 1026920777310191670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1071986469458690218) (lf 999881586956746760) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3424627)) (node (node (lf 1302679) (lf 1080990361923141656) (lf 1302679) (lf 1302679)) (node (lf 113813212455107) (lf 8634085135074296856634) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023603) (lf 6051252713483388846100) (lf 2023603) (lf 2023603)) (lf 116557561364520)) (node (node (lf 127005875364007) (lf 125351037157416) (lf 127005875364007) (lf 127005875364007)) (node (lf 14295916693) (lf 131955086458966) (lf 14295916693) (lf 14295916693)) (node (lf 3244303) (lf 6272640670563140157472) (lf 3244303) (lf 3244303)) (lf 112162669420602)))) (node (node (node (node (lf 548899) (lf 1008911878707740736) (lf 548899) (lf 548899)) (node (lf 129205167038635) (lf 1080992560946429992) (lf 129205167038635) (lf 129205167038635)) (node (lf 52232909905995) (lf 1117021364139524202) (lf 52232909905995) (lf 52232909905995)) (node (lf 3277089) (lf 6494019616045590200356) (lf 3277089) (lf 3277089))) (node (node (lf 1187975) (lf 1053967666459263076) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 8855473077860397006892) (lf 132504104607919) (lf 132504104607919)) (node (lf 15772442819) (lf 9150621011627589025888) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 819742003734659206) (lf 1080966172666970136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 499757) (lf 9150620988537844842550) (lf 499757) (lf 499757)) (node (lf 15906480301) (lf 1071953475719790600) (lf 15906480301) (lf 15906480301)) (lf 3539325)) (node (node (lf 123156108132496) (lf 1008906378532012072) (lf 123156108132496) (lf 123156108132496)) (node (lf 129757137707148) (lf 1117004870659801152) (lf 129757137707148) (lf 129757137707148)) (node (lf 2039929) (lf 6493974572352735019030) (lf 2039929) (lf 2039929)) (lf 837764098019508268))) (node (node (node (lf 7158066364012550996100) (lf 119860458774618) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350181) (lf 837764094462738476) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510321755) (lf 8855446078252865290324) (lf 6510321755) (lf 6510321755)) (node (lf 3178801) (lf 909828290939273254) (lf 3178801) (lf 3178801))) (node (node (lf 3288473613) (lf 1117024658312331376) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 918839889314185270) (lf 3959840787) (lf 3959840787)) (node (lf 13208400238163494748198) (lf 101165405528090) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3514795)) (node (node (lf 2214813717) (lf 131955086458904) (lf 2214813717) (lf 2214813717)) (node (lf 1441187618913386528) (lf 1008918479200059450) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16040943823) (lf 828744804203675660) (lf 16040943823) (lf 16040943823)) (lf 102258473893899)) (node (node (lf 15235080355) (lf 112163071459368) (lf 15235080355) (lf 15235080355)) (node (lf 1513262256791076880) (lf 8412697187890150195264) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1941725) (lf 8191147084731138834454) (lf 1941725) (lf 1941725)) (lf 1116987274648551468))) (node (node (node (lf 581639) (lf 1080980468130512980) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 9150449846254446313516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332690001951) (lf 1053965465221333078) (lf 53332690001951) (lf 53332690001951)) (node (lf 3408193) (lf 12348604484) (lf 3408193) (lf 3408193))) (node (node (lf 5570256915) (lf 837764092583575576) (lf 5570256915) (lf 5570256915)) (node (lf 30239992635415) (lf 1080976072969682998) (lf 30239992635415) (lf 30239992635415)) (node (lf 136355549855972) (lf 675621309442588680) (lf 136355549855972) (lf 136355549855972)) (lf 3457387)) (node (node (lf 2214846487) (lf 1080983764853276696) (lf 2214846487) (lf 2214846487)) (node (lf 1459212463387459588) (lf 1026922976333447226) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 958547) (lf 101164465651724) (lf 958547) (lf 958547)) (lf 128652189450264)) (node (node (lf 1368103) (lf 131955086458920) (lf 1368103) (lf 1368103)) (node (lf 14295916691) (lf 9150639008433912496192) (lf 14295916691) (lf 14295916691)) (node (lf 3211529) (lf 828752501724708890) (lf 3211529) (lf 3211529)) (lf 1008906381418037302))) (node (node (node (lf 1400971) (lf 1035947767908483083) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 9150539918246993887276) (lf 16040452263) (lf 16040452263)) (node (lf 15101304993) (lf 9150593986731289870426) (lf 15101304993) (lf 15101304993)) (lf 3162443)) (node (node (lf 14295408787) (lf 981884780365135896) (lf 14295408787) (lf 14295408787)) (node (lf 136352328261814) (lf 1116992771199778870) (lf 136352328261814) (lf 136352328261814)) (node (lf 1941613) (lf 101165404733448) (lf 1941613) (lf 1941613)) (lf 3252619)) (node (node (lf 2214846489) (lf 1117024657037197336) (lf 2214846489) (lf 2214846489)) (node (lf 129206375243971) (lf 8634103149472806371386) (lf 129206375243971) (lf 129206375243971)) (node (lf 135255098540210) (lf 828750302298767380) (lf 135255098540210) (lf 135255098540210)) (lf 119856096297000)) (node (node (lf 1035927981531652230) (lf 136347495612456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 52232641470535) (lf 1053962173263200346) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162391) (lf 6494019613846566944800) (lf 3162391) (lf 3162391)) (lf 981886982677020730)))) (node (node (node (node (lf 1204357) (lf 1035933476472012864) (lf 1204357) (lf 1204357)) (node (lf 8633859947400709554314) (lf 7084369473998944649260) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610379350219) (lf 1035944469373567060) (lf 122610379350219) (lf 122610379350219)) (node (lf 3227943) (lf 101166076182564) (lf 3227943) (lf 3227943))) (node (node (lf 1302667) (lf 1117018061242564708) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 9150666019036560490540) (lf 132504104607889) (lf 132504104607889)) (node (lf 59930162520133) (lf 9150621013826612281444) (lf 59930162520133) (lf 59930162520133)) (lf 3391835)) (node (node (lf 18143619751945) (lf 981890277923356696) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581215) (lf 918839889582620730) (lf 1581215) (lf 1581215)) (node (lf 62129856929839) (lf 12348686344) (lf 62129856929839) (lf 62129856929839)) (lf 100064886702087)) (node (node (lf 123158188531856) (lf 1080963973643681832) (lf 123158188531856) (lf 123158188531856)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 25233924212) (lf 6272631657866327261206) (lf 25233924212) (lf 25233924212)) (lf 954857688062918700))) (node (node (node (lf 4630585349) (lf 128656551796842) (lf 4630585349) (lf 4630585349)) (node (lf 90673421238057828838834188) (lf 8486340038001930223660) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 794717) (lf 9150611997831264501844) (lf 794717) (lf 794717)) (node (lf 3359031) (lf 828759099868315690) (lf 3359031) (lf 3359031))) (node (node (lf 5435957257) (lf 105557411561496) (lf 5435957257) (lf 5435957257)) (node (lf 1466515) (lf 8265006136212335362102) (lf 1466515) (lf 1466515)) (node (lf 16040911015) (lf 101166076616740) (lf 16040911015) (lf 16040911015)) (lf 3424613)) (node (node (lf 1812111373) (lf 1035944469373550616) (lf 1812111373) (lf 1812111373)) (node (lf 106115288670369) (lf 1080976073238118458) (lf 106115288670369) (lf 106115288670369)) (node (lf 1974385) (lf 6493947545257412608012) (lf 1974385) (lf 1974385)) (lf 13691346968)) (node (node (lf 1351717) (lf 1008911876090232872) (lf 1351717) (lf 1351717)) (node (lf 1728595) (lf 8486511185782886891584) (lf 1728595) (lf 1728595)) (node (lf 1958111) (lf 909828289865531414) (lf 1958111) (lf 1958111)) (lf 864791193073483830))) (node (node (node (lf 22541666230281) (lf 119856096297046) (lf 22541666230281) (lf 22541666230281)) (node (lf 3288719403) (lf 1008918478260535340) (lf 3288719403) (lf 3288719403)) (node (lf 15101321423) (lf 1080989262411497558) (lf 15101321423) (lf 15101321423)) (node (lf 3522881) (lf 130854232637520) (lf 3522881) (lf 3522881))) (node (node (lf 14161191059) (lf 94563771711512) (lf 14161191059) (lf 14161191059)) (node (lf 1396180759362289686) (lf 8265096208204882935862) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 61030076604459) (lf 792714901499052040) (lf 61030076604459) (lf 61030076604459)) (lf 3309935)) (node (node (lf 6375596055) (lf 1053965465221333016) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 8265123232001670463546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974899) (lf 6493929535256949604372) (lf 974899) (lf 974899)) (lf 94567060045864)) (node (node (lf 56628003282983) (lf 1008922871206674472) (lf 56628003282983) (lf 56628003282983)) (node (lf 1744981) (lf 1026937276964044884) (lf 1744981) (lf 1744981)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217)) (lf 1035927978913873974))) (node (node (node (lf 3020005381) (lf 1026943869403299936) (lf 3020005381) (lf 3020005381)) (node (lf 62125695688745) (lf 8265123224305089069100) (lf 62125695688745) (lf 62125695688745)) (node (lf 7181475939) (lf 9150612001129799385178) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 47830433718291) (lf 1053942375476805656) (lf 47830433718291) (lf 47830433718291)) (node (lf 11585104750433446215706) (lf 8855419040162426601526) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 7584194661) (lf 792721498568917000) (lf 7584194661) (lf 7584194661)) (lf 3449251)) (node (node (lf 2214797329) (lf 112161729118248) (lf 2214797329) (lf 2214797329)) (node (lf 129207314768067) (lf 9150620990736868098106) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023543) (lf 6494001592850987663380) (lf 2023543) (lf 2023543)) (lf 125353654517800)) (node (node (lf 26940786647049) (lf 1026943867054456872) (lf 26940786647049) (lf 26940786647049)) (node (lf 65427317907479) (lf 1035951073288568928) (lf 65427317907479) (lf 65427317907479)) (node (lf 3326231) (lf 8191147090228696973344) (lf 3326231) (lf 3326231)) (lf 1035930175722176523))))) (node (node (node (node (node (lf 286725) (lf 1080966174479351866) (lf 286725) (lf 286725)) (node (lf 58827831894059) (lf 1035953265466703912) (lf 58827831894059) (lf 58827831894059)) (node (lf 16711950549) (lf 1053967670821339236) (lf 16711950549) (lf 16711950549)) (node (lf 3522841) (lf 101165807829024) (lf 3522841) (lf 3522841))) (node (node (lf 918813498284261508) (lf 1053965467436007520) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 62126769446953) (lf 8486511174787770613804) (lf 62126769446953) (lf 62126769446953)) (node (lf 15504023779) (lf 9150666044325327929434) (lf 15504023779) (lf 15504023779)) (lf 3342675)) (node (node (lf 47832447049751) (lf 954865381221548056) (lf 47832447049751) (lf 47832447049751)) (node (lf 102816351084699) (lf 8855446061760190873654) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906726093) (lf 101166075904008) (lf 15906726093) (lf 15906726093)) (lf 3219847)) (node (node (lf 53328528744465) (lf 1116987273641295912) (lf 53328528744465) (lf 53328528744465)) (node (lf 121509793849485) (lf 112163071639616) (lf 121509793849485) (lf 121509793849485)) (node (lf 7986798647) (lf 5903651740395191353366) (lf 7986798647) (lf 7986798647)) (lf 128652189450280))) (node (node (node (lf 1597575) (lf 1053947875249963072) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 8264961094718503436332) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410684874907) (lf 8412697198885266473044) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 1695879) (lf 1117019160485757030) (lf 1695879) (lf 1695879)) (node (lf 1080969475564880016) (lf 8043618185729653817398) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15369789605) (lf 9150639029324633423974) (lf 15369789605) (lf 15369789605)) (lf 3244383)) (node (node (lf 85232590957989897410068490) (lf 1080969471201902616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499295) (lf 8412580091001303466042) (lf 1499295) (lf 1499295)) (node (lf 13503516619794991923246) (lf 6124985642184786214924) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 9060024344)) (node (node (lf 6644129827) (lf 102260353220648) (lf 6644129827) (lf 6644129827)) (node (lf 6375989319) (lf 981890277923536960) (lf 6375989319) (lf 6375989319)) (node (lf 1007725) (lf 747680006884605974) (lf 1007725) (lf 1007725)) (lf 1035922481355735084))) (node (node (node (lf 10000375941) (lf 116557292945492) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 7822284272944942678060) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101305045) (lf 9150666041026793046100) (lf 15101305045) (lf 15101305045)) (node (lf 3391803) (lf 909828291610361904) (lf 3391803) (lf 3391803))) (node (node (lf 11879456909) (lf 123151745089560) (lf 11879456909) (lf 11879456909)) (node (lf 12416491669) (lf 9150449851752004452406) (lf 12416491669) (lf 12416491669)) (node (lf 16712081639) (lf 12349038662) (lf 16712081639) (lf 16712081639)) (lf 3408231)) (node (node (lf 4093911053) (lf 128649974693912) (lf 4093911053) (lf 4093911053)) (node (lf 6644342851) (lf 8412670162993851039802) (lf 6644342851) (lf 6644342851)) (node (lf 1657386792661942320) (lf 6493974566855176880140) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 123154362794008)) (node (node (lf 11611185315) (lf 116561923440680) (lf 11611185315) (lf 11611185315)) (node (lf 6107619411) (lf 8634103152771341254720) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 6051252716781923729434) (lf 3318163) (lf 3318163)) (lf 954863185889493046))) (node (node (node (lf 1138699) (lf 128652189450326) (lf 1138699) (lf 1138699)) (node (lf 11879702699) (lf 1117004869317623852) (lf 11879702699) (lf 11879702699)) (node (lf 53332689952801) (lf 1080992560946430038) (lf 53332689952801) (lf 53332689952801)) (lf 3293509)) (node (node (lf 14161240211) (lf 1080958476085461016) (lf 14161240211) (lf 14161240211)) (node (lf 12416639127) (lf 9150539923744552026166) (lf 12416639127) (lf 12416639127)) (node (lf 131407411962027) (lf 792716001010696200) (lf 131407411962027) (lf 131407411962027)) (lf 3482023)) (node (node (lf 10671579287) (lf 1080989262411497496) (lf 10671579287) (lf 10671579287)) (node (lf 58829979607107) (lf 9150566947541339553850) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 6125012668180596998164) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 13691314216)) (node (node (lf 88859811084653856798556166) (lf 1117009263874179112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726246480931749908) (lf 119860458373206) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3326221) (lf 6125057710773940551712) (lf 3326221) (lf 3326221)) (lf 1080963975456096310)))) (node (node (node (node (lf 548875) (lf 954868683179196480) (lf 548875) (lf 548875)) (node (lf 90068884532267569981440010) (lf 1053968763756265512) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1794139) (lf 1080990368097239142) (lf 1794139) (lf 1794139)) (node (lf 3440925) (lf 6494001601647080685604) (lf 3440925) (lf 3440925))) (node (node (lf 385055) (lf 1035953267681312868) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 8855464070661142249516) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15772475619) (lf 9150612004428334268512) (lf 15772475619) (lf 15772475619)) (lf 3473749)) (node (node (lf 86871553228934) (lf 1026922976333217816) (lf 86871553228934) (lf 86871553228934)) (node (lf 499771) (lf 9150611981338590085174) (lf 499771) (lf 499771)) (node (lf 16175177901) (lf 792726996127137800) (lf 16175177901) (lf 16175177901)) (lf 3441021)) (node (node (lf 123708011454623) (lf 954863182198259752) (lf 123708011454623) (lf 123708011454623)) (node (lf 129756131049612) (lf 1035940077366984768) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023655) (lf 6493947550754970746902) (lf 2023655) (lf 2023655)) (lf 136348770959400))) (node (node (node (lf 1335443) (lf 116561923858516) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 7084387488397454164012) (lf 24741897609229) (lf 24741897609229)) (node (lf 990912328639266970) (lf 8412724220483030745172) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3391789) (lf 8781442903887011250214) (lf 3391789) (lf 3391789))) (node (node (lf 7600842271574581133446) (lf 1117021359509012586) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3691405347) (lf 8633913996089433210934) (lf 3691405347) (lf 3691405347)) (node (lf 61029808136231) (lf 101165137043478) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 981886983952621706) (lf 125358016593944) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 175926223011872) (lf 954875283671515194) (lf 175926223011872) (lf 175926223011872)) (node (lf 16175194343) (lf 6051207673089068548108) (lf 16175194343) (lf 16175194343)) (lf 100064886702104)) (node (node (lf 15235063971) (lf 1053944574500093992) (lf 15235063971) (lf 15235063971)) (node (lf 16040845519) (lf 1080969471202082880) (lf 16040845519) (lf 16040845519)) (node (lf 892989) (lf 828759098526138390) (lf 892989) (lf 892989)) (lf 1080958477629521964))) (node (node (node (lf 73735) (lf 1035944471588290644) (lf 73735) (lf 73735)) (node (lf 130303739076749) (lf 8486367059599694495788) (lf 130303739076749) (lf 130303739076749)) (node (lf 1826911) (lf 1080983764853276758) (lf 1826911) (lf 1826911)) (node (lf 3522875) (lf 96762392526896) (lf 3522875) (lf 3522875))) (node (node (lf 1543675923) (lf 131948911853592) (lf 1543675923) (lf 1543675923)) (node (lf 11946721428) (lf 1026932877441138742) (lf 11946721428) (lf 11946721428)) (node (lf 1974501) (lf 738667307118723080) (lf 1974501) (lf 1974501)) (lf 3359083)) (node (node (lf 10478164998019837231116) (lf 1026940568519524376) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 124258908455107) (lf 9150539925943575281722) (lf 124258908455107) (lf 124258908455107)) (node (lf 16175177905) (lf 6272640659568023879692) (lf 16175177905) (lf 16175177905)) (lf 126450682494987)) (node (node (lf 15369347237) (lf 125358016593960) (lf 15369347237) (lf 15369347237)) (node (lf 102157552558725185994768402) (lf 8855473088855513284672) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567)) (lf 981884783385329718))) (node (node (node (lf 614411) (lf 1008926172627337306) (lf 614411) (lf 614411)) (node (lf 1433771) (lf 8412670155297269645356) (lf 1433771) (lf 1433771)) (node (lf 1585320401323032608) (lf 8486511200076538052698) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3260743)) (node (node (lf 5704425491) (lf 112162400288792) (lf 5704425491) (lf 5704425491)) (node (lf 12953526455) (lf 1035927976699150390) (lf 12953526455) (lf 12953526455)) (node (lf 1071986469458493610) (lf 720660604922314760) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3473779)) (node (node (lf 14966579351) (lf 1117019159478976536) (lf 14966579351) (lf 14966579351)) (node (lf 120410416455883) (lf 8855446063959214129210) (lf 120410416455883) (lf 120410416455883)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795)) (lf 9060401192)) (node (node (lf 819750800901554310) (lf 126450683002920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510330785941) (lf 136353133035606) (lf 121510330785941) (lf 121510330785941)) (node (lf 3260687) (lf 6494001599448057430048) (lf 3260687) (lf 3260687)) (lf 954865384912748602)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026926274868150279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129204361715875) (lf 1117021358502264872) (lf 129204361715875) (lf 129204361715875)) (node (lf 104576584825608357357961290) (lf 1117024662674407536) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195173) (lf 828759099465662500) (lf 3195173) (lf 3195173))) (node (node (lf 1302673) (lf 1080989263955099748) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 9150620983040286703660) (lf 106114751766673) (lf 106114751766673)) (node (lf 15772442787) (lf 8855491120846208843872) (lf 15772442787) (lf 15772442787)) (lf 3408215)) (node (node (lf 18143619768341) (lf 1116994970222805016) (lf 18143619768341) (lf 18143619768341)) (node (lf 1581243) (lf 8855491097756464660534) (lf 1581243) (lf 1581243)) (node (lf 8855504637150434525356) (lf 12348588040) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3383707)) (node (node (lf 123158188531870) (lf 1026920777309929512) (lf 123158188531870) (lf 123158188531870)) (node (lf 1695823) (lf 954868679890862144) (lf 1695823) (lf 1695823)) (node (lf 206716307161204) (lf 828750302432985110) (lf 206716307161204) (lf 206716307161204)) (lf 864785695515344940))) (node (node (node (lf 872488965) (lf 123158993657952) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 8043618180232095678508) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241869909) (lf 9150593983432754987092) (lf 6241869909) (lf 6241869909)) (node (lf 3211569) (lf 101166210482214) (lf 3211569) (lf 3211569))) (node (node (lf 5435957261) (lf 94560953106456) (lf 5435957261) (lf 5435957261)) (node (lf 1499315) (lf 7822284278442500816950) (lf 1499315) (lf 1499315)) (node (lf 16040911075) (lf 999883787524096026) (lf 16040911075) (lf 16040911075)) (lf 3539297)) (node (node (lf 2214813709) (lf 136353133035544) (lf 2214813709) (lf 2214813709)) (node (lf 12953526449) (lf 1026932877709574202) (lf 12953526449) (lf 12953526449)) (node (lf 16040943791) (lf 6051225687487578062860) (lf 16040943791) (lf 16040943791)) (lf 102263909990424)) (node (node (lf 12013887651) (lf 954868679756480552) (lf 12013887651) (lf 12013887651)) (node (lf 1513271052884099088) (lf 8855419045659984740416) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1933532) (lf 8781442895090918227990) (lf 1933532) (lf 1933532)) (lf 1116987274916986924))) (node (node (node (lf 1237127) (lf 1117009264881107028) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 954875282731991084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 105784551419033653416149022) (lf 1117015860944044118) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 12348686404) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 864785690750451736) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 1117004869988712502) (lf 65424633159703) (lf 65424633159703)) (node (lf 1925227) (lf 720657306387382280) (lf 1925227) (lf 1925227)) (lf 3539307)) (node (node (lf 6375612447) (lf 1117012562409111576) (lf 6375612447) (lf 6375612447)) (node (lf 1459221259480481796) (lf 1053944574500323386) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1007735) (lf 5682272796012252938260) (lf 1007735) (lf 1007735)) (lf 131950455947288)) (node (node (lf 30239321546787) (lf 136353133035560) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569923) (lf 9150666030031676768320) (lf 14698569923) (lf 14698569923)) (node (lf 3227913) (lf 6272640667264605274138) (lf 3227913) (lf 3227913)) (lf 1026920779659116598))) (node (node (node (lf 1663115) (lf 1053962168901124186) (lf 1663115) (lf 1663115)) (node (lf 1958063) (lf 981879282807259180) (lf 1958063) (lf 1958063)) (node (lf 123709958095008) (lf 8486529214475047567450) (lf 123709958095008) (lf 123709958095008)) (lf 3195211)) (node (node (lf 14295408773) (lf 1008906378532012056) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 8265123229802647207990) (lf 32439015923739) (lf 32439015923739)) (node (lf 7584194667) (lf 738678302235164680) (lf 7584194667) (lf 7584194667)) (lf 3375481)) (node (node (lf 6509830175) (lf 819749693805658152) (lf 6509830175) (lf 6509830175)) (node (lf 129207314784459) (lf 8855464078357723643962) (lf 129207314784459) (lf 129207314784459)) (node (lf 991349) (lf 8191075026037589147668) (lf 991349) (lf 991349)) (lf 123154362794024)) (node (node (lf 26940786663461) (lf 1008926169741606952) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232641470487) (lf 1080983771027472474) (lf 52232641470487) (lf 52232641470487)) (node (lf 3227927) (lf 828759099197227040) (lf 3227927) (lf 3227927)) (lf 1008908580172857402)))) (node (node (node (node (lf 1335429) (lf 1035933474257109003) (lf 1335429) (lf 1335429)) (node (lf 8633913991695816810634) (lf 918834391084875820) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 122610379350171) (lf 1053958868151484500) (lf 122610379350171) (lf 122610379350171)) (node (lf 3309863) (lf 909828290805055524) (lf 3309863) (lf 3309863))) (node (node (lf 1433739) (lf 1053968763756265483) (lf 1433739) (lf 1433739)) (node (lf 864788446912544912) (lf 7084387493895012302902) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 13134604257418382426180) (lf 8855491123045232099428) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440987)) (node (node (lf 1261025489527685140) (lf 1008911876090232856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1532087) (lf 7822284280641524072506) (lf 1532087) (lf 1532087)) (node (lf 62129856897103) (lf 122058139484168) (lf 62129856897103) (lf 62129856897103)) (lf 100064618266635)) (node (node (lf 2617548835) (lf 1116992771199516712) (lf 2617548835) (lf 2617548835)) (node (lf 7449747535) (lf 8486457142587358347328) (lf 7449747535) (lf 7449747535)) (node (lf 2039993) (lf 6493992586751244533782) (lf 2039993) (lf 2039993)) (lf 954857688331354156))) (node (node (node (lf 2483134469) (lf 131955086680176) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238059478307602444) (lf 8633913990591875072044) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 761941) (lf 8634112170965712289876) (lf 761941) (lf 761941)) (node (lf 3408183) (lf 8781442906086034505770) (lf 3408183) (lf 3408183))) (node (node (lf 3288604689) (lf 13690535960) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8412580088802280210486) (lf 12550824099) (lf 12550824099)) (node (lf 1108016365720846502) (lf 101166210834470) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457381)) (node (node (lf 4093861909) (lf 1053958868151468056) (lf 4093861909) (lf 4093861909)) (node (lf 106115221553312) (lf 1117004870257147962) (lf 106115221553312) (lf 106115221553312)) (node (lf 62129856716849) (lf 828747003226963980) (lf 62129856716849) (lf 62129856716849)) (lf 116557292929048)) (node (node (lf 55528088969251) (lf 1026926274868150312) (lf 55528088969251) (lf 55528088969251)) (node (lf 5839167571) (lf 8634085138372831739968) (lf 5839167571) (lf 5839167571)) (node (lf 16510730462) (lf 101165136740374) (lf 16510730462) (lf 16510730462)) (lf 864791193341919286))) (node (node (node (lf 79790579942186610048679940) (lf 123154362794070) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288719399) (lf 1026932876770050092) (lf 3288719399) (lf 3288719399)) (node (lf 15101321375) (lf 1117018059967332438) (lf 15101321375) (lf 15101321375)) (lf 3547567)) (node (node (lf 10403111059) (lf 1008900880973791256) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 8412670160794827784246) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 109412288176133265261609034) (lf 101165002031112) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3342703)) (node (node (lf 10805829787) (lf 1080987063388209176) (lf 10805829787) (lf 10805829787)) (node (lf 12027736550504854511622) (lf 8412697184591615311930) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1007715) (lf 828744804740546580) (lf 1007715) (lf 1007715)) (lf 100064618266664)) (node (node (lf 56628540153895) (lf 1026937269984591912) (lf 56628540153895) (lf 56628540153895)) (node (lf 51132995625029) (lf 1035944476218802260) (lf 51132995625029) (lf 51132995625029)) (node (lf 3178765) (lf 828759098794573850) (lf 3178765) (lf 3178765)) (lf 1035927979182309430))) (node (node (node (lf 9887652990688889487364) (lf 1026943869671735392) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 62126769446959) (lf 8634058105779951190060) (lf 62126769446959) (lf 62126769446959)) (node (lf 6778806339) (lf 8634112174264247173210) (lf 6778806339) (lf 6778806339)) (lf 3211601)) (node (node (lf 30238650343447) (lf 1080963973643681816) (lf 30238650343447) (lf 30238650343447)) (node (lf 94905178115550791936065562) (lf 9150566945342316298294) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7584194605) (lf 101165807435784) (lf 7584194605) (lf 7584194605)) (lf 3473785)) (node (node (lf 4362346521) (lf 954857684640038952) (lf 4362346521) (lf 4362346521)) (node (lf 8043708269824413548682) (lf 8855491099955487916090) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 828753600833699860) (lf 8121147495) (lf 8121147495)) (lf 126452897726504)) (node (node (lf 1333091880732508196) (lf 1035951066443415592) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 65426780905495) (lf 1053965471798083680) (lf 65426780905495) (lf 65426780905495)) (node (lf 3375385) (lf 8781442900588476366880) (lf 3375385) (lf 3375385)) (lf 1035930178205564986))))) (node (node (node (node (node (lf 548869) (lf 1116994971229945914) (lf 548869) (lf 548869)) (node (lf 58827831861283) (lf 1053967664244621352) (lf 58827831861283) (lf 58827831861283)) (node (lf 2040021) (lf 1080989268585611364) (lf 2040021) (lf 2040021)) (node (lf 3277083) (lf 999900283084193824) (lf 3277083) (lf 3277083))) (node (node (lf 7527046280383705464964) (lf 1080987064931844192) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62125695639569) (lf 8855446056262632734764) (lf 62125695639569) (lf 62125695639569)) (node (lf 15772459235) (lf 8486529217773582450784) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 84022336846697872777953286) (lf 102260353220632) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 102816283967642) (lf 9150593966940080570422) (lf 102816283967642) (lf 102816283967642)) (node (lf 15906726061) (lf 765703198936973320) (lf 15906726061) (lf 15906726061)) (lf 3375485)) (node (node (lf 53330676293657) (lf 837769590141796392) (lf 53330676293657) (lf 53330676293657)) (node (lf 130305886871693) (lf 981896881838440512) (lf 130305886871693) (lf 130305886871693)) (node (lf 7986667575) (lf 6051225692985136201750) (lf 7986667575) (lf 7986667575)) (lf 131950455947304))) (node (node (node (lf 1204363) (lf 1080969472745799744) (lf 1204363) (lf 1204363)) (node (lf 33538393350187) (lf 8412535047308448284716) (lf 33538393350187) (lf 33538393350187)) (node (lf 999920078253867210) (lf 8634058127770183745620) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715))) (node (node (lf 1433759) (lf 1117019160754192486) (lf 1433759) (lf 1433759)) (node (lf 1080969475564863632) (lf 8264979114614571089974) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15906676901) (lf 9150666050922397696102) (lf 15906676901) (lf 15906676901)) (lf 3318163)) (node (node (lf 120409073868947) (lf 1116998268757737496) (lf 120409073868947) (lf 120409073868947)) (node (lf 864793395251757214) (lf 8633941019886220738618) (lf 864793395251757214) (lf 864793395251757214)) (node (lf 132507192090855) (lf 6272559594774731063308) (lf 132507192090855) (lf 132507192090855)) (lf 94567060045848)) (node (node (lf 11208532131) (lf 981886979388424232) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 1008911876090413120) (lf 7449731143) (lf 7449731143)) (node (lf 1007677) (lf 8191102048734865047574) (lf 1007677) (lf 1007677)) (lf 1035922479140667403))) (node (node (node (lf 11074117765) (lf 981901276059746388) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 8043645201829859950636) (lf 97318390243469) (lf 97318390243469)) (node (lf 15101305037) (lf 1026940568519524438) (lf 15101305037) (lf 15101305037)) (node (lf 3440955) (lf 101166881570864) (lf 3440955) (lf 3440955))) (node (node (lf 11879587985) (lf 125351036780568) (lf 11879587985) (lf 11879587985)) (node (lf 12349489316) (lf 954875283403079734) (lf 12349489316) (lf 12349489316)) (node (lf 1974503) (lf 130854232744046) (lf 1974503) (lf 1974503)) (lf 3424615)) (node (node (lf 6241394701) (lf 131948912230424) (lf 6241394701) (lf 6241394701)) (node (lf 5033746499) (lf 8486457139288823463994) (lf 5033746499) (lf 5033746499)) (node (lf 1657386792527724592) (lf 828750301761896460) (lf 1657386792527724592) (lf 1657386792527724592)) (lf 123154631229464)) (node (node (lf 125905692565667) (lf 13690912808) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839151123) (lf 8855464081656258527296) (lf 5839151123) (lf 5839151123)) (node (lf 3326211) (lf 6125039693076896153626) (lf 3326211) (lf 3326211)) (lf 100064618528822))) (node (node (node (lf 106507) (lf 131950724382806) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 954857684774584364) (lf 1450159) (lf 1450159)) (node (lf 53332555735073) (lf 1117021358502264918) (lf 53332555735073) (lf 53332555735073)) (lf 3162439)) (node (node (lf 7748434236364146507923) (lf 1116987273641295896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388647) (lf 981884780365398070) (lf 12282388647) (lf 12282388647)) (node (lf 131407411765419) (lf 101165136265224) (lf 131407411765419) (lf 131407411765419)) (lf 3359091)) (node (node (lf 1302683) (lf 1117018059967332376) (lf 1302683) (lf 1302683)) (node (lf 12175256455500754599946) (lf 8412724206189379584058) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2023651) (lf 6272586620770541846548) (lf 2023651) (lf 2023651)) (lf 13691346984)) (node (node (lf 88859811120685952352403462) (lf 119852807929896) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262509764628) (lf 125358016594006) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3162383) (lf 6272631663363885400096) (lf 3162383) (lf 3162383)) (lf 1116992772206690358)))) (node (node (node (node (lf 286739) (lf 105562176667712) (lf 286739) (lf 286739)) (node (lf 129204361732267) (lf 1080990361923141672) (lf 129204361732267) (lf 129204361732267)) (node (lf 51133398278219) (lf 1117019165116268646) (lf 51133398278219) (lf 51133398278219)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 81605370723245044590002182) (lf 1035953265466703883) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 15504007363) (lf 8634112177562782056544) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 100065692762246) (lf 1035930175722176536) (lf 100065692762246) (lf 100065692762246)) (node (lf 4362575917) (lf 8634112154473037873206) (lf 4362575917) (lf 4362575917)) (node (lf 15906676941) (lf 101166881308680) (lf 15906676941) (lf 15906676941)) (lf 3473789)) (node (node (lf 123708011454609) (lf 100061329932328) (lf 123708011454609) (lf 123708011454609)) (node (lf 1062970472097464460) (lf 1053954475876499520) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023607) (lf 828747003898052630) (lf 2023607) (lf 2023607)) (lf 819749699241558060))) (node (node (node (lf 1597587) (lf 116561923891284) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 918836590108164140) (lf 33538124898317) (lf 33538124898317)) (node (lf 999919527894007962) (lf 8486511196778003169364) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457325) (lf 101166210383910) (lf 3457325) (lf 3457325))) (node (node (lf 1187857) (lf 1117021359777448042) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 8855274924974350483510) (lf 3691405331) (lf 3691405331)) (node (lf 13208400242012121219142) (lf 101165137092630) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473761)) (node (node (lf 981886983751221386) (lf 126457528238104) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1441187618913386528) (lf 112162668986426) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 16175194319) (lf 6272568601973985820684) (lf 16175194319) (lf 16175194319)) (lf 102258473893895)) (node (node (lf 11476983971) (lf 1080966172666970152) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192783) (lf 1116998268757917760) (lf 62128917192783) (lf 62128917192783)) (node (lf 761917) (lf 792716002487304214) (lf 761917) (lf 761917)) (lf 1080958477897957420))) (node (node (node (lf 188423) (lf 1035944469373550603) (lf 188423) (lf 188423)) (node (lf 792728653582860428) (lf 8633941012189639344172) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332690034775) (lf 1117012562409111638) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 1071953475719970864) (lf 3350935) (lf 3350935))) (node (node (lf 1812127763) (lf 136347495235608) (lf 1812127763) (lf 1812127763)) (node (lf 12349374612) (lf 1035940076695896118) (lf 12349374612) (lf 12349374612)) (node (lf 2040037) (lf 765688905285599240) (lf 2040037) (lf 2040037)) (lf 3391851)) (node (node (lf 1302559) (lf 1035947767908483096) (lf 1302559) (lf 1302559)) (node (lf 55531042021443) (lf 981886979388653626) (lf 55531042021443) (lf 55531042021443)) (node (lf 132507124990128) (lf 828753600296828940) (lf 132507124990128) (lf 132507124990128)) (lf 126453166161944)) (node (node (lf 15369281669) (lf 126457528238120) (lf 15369281669) (lf 15369281669)) (node (lf 14698586323) (lf 9150620994035402981440) (lf 14698586323) (lf 14698586323)) (node (lf 3383707) (lf 6272631660065350516762) (lf 3383707) (lf 3383707)) (lf 981884783653765174))) (node (node (node (lf 1155211) (lf 1026940568519524363) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 8634031084182186917932) (lf 16040452267) (lf 16040452267)) (node (lf 15101321437) (lf 8634085152666482901082) (lf 15101321437) (lf 15101321437)) (lf 3293511)) (node (node (lf 5704458261) (lf 954863182198259736) (lf 5704458261) (lf 5704458261)) (node (lf 16711622839) (lf 1053942375477067830) (lf 16711622839) (lf 16711622839)) (node (lf 1062978719843958954) (lf 738675003700232200) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3506547)) (node (node (lf 1826975) (lf 1080992560946429976) (lf 1826975) (lf 1826975)) (node (lf 129206509478091) (lf 9150593969139103825978) (lf 129206509478091) (lf 129206509478091)) (node (lf 1859763) (lf 6272613642368306118676) (lf 1859763) (lf 1859763)) (lf 5771689995)) (node (node (lf 1035923583015338118) (lf 128649974693928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832803989) (lf 1026940575498928218) (lf 14832803989) (lf 14832803989)) (node (lf 3293455) (lf 828753601639006240) (lf 3293455) (lf 3293455)) (lf 102263641784378)))) (node (node (node (node (lf 1106053) (lf 1026926277217255488) (lf 1106053) (lf 1106053)) (node (lf 129205167022243) (lf 1117024657037197352) (lf 129205167022243) (lf 129205167022243)) (node (lf 104576584825608357357961242) (lf 1008922871206690900) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162407) (lf 792723698934480932) (lf 3162407) (lf 3162407))) (node (node (lf 1433745) (lf 1080989264223535204) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 8855491092258906521644) (lf 132504104607917) (lf 132504104607917)) (node (lf 8634112179769926238370) (lf 9150639026026098540640) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424599)) (node (node (lf 13745439023113) (lf 112163071459352) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581239) (lf 9150639002936354357302) (lf 1581239) (lf 1581239)) (node (lf 1957999) (lf 12348604424) (lf 1957999) (lf 1957999)) (lf 9059893259)) (node (node (lf 1008911880453079184) (lf 1035927976698888232) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436465227) (lf 8043735284817523802176) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161204) (lf 720658408315027478) (lf 206716307161204) (lf 206716307161204)) (lf 112161729863724))) (node (node (node (lf 1409359877) (lf 125358016913508) (lf 1409359877) (lf 1409359877)) (node (lf 90673421238059478307651620) (lf 8264979109117012951084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 761947) (lf 8486529211176512684116) (lf 761947) (lf 761947)) (node (lf 3244337) (lf 999900283486847014) (lf 3244337) (lf 3244337))) (node (node (lf 2214731785) (lf 100059182333976) (lf 2214731785) (lf 2214731785)) (node (lf 1532083) (lf 864791189785149494) (lf 1532083) (lf 1532083)) (node (lf 15504007335) (lf 792721503199559712) (lf 15504007335) (lf 15504007335)) (lf 3375461)) (node (node (lf 4093911067) (lf 1008922871206674456) (lf 4093911067) (lf 4093911067)) (node (lf 12953526433) (lf 1035940076964331578) (lf 12953526433) (lf 12953526433)) (node (lf 16040911055) (lf 6125012663782550487052) (lf 16040911055) (lf 16040911055)) (lf 105562176487448)) (node (node (lf 15235113123) (lf 105558888153128) (lf 15235113123) (lf 15235113123)) (node (lf 12396716473473078771728) (lf 9150566950839874437184) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023663) (lf 101165136642070) (lf 2023663) (lf 2023663)) (lf 837769595309211702))) (node (node (node (lf 1368199) (lf 1117009265149542484) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 112161729462316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12913153249393756454942) (lf 1035953265466703958) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3473729) (lf 12348686406) (lf 3473729) (lf 3473729))) (node (node (lf 10403094675) (lf 112161729118232) (lf 10403094675) (lf 10403094675)) (node (lf 1396146124410372118) (lf 954863182332723254) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 59930565173323) (lf 738671705165299720) (lf 59930565173323) (lf 59930565173323)) (lf 3162479)) (node (node (lf 2080595991) (lf 1026943867054456856) (lf 2080595991) (lf 2080595991)) (node (lf 56630687883331) (lf 1080966172667199546) (lf 56630687883331) (lf 56630687883331)) (node (lf 974947) (lf 5903633724897170210836) (lf 974947) (lf 974947)) (lf 136348502523928)) (node (node (lf 56627600613411) (lf 116554004594728) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698569875) (lf 981901280690258004) (lf 14698569875) (lf 14698569875)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681)) (lf 1026920777309929483))) (node (node (node (lf 1155085) (lf 1117012563415990362) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 1008900880974135340) (lf 1450033) (lf 1450033)) (node (lf 1859683) (lf 8634103167064992415834) (lf 1859683) (lf 1859683)) (lf 3244363)) (node (node (lf 116558232961156) (lf 1026920777309929496) (lf 116558232961156) (lf 116558232961156)) (node (lf 11585104750433446281258) (lf 8412697182392592056374) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 7315742821) (lf 747685501624123400) (lf 7315742821) (lf 7315742821)) (lf 3408249)) (node (node (lf 35736342749209) (lf 837764092583575592) (lf 35736342749209) (lf 35736342749209)) (node (lf 120410416439491) (lf 9150611983537613340730) (lf 120410416439491) (lf 120410416439491)) (node (lf 958565) (lf 6125057704176870785044) (lf 958565) (lf 958565)) (lf 123154631229480)) (node (node (lf 22542605918217) (lf 1026940568519524392) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834326425623) (lf 1117012568046501978) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277079) (lf 792721500045443104) (lf 3277079) (lf 3277079)) (lf 1008908580441292858)))) (node (node (node (node (lf 1597573) (lf 1053947873035026439) (lf 1597573) (lf 1597573)) (node (lf 8633913990596238000266) (lf 7822239236948668891180) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121510733373595) (lf 1080980466318360660) (lf 121510733373595) (lf 121510733373595)) (node (lf 3424553) (lf 101166076264484) (lf 3424553) (lf 3424553))) (node (node (lf 1695883) (lf 1053968765970890854) (lf 1695883) (lf 1695883)) (node (lf 1080969475564880044) (lf 918836590779252790) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 13134604257418382426148) (lf 9150639028225121796196) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3473755)) (node (node (lf 1261025489527668744) (lf 1026926274868150296) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1532079) (lf 864793388808405050) (lf 1532079) (lf 1532079)) (node (lf 62129856897071) (lf 130854232637448) (lf 62129856897071) (lf 62129856897071)) (lf 102263909990407)) (node (node (lf 2886000675) (lf 864793387331960872) (lf 2886000675) (lf 2886000675)) (node (lf 5302214727) (lf 8634031095177303195712) (lf 5302214727) (lf 5302214727)) (node (lf 1007723) (lf 828752501456273430) (lf 1007723) (lf 1007723)) (lf 94567328825388))) (node (node (node (lf 4630618117) (lf 136353133035527) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292645) (lf 8855274919476792344620) (lf 97318390292645) (lf 97318390292645)) (node (lf 15101305051) (lf 9150621005030519259220) (lf 15101305051) (lf 15101305051)) (node (lf 3424567) (lf 909828291207708714) (lf 3424567) (lf 3424567))) (node (node (lf 5436088337) (lf 116553870016536) (lf 5436088337) (lf 5436088337)) (node (lf 12416606373) (lf 8486367065097252634678) (lf 12416606373) (lf 12416606373)) (node (lf 16175128805) (lf 101166479269930) (lf 16175128805) (lf 16175128805)) (lf 3506533)) (node (node (lf 2214764557) (lf 1080980466318344216) (lf 2214764557) (lf 2214764557)) (node (lf 4765294659) (lf 954865381355978810) (lf 4765294659) (lf 4765294659)) (node (lf 62129722499121) (lf 6051252709085342334988) (lf 62129722499121) (lf 62129722499121)) (lf 9060401176)) (node (node (lf 55528357437477) (lf 1053947873035026472) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107603027) (lf 8855446067257749012544) (lf 6107603027) (lf 6107603027)) (node (lf 3162371) (lf 999900282413105174) (lf 3162371) (lf 3162371)) (lf 112162400952374))) (node (node (node (lf 9739988966106397196292) (lf 125353386082390) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7449485359) (lf 1035940076024807468) (lf 7449485359) (lf 7449485359)) (node (lf 14967070927) (lf 1053968763756265558) (lf 14967070927) (lf 14967070927)) (lf 3178821)) (node (node (lf 12013723795) (lf 1026915279751708696) (lf 12013723795) (lf 12013723795)) (node (lf 1396180759362191382) (lf 8486457137089800208438) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 109412288176133265261609002) (lf 999880487445102600) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408241)) (node (node (lf 10805829783) (lf 1117015860944044056) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 8486484160886587736122) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1007699) (lf 8191029990041315360788) (lf 1007699) (lf 1007699)) (lf 100064886702120)) (node (node (lf 56628540137507) (lf 1035944469373550632) (lf 56628540137507) (lf 56628540137507)) (node (lf 12544308438262509879364) (lf 1053958874728317012) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3195149) (lf 792718201510559770) (lf 3195149) (lf 3195149)) (lf 1053942377423388726))) (node (node (node (lf 112711552868493) (lf 1035951068658057312) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 8855419034664868462636) (lf 35737416605737) (lf 35737416605737)) (node (lf 7181492323) (lf 9150621008329054142554) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 47830836387863) (lf 1116992771199516696) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824107) (lf 8412724203990356328502) (lf 12550824107) (lf 12550824107)) (node (lf 7315693613) (lf 999887084514967560) (lf 7315693613) (lf 7315693613)) (lf 3506553)) (node (node (lf 6509830169) (lf 981879282806915112) (lf 6509830169) (lf 6509830169)) (node (lf 8634004080183119200394) (lf 9150639005135377612858) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 828759098391920660) (lf 8121147479) (lf 8121147479)) (lf 126450682626059)) (node (node (lf 1333091880732491784) (lf 1053965465221333032) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12618104422856248672326) (lf 1080987069562355808) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3408153) (lf 101165807730720) (lf 3408153) (lf 3408153)) (lf 1053944576446644282))))))
set_option maxRecDepth 524288 in
private def p26413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14c1ae41e780a2079a0f2c05103c90426027810886cf01b41b343e38af20f8a1f3c57907cd0f962bc83e487c315e41f042f78b460bda20cc5a10831105e2d084168db7168473842fd8b460bf217dc5a305f50be62d182f887bf15e41ef46d7861e397a250c577094112762bb849c893f15dc24f46d38df61baa363c6fb0d8d1a5e37d86968c7f1bec31f461f8df6187a300c6fb0c011aee37d86ba8d671c2c383462d8e1618b2305c70b0c15179e38185e68b7f1c0c2df46738e061b5a32ec7030ce5196e32e865a8c9b197432646318cba18c2311c65d0c45184632e86108c0b197430246b18d661ac2350c6b30d411a3e359868e8c1f1acc30746cd8dca1b4a364c6e50d911af637286bc8b8f1c542e346c38e2a1b32327c7150d850f3632783cc8db3193c36e46838c9e1a0a353c6a70db5184e36c86128b871c142e146618e0a198230ac7050c2916c638985b08e131c442d847078e1216c2378c7070b611bbe38785b08ddb1c342d845658de21592373c6ef0ac91a1637685648b8f1b9c2b243cd8d0a0f3200ac5c70029170e2e180148b7f16fc00a4f1984da14a418a82209e0716847814ea580e63a92747c50f1d1d0df603a837c811301bc044408780de021a0f6c05703d90dfe03a837e83e3015c0f841ef80ae07ba0f9c05703e508860398220843301cc10c421b80e6086a10ec073043939ee0398e7a843f01cc10f411380aa044a042c06f0109020e0378082821b0154086412b80e204aa094c071025104be038812e9e2f124c0194f1581aa043e02a810e822301540884e4583a2189e28785b48c0f144c128412580d20492106c06f0186020a092c125041a189c30346799c8a07e468c45ed8c9e19e2047c5ed011d17162e2807c9e2714f41da4f118cce1742787c6690ceb1c1433a438180ea0e02786c299015917d604785f502110e0e03a83829e1702641524f09806a01f2771c397009a0d1c1ad4edf809a0d6a2f5c5eb011d3b6633d83b48bd717ac2ea80608be317c40474e8588ca3a12374c5d50cfd179e2f3808e8c6f3b640f2461d8e161ba42b245f98baa18da007c119016e07e412e800e820f11941db400f809a041c353861d03c6003c0028ede820f01342ec85f9020d1bce00a808f1dc6170a314c6a70c5105b602a816d0219198e37986628ce3193c33845c58b8a023a2f4c5e9011d3a1604783b71d0a179a783cefd06653c162ea85e09e0710cc1e2844f082d082603582089e030c3c13f83328c8b1c2c32246278db2189a77fc6830c9e179230bc06f018a091c30b4efd8df2195277dc1bb0599165e2cb8ef98b621bdc38587088c431b943104ed5811e3b5402f45998aea0efc21a85988b97172c3474ef79d3a11aa34dc70b0d351946142832a8c87190c38a86508df31bec37c45ef8bde023a77ac0e905911a2638586889de70cac2e7c5cf0c853bc619e863581863b4a30dc6f30c35175637985d48217013c04785f50215189638a86428517189431a828a8bbf1c142ef4e7d8aca16c473e86e69dcf127c76ec5651dba1ada30bc047010517162f387030bb9170630b861d0b8217142e8866f1dcd3bbe2f5808e9dcf3b9c0304eed867e3bae047835b0bd619ae379866a9dd3033c774410780ba000c08346358e0a18d2774cee9011d17d62fa86f30bd53ba62f685f7020d18e62e286389dcf001c1ad4ed380de3b4a2f9c7030be53b9602e808f1dab3b542e842e385c60b1a333c7030ccd3b8e38285e8825b01c40964ee1812a0a7276fc10700ba17cc38185d09dbb1c543734ed780e63b5a76dc5c50c391b3e38586ce9db3187404785c50bdd3b5e136821c8c670a2404786331dab1c0c2f34ed3808a020a768c05704e2069c0f646e380ae09c40d381ee8c83150c2e4c5c90dc504c603881308b9b173432041b1836206cc2b9459987c21a3c2cc85cb8b961bfa767c43b02fe11aa328c65106593b362be85949d97048c0a44eb19d62190a764c2b505913b1e2d7832c9d8b06ac01945cf8b9e1942761c46b0af20ef4356868b07c13b060d4804703a13afe328863b8e2a18ea75ec6890e161aaa75dc4430b693ae608082da9d6f077416c46eb8dd6159275ac60d0d171bec34546038b96180a759c6a10d66192a34cc7150d313ac638a86f49d5f031c14e4ead882e3aae2b2869d0df61baa754c6870d271c54349429385360a4c0564ea78b0e04042004ea584da0862751c4490a1e0e221e5c3bf07960d4c00a865f0e0616fa750c50508860dd41c44e9f8b2a11a474ec6f90df61ab274dc30700e606a4136821a9d3305840c94e97813202a40c945f78db217da74ac2b7058d3a4e04f80a500653a462d886bb0df61c320d5c1ab035a15ca747c50b0a262a32746c0db07b11a8e38186a29d17035407b419b888e0e4a0cbc0930142065a0cac19b012a0652744c5130b693a1e1d986671d0b1c0c33d4e838b620cac384870b0ca53a060e781c9006539fe2d886991cfb1c543834e7b835e086273cc5750b2e127c73bc6f70d731c2c35c462f846e16c431786e50e1d39d62898e73888e16d2738c433082d39be2ba857f0b31166e2ba859a9cdb15d42c085989cd70c441868b289cd30c441898a509ccf0f441e980329ccb13f414185469cc7168c155830905ed398621985a1089e0f1420a4e5f850613f411b4e5d83ba07f22cac5750b29) (q (ReplayFast.packedGroup 6 0x348603a807309f213fc7f6489b80ea01c4220889a90d7355469081351aad1fa62c38eb88f1b3f24404878d024621e43f4844310851fa64048fc90f1a048c43c87e900ea01c4215842d10d611341dd83cf10ae1d646eac43d0b0e040407784011d520f82013c027003203da6e8c3bf07c1361e2d18f7499df01bc03980711a6a373c1148dd091370f3c216478d80ea006403980291fea088c3c682c503a23c844578203066e359a3c6cff5013a00a40f6878d00de01cc0388759113634d46c38dcf19de08a419a83370232372a44dc07500e601c40df889b1e4222bc1018cf199e207dc6ea4ff5861a1fa415587b500de01cc17c86470d760cd4129824f09e6144428381bb11363f944574f1b896a15ca658c5a300e601c417e8cb11e353fce28682528c9313e410182fd09be1b3432446418c821bba6e4c6ef0d7a12726b3c06f00e601c469c8dc9027e359a7f8c6cd09bd3fbe0e682549f83168c1858fc09fdb20ec7f5cf21106d3fa609188749e5f01d40398f2e9fcf3c8427781d10ade0b323d7c7af115613f43d547af89ea13e43d74fe588f6127a7f1c5a31f813f867f084fb09ee22aa7f0c89309ea225a7efc6f90b353f662c08fd89fbb191431e4fdb80de01c46e68d3d027e35a27ecc2db0b2a3f5e2e687009fab0f847e9c68f0dfe39b27e8c1231f9f3c6c17c4fcd80ea01cc27c84ff0fc23c843ec4fcb8b960f827e4c0270136044a7e3c5c90ddd227644e86ec9f8b15d42ca86f71f871ae4359855d093d3f0627c82030de2189417b4fbf836a06dc2b94fbd8d5611aa7ddc1a703dd0676028819d0b7d3ee6063833b05393ede03683a10bcd070e0fb819d03853ed60b3830302513ece0638fb182c602b27d7c265047e3eb60d482189f5700bc7c88e6701ed3ea627d8f889f4f11ec73c4fa589423e8e73b85949df315d4736830f1df13e8618782831d053e7e2a18f9d8b921bf216fc4f10a0a0df216bc2d70ab60b7a7cdc26705393e6635887089f2f14142754f9584e207b27c9c0e3026117d602785f49f23123c7c7c5910ae53e36254850f0a2202227c5c16501ba044a153c167060609b4193429f854e025c14f4ec38b5e3b0a7c4c479093d3e1e1de83e09f0b193c35b4f838b5a16a42d38ee788f23b9a7c0c4450b693dfe06b81289efb3ad40a64f7b85e20cf27bcc5010b691b4635d86d09eef15bc2544f758d1e1c227b9c43308d5138627b84e09ee30f3c1f84f6f839a0b327b6c2b705993dae10983069ed31a2c3234f63890e13a27aace9d0b293c3634786ff0b29227634583e091031bdc2ca4873891612240194839879e109a3fdc43f0b69052e3fd814b1102111c41c481d888e1c2a3a6c2911e19192e21a8f548c1f3bf419642fb8a0616d211dc4f30b69052e11d85ab05f6192c2d680670c1e01a40a542fb847616ac17d881d1ec6183c32c81830b5a0cb217dc23b0b5a0bea0a5c14b02fe1d32304c6250c11154e10984ea847708ec2a9884f886216d23fdc23b0b691e9e2d885550b29154e11d85530b690bee034806b05f61fea2a9c7a7103a01a403683111ec618243088699109e21cc2d084190aa616c23d3c7a70ff70c543fd47a7861a1e9a447c2970a9d1e9e2d1806900d61e9c17d484f888620e23d3c06900da192c32686a10b6215e42a9884f08321104439477f8352086a11dc4f3047620e4282850f113a223c270c06d00d63d6211dc23b0d9a20e427985130a0a143c3d3889d111e167c2bb86ef06160c3c3fd8315103908ee279806d00ce01ac2d788390a26141428787a7113a223c23d84e10daa18c411d81bf0efd3d9e2ca8f658df21b427b1c06900ce0c440c1814a9ec33c0c7afcf5b0d393d763238f5b8df216527acc47b09c13d5e1d585389eab0efc20c400b80a219bc3358edb1dde002c0f24f5380de030c0564f51888610b27a7c4b10d921a12771cee30dba177c3344f4d86b63c440304f4b891a13a27a4c03b06b63c4402f4f478a260e427a2c0e3056e04a20aec15d02513d0e05a803f00f93c862818f2081cb04a409680e5084d3c5e0b5810c892b125478b4f41892e15ca0b6c0d502d93cfe2c785bc9e7b111c1c4452f8a5e16f279dc2b5058d380e19c8e029e730e6c2f34f378a0a13ba79ac5330b793cce1ce85e89e631404797c52909d91c4606383390e213cb60b783269e5711242da4f298a1616d2793c0f701b20b1a792c48d09dd3c8e19f83589e43121c2774f1f81aa043278ec5d100c1093612685b49e37189437840078bce17c42e88671000d3c4e0d581d0800f018400383589db3179c76c4f098c9a1592290c6a70a4109d613a83269dbf0adc18345e38c52178c36e470782c21c1c17482c89ce3175403047078e0e044a72fc337032109d613a85bc8e2b0cfc1ad47138cb616c2388c16103210a2e12d828b04151c3e27d86b28e1b19ec1d9470b8a0a16d2383c0df05910b96172870582d60442381c5b10cb60cb231bc1590bcd171603385c48797014431b43c987920f2a37dc0c11e25170602985c08dd702ec1d941078736041a007c153001d1b961cc8ede8dbb019c7844061809a018202ec04d00b9017e026805e80c7013403144e18b3e138226fc59f09bd13762cf84dc882b168420a41e380a2078a03ec06700f9082e035820a86b7014c1ad436980da0da21acc05306b10d7e029835e86bb) (ReplayFast.packedGroup 6 0x32d4384407b85ea01ec11884470f8108c609187430f2101e617a8fc909ae156c11887d30f5e01e403dc6a70f9d01e63e2843d1f9a0c2c2ba85a302460efc37886990d86192c20b87c10742048c3e2843d1f9a1c6c185806f00ca01cc038883b088e1f9444f87e104060d9469c8d8b196201e403d815b0ac60acc15884df0b86146c2f4483b888e35223d7c89b088a1f3c091874380e601c46ed82030fc21c2c3e0423185ea135c2ad87af11361d0c1188f8110d908c62ba806f00e601c421b812305560c2c2d18ddb1a7a08c47e7474389ae0aac18585750b4613cc3a184371fa11d0e3d782ab11363f643a1810110b51ebe26b855b10fa1ebc428884b109210dc41d4849840613e4155830b109232c2428c30b09f235323d7c87d0f5e214444f882e9093048c41dcd4310911ebe26b887d0616168c21e8885107616042ba8d490f5e165a442c4d710fa10f42c0830b0aea168c44f888509e6165a442c07500e601c4277856d085a221244fc07500de14141c848938a023cba43ec4d70ab621f421f844711260aac10184f908620c2c7f58cb09127135c2ad887d088e10fc21885b3110b0aac18585a3107616042ba807500e613bc23b8d21105e39f41df883290fb10c42d982ab0b020c2c2ba85a300ea01cc4258835088621b41df81230f56221479084ef10fa11dc27f8e7c8f570aac18584f91acd1e8634786e68f3f14242da479d8dee39b22adc43b09ae0c2c2ba85a305ea156c3ce85810b2a1bdc35984f309fa13e427f88971e5e224a3cec43b0aea3f343c6c6b30f0b1bdc2cd4729891a14c4278455b88761ca403a80731e420c2c2ba85a30f0a3f343f086b30dee16542ad8fc08f0b027401481ed00ea01cc790830b0aea168c0388e6d0dee1acc27984f90f5e12fc2da889f1ac207746eb472988760c2c2ba85a30e521acc37b8e6d0ebd1ca603a80731e4213e43c244d785ea1e44394879d087a0c3415585810b46135a26ccd731ad204d469444d78aea01d403985950dee1acc27987990f1a187423b84ef0f56135c26c8e3e8f1b01d403883bb077e3d443d047298f220bd47e4889b0f4201c439481231b1e04043cf42f585e21e3417a8cf119f21e4469d830d0b02168c11d8d550f3a226c3d084371add35561868d4d887a16042d18d6e9a93142c43a4d3b8b0234ec3ce84490f3134ee2188f0d0e5203bc7c3879e99f30cd467c4d27886e20ca691c06f00e614447f7483d8a2620f267cc06f00e6094c12784f30a26141c28881bb19f216043e04cf98b2a1bdc35c883b1fca20da678c2f10f1a1ee42c0888105ea1e4c03780730d7233c40dd8cf9066a094a683c06f00e60a5c7f94cf989e6141c28888011fca1fe2678c06f00e60cd412747f784aa144c3f545ef8b66094a17ac2f10f1a0bd43dc8cef0ec216042ba807500e60c4c2f787f7087639b437b86b30b3e200479087f9037e3f12677c07500e613e427f88011e421fe22f7c5810bde1fcc353c43f1a8517be2f785b5088e1faa2f7c4370b420c4c291c4f31add0e8e1d185230d4e17ba3b3cd6b026a348a17ac2f519de33c419b8d27004e11243b34cf199e20b1419b8d2699e333c404e802903da088c0398e0b19f234ec7094cf980e201cc6e7809d1f723522678c09d005207b4111806f00e633c467c8d071a9a07ec7118fb9026a37aa67cc09d00de01cc0fb8871199e3ee409a8cf899e301cc0388cf09a7707e46804cef866a080c17a82f10f1a00a4185822300ea00640398d551a7633bc0e88f210fc216041558f5d05f1355610185b300ea01cc0388d6109da13bc2dd856d085e3fac2248223004e35526b0cfe9088620ea17ac33705e921c60fb81f51a191dce25381d085eb3f24178878d0ee6358417a8ea91ac20bd418585a304463f9c43887af1a4e048c013889b10da1f3c21d8de690e3358417a85b50a12142c4388d49037e1d9a438c09d005207b43ec88711a4d0bd67f3822304060bd475c8f749fcf3f9c3858feb824620ca7f3c07500e601c4216842b0ada16ec2784f7580ea01c47f4842d113615c401382cc9d7301d400c80730052074479087530fc23f64432c10110c935861118075003201cc01480711d72080c7ba8d3b19de07441628f210ea622140bf8d851ac2045c6764f758446027404882a10b6a142c280883a9d7301bc03980711a723aa46e78235066a3762754c2c51a4d34ee0378071045a089469d4d67840632c243ac07500de0e3a3b9c2f10f1a0c2c2d185b509e61dcc43a8d27086e080c6b387e11bcf16046b7c5750b2d359e0918223013a024403a801900e600a479085010a0a07441508cef0ece06fc41b487585e21e342da87731ace350c43a82031a4d359e2da85051066350e03a807108b210aa693c0731ace349c09a813b1add349e6b3806f00e6349c0998d429a9301bc0398d49026a379a3b9c027113600a4162809d03da1dcc3e0875f013a00a40f682230122143c282850b0fb20a847544773804e226c16282ab0ee621c475c87671066048c0df8cee9d73088c048809d0a9a0a82438c2c5004e226c155877300ea01cc7f58871040620ea438c2ab0b020c2c7ae82f68ee7088c2ba809d0122143c282850b05421dcc75488711d72224a3b9c5750ee61e1475cc4371f813aa603981bf19de3fa41018e131a0207e47054d5580ea006403980291fcd))) (q (ReplayFast.packedGroup 6 0x375241ec83d0f0d2006400876890c70ef421c83df0d1a1a1c35e86931d4e1f6c3ae87d503ee3ea242dc0fd01f21bca42bc5d10cce0d62428c59d00ae2144684485389f60ac2428c0570b3a01546d180a10126015c08c81931bdd213628885b49093162c1778790907b1f8c0ee88a0906f0cfc7a4480980ae342c70881fb1c5120163ea81dd1119200642681dd0f851ff63e8887f03ba1dd23e7c7250f9e1caa385c4490e151fe643087c703ba1db23f8c7ed0fe2337402a87f7822a339a3f8c05519fa1fb63f68119023635723f6cd73022e36523f5c3ef0b691f9608c8e068fbb01546758cff022a337a3ecc775030e1d8a3e9cd1d1b7e045c6c1441d8b3a10723e7c1dd0e951ebe11f829c883b029405180a10126015c02a84d10f5e39646de8e351a360c5c23087c503f207dc7238e1f0542091c1248d530b6a10740c98de3026a38123e5c0551b72345c08c8e008f8b1c943b681010eb91f0602b8d091c4e07ec70747b983f207dc70a47af9a36015c71a80a30142024c0cc82a50f12391c0fc87248f2714440e68f77058d1e4602b8055056a0baa3c4c0551b7a346c08c8e048f03345c0fb8e1a8ef7345c3bbc1f91c8517062e081e48ee33afc19641b98ada15c40dc416582ca04323b5c3b31ce219fa3b0c39706ce0d4c33186768ebf1234278474f869615ca3a1c26103cd1cee307859a8e6b10f4077832d07c21a2c32a472d831e11d238fc3ab09c60d2c1bf46798dde1b3426e45e3886e168415581231d59135e23d847f18050e46296838f8b1a16f2170c47b0939094e1ba839084130aec07982cc824b146423f84dc80f301d40398f24805301e400c838f05c200a4092806f00e613cc27d8255039a1dea092c2f5071e00a43af87810b0a01e41558019024a1e042d1857708f2102420387710eee1dac21c80cf877a39f43738f830d1e06ec7c380e9059d00a600c8079071e0b84683809f013a00a43ee80cf0fb213ec26b8253041214e226bc06f00e63ea40dd82550a261f02129c38f00521afc35885890b7a113439684091d9e1f4a067cd23003100a603a8fc905ea094c3a7809d005207b40678019044601bc43181011a66339c6dc805b1dc636f2129c0191a460bd400c8079071e0b8404e802903da3f24683809f013a135c29c81dd00ea01cc12985130e76033c7128da31c72136c432425383ba01d4037807304a609541c68277037620dc7d483a387461b0226bc1dd0b0a01d403780730a0e13bc129825509da11dc13b81bb0a2e12c436583a38c4607f2170c5a31a0e01d403987e50f12228c15581dd0b0a348c44b857705c211e428384ed0a2e101c7a78867077a214a170cd07112e228c03780731fc20b8435b8f89037620f412a42e1914622ac23f88970aee16143c481dd0c76193c2e384b305c20fdc433438f8032341c69184d286cb146471c4209841201d403780731e42141c3ec825304aa09dc0dd85431f5208be35d86e0841301d403985170a321f8428384ec824b348c3bd40798ec201e40dd80191a0e20143dc807500e6348c3fc84fb024a200428384ed09de145c23b848d093e1ff435b858503ba193c25841258032341c4028d230ff213ec3b0807903761cd43dc822305ea3f24037807308f6127c36086230fd6144c129827703fa07fc0ec81d500b604946d58d330bc60822092c7350f7204043f840cf9b7638cc68c86790232380a03cc01900de01cc3fb401980f20d94404801905ea1ee42c08fc90b2a0e3c2c085750f2633bc03980710dee1bd431d822f0d6616842b0859f197e32bc65982d904c2067c0ab80cf024908be4028793013a024403780730ec20a841408d51045e38ea1c7c437087a1fb444d87f280cb15d421d859680330bd403c87930f723f2404e806f003200a40f68761071e07640ee87fd097e1fe40e881bf1a0a352c0588d9f00e2374c03a8e1d0ffa14ec38f806502ae14b41d18e20871f1e4c03a806f00e638946a782291c4e15341c687ea86cb01e43c987b905ea006401484d709921ff41b284c90ffa1e4c04f809d012201d403988050ec20a841c7828103ba38ac7908e23100214e426d8e2c871f1fe44028793013a024400c80290ec20a840e88281037e0774706436589961fe40e88761037e0774707407986ca102403c407b887a03bc7c3407986ca01ec03c8843088e0e3c6a18878871f1ed441d88b309fa0c2c1558123086e20746b388ae86cb01e41b2807b05560e3c421888b08921d0c38588ae8e87226c43c84330f6a13e4101889b10f20c2c0918cb0871f01e41b287b50616222c03d82ab0b46215c2bc84390e861ebc1c788b309fa1e447e088ae8f57161423f8e7c8f2301d4039850509de11dc2468e7d0b0a229a1c7c07906ca215c3a1888b08721ed403d807500de142c1c7844310f2048c3d587908f5f01d403883bb077e3d4443c4791912622ba3a1c07906ca210a38dc4790aee39f22adc5390b790d9617a836489af027401481ec86cb027404d809109a2064c159c2a1067908c677a8f8680f7168c17a807500e21e441858fcd00f61f4c11887cf11361f142bc84390e121a3c3e582b31f0e1134074842f0ae20b22159c5a31f9a0c2c21c85790e121a3c1de82b102e20f8407481331fb50ac67cc846a8463048c3e98433081a1e447e6830b0b46027c04d807108c21f2c781844f0d42) (q (ReplayFast.packedGroup 6 0x13dc5374e779cee3f926b3c6b90d123f946b383e0952f161c080844f152d40ee1798e94952f2a5c20b46238d82188c72e4d0789ee0a146838fe4a0731b0432d832aa06f1aec7d450358b5a06fc7f2822f044d40ce23c861c9acf03a477d4a8d83760b1a113c47b0a86089c1198d67205d2a2e54584f509f213dc546503181d23e1a817c47b09bd409631886c09ccb0c3c1418e65204a0caa7f8c6ef08f63fc2816c47f0b0a1464815c1dd09612a5e54b8400a0530ea423043e5a0520f9230cc6190db52a4623c8a909e4b161c73e4c059e4a301234bc3c50d2d40a634686bd05c1291e52381bf13711a5e22786971e05409e2bb8e7a8f1b15d43c650258b92195a7b0c57f1ec1408e28b9021889a3cfa80fc3ad08c1407614085428c830a0c320468b8d32105a30cc69d0d161862753c3c5089e3a9a80dc2830a8540661d4837e9fff06a47ff4f8f8b7e197c1aa46db877e1b6a685c4851f1d29c668584f509f229c280bc5a10b3e309a80ac5f71d99404e21c843518e5404613f832aa01f10cc615500d87520eac79f500b88fe146426f500981321182803c44f18d1401605580990541400e78188f2a00316842cf8af88f4f1c043d34fff84ca086a7fec57f0b022ba2608cc1109f213d45314ee9809e3ba253fcffd190213e453f4ffd89ea13f453e4c9d993a13e427a8a9a9ff7304c27c8a64993b32a427e8a98982332746084ff982fe0ac234bc69d0d2e3a9a64ec4fd14c12a5e34b869c95172a5c27e84fb15152a5e64e84ff152d3fde13f8df49feb16447f9c4910ae53fbe06280829fdb10ec21b8c729fd70c1c136821a9fd3142c7954fe79c6a07e468d4f6389ee3d8a7edc43b18013f4621d8bf8971310ec5c44fcf88820f3c02483f09f9b30b45358d4313b53f2627b8bda94cf0f14533488f8a1a223a611c4370876308a7d1c4f71f460b827dcc4ff0d653e7609583069f330efc7c1c3bd189d3dd635d86549ecf06fc73c4f6389f2292a7aec3bd0b8d3d6e32786f49eb31b242574f5588f215f473c4425884a15ca7a6c12102913d26348860502393cfe2c485bc9e5f011c044474f86921d3a792c4f71e49301660284ff14c13c9627c8a5c97b310f421d8bd89e0f060c3814ee383ea0caa765c4f717f13ae627b8c089d5b0f5c09384289d530f1473e4e9d877e0ef46234e7b8b3e11ec27b8e719d22127a33cc59f08f613dc33c4e5f830605f44ab4e3f9eaa11aa2cbc57f0b2d38ee13282209c5713ec3c64e239e0e1652710c4f71eb1387e1a583829c3b167c23f857d0cd9386e2c684850979385634786be9c27163425e464b8246192a708c57d1ece0492705c1bb0951372623c84fb1b91381e74685729c07030476c4deb89ee2ee26f1c6990d51166607785989bb72db47d48b689bab008c05182209ba71c4c1974dd19d3a166a6e7c4790f4136ee0c18d738c1e39b26b4c4fb1add359e368849e9ac313d46504d5d82fe247a6aac57f1eb533be0d7826b044122a60c18bd4912b32a427d8c9e9123224427a84f71129224644884fb11511fc616887f08ed702ec3b5476186821d82324c30b0c911bee1ce86fa996b0c34677487d8a0e32d201ec03d10f9225e028889684a7110c12941c38072070a083c0bf020d337e1cb8cde9aa7057c086416581ba0592092c4f50249353621c8f868dbb02c436e4d4b8a063d8a6a4c26b1cf5170625685c08b97172c7374d43837e13fc7c44d3b834e07c216fc2df09d534e62a38f9d0b3534a605c85c08efb174402f45c18efa17023a1c19f0e85346668c8d2909f63012694cc111a3313d427b8c069a1729bc27e8c409a0f08bc2a14cff8352074267cc3cf085133c60b48f7e99df10dc7654ced892200ca66fc34106cd332e79f832699931414249837309d132fe14e850d054932d61098250996711241f84cb18a1e39ca30cc435077e0f7a0f2c61903c922ae7cc846c914f108c095410982b60fe408448a38142024c0c848a185060c3c199489f8126005c041489780d6067c2e1488d8142024c72f488b8ada0fc2442c6fd0b2906160c28eee90fb08d403e48798dfa166a390c2031cc517d605080930325000e1d2804b02b60fe439080b903f209742f385f50ba2000c02e4867886a37420d1c50d0b6906860d181a10b8d19b62ca85f78b8e1bd2004c66d0cd617dc77780090211218e23d84f7093d2146010801701ed20f66db81191bfd20161a38366900311042da47f98ff2332c09d8cec8ff304fc0998cc886cb142c280837e81f703ec42483650fe31674051809300ae134426487370e4a1d5415287cf050a389a3edc10103ba368a3bec013000a3d321b2c2f106c91c7601d805f06aa19842e9436581f6029405180a100ae134426487550e961ce438e8e3708c23a843a8853906c91c7607d88490f9d03ee42480fa8d2b01543f8441d82fe365207dc40710a21a5407d41d786a2170a07dc41d099e167426884c90ff2200441e87fd07620ebc3be880510c61c743ed81db03ae01540258ce71a2a03fc07d8351069e1bca431c0550202339a3bec0550f8a339a34ac41d10a2133c02580bb09a213243fc8801077a20f43fe843910c600ec43387190eba1de43be80611d4e0d3c0ef85d10d2a16fc34480eb1f0d219e41e83bd100a07e40fb84fb10ca1f6c2c18fa90d6e1ae434986df07fe12b42a14865877a) (ReplayFast.packedGroup 6 0x34242568d16807300e40ce8f1c8e470aa42e342878eea0a1c39184d111111e8e7e585948e471c8c43f857d0b2621c440985950dfa1bd4310863b0f4609dc40487d10ffa397444081bb20761fd2404c57d0b2a1c0432d88088f470a1c3d1887b0a1a153a440c2ab05b121ee14384cd10f61e8c391887f0afa165437b85170a1a221c294888290e30a1c43885170f460a5c286872310fe133443d857d0a52220c440888789ee1ae43678f8910bb21747d548718f46223c143485d8376080412847a38e4621fc14384cd10f611e42be87a309fe3d9a404c31d205e1fd23a2c57307d60b32391c4c7050d15162c88790850f21c443d885d0a8a145c44384b90992222414387d10f220bb48008812850f221c42e84c9111221c443d84fb0a8a145c2c085950dee1bf435c85c90a861d141438d1108fb09dc0dd81f510110a1e44385450a2e13ec2c085950dfa17242a08543050e21742558723073211f469cc33f1d0e0d6a24ec67f076511f613d82870b02165437a863b0dee1ae427d8fa5093a06f40e081f50ac611f442982dc9a23218c298888290e3130c42ec85d111221c4267887a90e321fc42e8889110e151405280a310921f442c287fd0a72145c049847909621b1436586b90b9a3ea46a182d903761e8c15482ab058e1fd417882a510f92176443887f0a8a029405185390a2e15f42ca86fd0b92217440982850a8613cc27e84fb0f4621ec243906090bb151443f857d0b2a1bf43648517062e1ff425886f50c761f442b182dd0e8a1f44080885c8a8b36d42a2887110fe15f42ca86f50c760c5c3e887fd05b20aac18a87f48aa7141c2a94871910e015c261887b09f615d42a287230096384c18b84770ade12343e888830b020c542cf85951cf23e8c3fa8dd50dee1bf437a81bb03820aac2e4863b058e0b6430e8fd9066e0cd40fa81d903ee21c41a180d119f634e42a1889702a602fc799454580ae151470d887b110e1324444909320b21f422a2c8871026024c05182a50e4621fc6888daf1112134c2be84990b2a1bf438085c90cb61512688cd111b6b22246d7d02101f5344643f88870126028c152805710260a1471685191106221c409887f0afa1654380865b0dfa1724310809301460a941428723212e21ec24385030a8a382c0fe4545850a015402581db0a8a34446d78e4f032e14747268df71c9202ec0a9811900763b522a2c055095a150c2a28db51a2616b405d83331c96046419f871ca12f164c24c84d2a127221c04980a3054a12642c990931106134c02b848d1c25424e2c082d109f6164c02b8fa703760bcc3dc50598b361c0418e83170cb61fd44098285205f0c24195500189f6166c1428f9e9f8713dc82c4fab89ee40ba611c43d18450b8627b82e08167143c254403d816600f2129c50504a5216e0188faa90a7013c42d47ab8b3e1eaa1c6c57710a50026027800887170e342d9838a9f7300ec02f45978aee3ee2202c5771f850a3e14a828f01590db61b68405061a2ab2202c36d06220c54560436d880a0db47a68af9086e2bbc2048b17200215d42da84f30b2d172e2e583e09e9b10fc8494f0d82fa3ad2587c2851d051cd615d82c8880b111c568436d91f62c3c58b8aef080a2b841de836d158205c41888734961f0db4560831102e21cea3f0c18f2129148e7868f8686db23ec0c781710fc21f7c18a9095155a116c58785690af616245778b170a4610c421b8af915a20db42134523861a168c2918ae101de3ad47c38af90d2210fc21486111e99148e22285230b692c3e18a8aad061a168c3ef87e1031e425422d88fb031a05c42de853707562c3c23980e508562be421b8eb515c210142da8aef162e13cc2c18d6e9d6b10dc1df80ef07c23ad465a509586360c64056509388b211d2848c183087611aa847cc1309ea3052846c25704aa0a3c110508b89d6352425e426984d20a82844c07100ea10b2672c11b022a3392098c3cf07a604c2843c48b2105337612a825705220882295c52b04d2153a3fbc203046d1fb63f68cfd0fee3372842c3d107e1420e28484a8a103024404e829ca0fb02ac83e426984ca09a4275507f84ca0862770c0a71dc141f604c829ca0f706a410f5079856e0b2283bc9db03ba30ba83ac26d044141ce1a4837c9e2f3c5c1755071861e4042834c27103dd3f0621c8fc09f0741347c18c2a9a0b1b0c26f47b9a0d234143dc8e0e81c303842b9506d85720aec0194e1d8aea3872834d06d20d138a671483f91b4141be16782cd056a0bca836c1fb03ea3422835c3091ae541a671387b91a1d419e1de8b4ea0cb036406d85729cab167472a506384d20a92830c1cd0951417e1ea837ea0bb0efc21a868aa0b72b0449181011755416623d84dca0af045c0ff5055877e0ef46265053877a279a828c2f3058d2e961df83bd174938ae2bb8e2aa09f06fc36b468b8d161bc276ecedd1f51299e1df8a66a09b0efc1e28c20a097146411350498aea165a2f6c5ed06d10a4e149833c99db123c67650478b02411623d84f71ecd410e115849ea08313dc7d3503f8afe16045734a97878a2a5a7aecf5d0d6d3f9631686529cf713fc27b8a9890f31a6436d422b8d7a21e2113c4ff0aee089c35986f11cf61b7c3618543044a40ba113c2270dbe1ae43678fe5045640ba81ec1bf1cef39dc2cd4a7d89fe13dc53e4a6f89fe)))) (q (q (ReplayFast.packedGroup 6 0xe5c1a083689c0714f470140e181be0382742c39b1d09018605d8060897312e478d4eb18b3e3ac276fc2c71d9234f602480f69a6324b45f78bdb17163c3459a44d99a7a1362696cd2d045a08946984d2d9a5a08a46ce4eb18b42168c5b0483d907a3452297c45b0a5d38f600883589b97059c1834d6b9ad605fc0be89ba9ad723140c188ba97bb10f45ee4d278aea3a0a43ac30905563f8a436c30b04060a0c6b248358a1e20d2425c3bf01de0f8241dce6d1d62398a417c86d113610f421d882f1076212a436c43b086e349c41d886c80f313cc03c8fe0906b112443a47f38b42168c3f94833906a10cc41946798aee19e2682c2030a3238f23afc07500e61d7a315c7f7040634143154d6389fa3e826a2c6251cc535066b88d450276372a3b3c7671ac534fe69f8dc5027635aa681c43b061a168c0c18dd299a304ec6a04ccf9a0200a2666cccf1a0633341128cd09a0708a41168d029a1b027404d8019064d340603980711dbd333e6678d01046a34327fac56b058d222e224888b01653fce2c68ff29fe316746ca4f51887610f45a143cb805e0f547a883cb084d3f2e21d8b989f7310dc21e8b409f4b10dc21d8b5a976310ec21b8bb09ee701cc03a8f2090fb084c43e8f6784aa031404241c78916071c0594c6f887610dc6374f1d8b3e13d46b74efd9d2a41e402482169b6b0c4c21d86b292970b5c365c5cd0d9524ae05c89588f3b3bf476643cd879a00523c2c6670cbd1d1e05d8fb88ce713ec5f345278a0e123427542178426085c0e841e98b0a40aa0dcc53109d502e6261895703d214c44ad859f0a2e06e4263895d118a02e449585270aee16d421882f1123a0a142a186df06221aca0f4c4c712ba130c4ab88c51256149c2c681e911ba06fc1408673062a247418790110ca616d421884048ce7231446e81bf1216155c4ad87f7204a218a2abc48d211507a6263895d0986255c462892b0a4e15dc0f4891d050a16d421884a1121621c44ad859f0a8f0c4474144a18b460c2474141e983d206e60dc88f50986255c05c892b0a4e15dc4af82f31cda16d437b8431062a242c1a4c5a31b6907fe13b885c83d30bc405c41b98986255c46280b90a4e15dc3a3828703fe06ec0df88dd05de0bb415a906f12be03a44a0857f0b2a1bdc1a48937041203d442d80331fea07a41e781b9129608442d08ddf12150d264a0857f0b2a1bdc344822b877a10f41f041ff8986255c46280b90a4e0bbc176895f123a39dc263895d050a130c4ab8527095608ac250849f0aae165437e86210b9207fc0fe85430a8e02ec7dc8263073a17443398524817302e4264895e83cb06fc43140b9925616343a382870172256c246853109d63d2c0f288f5056a15cc1a48f3b1d9201240d490650065079649580b912b614c47a5848d09d6130c4ab84c712ba149c2bb858d03ca24742de85b508360c544a5890b0f3a1d362d08dde83cb160410085950dee18b43228e631216084c74a88dd03761b5a05cc7850986255c05c88f51e7606ec3a640b99e3a23744858f670986255c23d859f09aa131c4ae892b0a4e15dc2558f730d7a0b8424f81bb00860b1c16782b901d202e448e85b5211a10c403b80450b623c9c308814d024611044a540b9855616042ca86f70dea1c04322861d0c76196c73182f90686220405c825b033e034c14281e49ee716044424f678f0a0c3448547858986255c23d85270f0a1ae424f8f3383763a52678cf5119e2109a495c92b0a262374282895b1e3b131c4ae85270986255c46281bf0502218c36086310fee242c18a8313207224723fbc30b0fed0b9e2b984bd03620b9a779c5a3061a35ba173c27105ce07b2044c04501113ace0df874d8456218a293c4c312ae1d1c14384f309fe13dc27d88dd1256256c4ae85310a4e0e441b7816f0e9a153a674c2b9058d02e615b902f1215013e026804f00a633a2047c04d0172096c0474dcd887e04aa212c425060d34f67598dcd1a793b5606b80db0851149e2938f4a9d6704fc69e4d37827e04cc69b45c1874e1702743c0b100c1393e2c28d6d83ba22026b2cef31cc5351e2bc843d0d6534966928d65026a35b269ecd47026634f26e6c13b1b9933e67df82188bf33efc75242898bf20a22672c347073e0d6a319c03500bd0be615582f8879705a4094426b99f2339466d41af926a2fb40808ad4802701ac12d82250c6500360d7826b03d9002e005835b001a004c1e548838a06220a44bc04f00a20b720f2c89703c9392e21f8459085109ce13981f29c93113c7b94e1b872e0ed2158c43b0561382e27d85771f8a155c2aa8e709bf70ea41be4df786f6109a6f0c2ed1d91377e21b8db5861a1aca6d7c2ed1e75217623d86bd0d9a217424f4d999d66105a6c6c5771fe122ae2d1817f061a22aa694c25d1a5135d627a89d28bd701342f54d5f836207c268ed0791d4908761cf834706b106de10e8219036e13a2688cddf1b1a0fe46f04cf9823604646ad48899bf637dc1fc8d929107121c275487f8a5213aa43dc44119f100e60fb803890e312342a947dd80aa1f744388d750232357a438c117023636620f3cedb03cd214e15287b88fcb36fc3f28d1c9027139c1bf47ff8b46167c3ff480982463c0a3fec0a50146141c286853881a3034406683e08feb07840ef88528fa3015c71883f91c6d1dd621e8d6e833b) (q (ReplayFast.packedGroup 6 0x252e27b8d668e6f13d482e447d929620a4407857f0b2a1bdc3449121129620a423e82871ba21cda4a5c47d0907102407d447d88fa20a43b18483099e205a241c483103611e4226847d1052203c79f851705de1eec39b810103d207744a5448388fa1324414447d889a120c40d911f104211f428b838ea23f015c671c48d0a62384a23ec4831036130c40b876308f6203c27d805700aa15fc73c8f9f03f607d423e83f919c5120e40784ab223e15f42ca86f70d12120c14391218e6e01ec201880c890714ec05180a50a72113c4058ea1102112062408482a23f164c22685bd0b1e0bca88ed097101537262bb8dc8860b15cc1828cf8a23715fc2c087c69faf13cc7eb8c04a2333f5c1be83ab015608642754fd789d213bc1378cf89adb09b48144d3f862635ba69acd6d1fae3b32368c6d11f851d9e3b38d3f027e04cc69a5117887e11141ec47f78c621fda3c2c33f0e2a1e141aa4ee980d23ba2210c421075241ca7dbc4651f6d445613f82851535444e2bb857918753bfe1cb83b31dfe01f2888ce6707e13bae19f83a780a60e9c775510f878a2e5a7d3c57f1f4d44362b9910b87ae0f540195109a0ca03da883c5130335441621e8be0a207285c4c2828313850e761ce853d076d08962ca86f70d9e3e7c11284de9ca302a41be4e4d9ca20fe4726452b8a5611d2880c43b17fd204e1d588128c6f01a431b4fb7872e02fc7db870ca1ff059c7a24f659d9a3d9480550fd887a2f8a87dc13d1a8d43e61898a309c070e7470150f782c20ce41338327056a163c17550f580d6096c7774f0f900a3c3c10e50f3981213fc5324e7b9cf62a3c27c8c9e9d7f3afc19650f189f61c6a877c17f1d693f7e2bb84fb06913f7617c8cb59fba393a321c64305f118360bf8cb51fbe18327a5c5311e95378e36d8de3212143b623f81e8a1d7058413a50e9887a048c1df8d999b320be2783c43b1e0d439e21d8b6ea1cb0a9412750e383060ac27e5c43d1f9543865ef84f517c1437e4e684fb13a543764d584f7135937ae6f58bbca1af435c4b284f712dd436e0b38274a1af13ec27a8962a097435c5de817d12b522a64548c988e3f1c7c21350298ad615c47f1501b81be043a7d0c53105bd36a66d4842c9f3b13f480d4d49891a3522425c43510953cf61d28fa087970dc41e547f789f21fda047c06b011d20161cf88049dcb0e647914ec18a263aea743c2411d8118ce2858f3c816302c4319487f806a3a1a42dc50110fd1cb6223872c9073110441c402b8056216a66ec50d19b9089e2cf822687cb13dc1f247a78aea1e9a762c59f209514ae21f8f9c86bf1404295405d884640a2028c0491d8900261fc805100120d7c0ee81e11dc9002633880090bb6076402e50d984de139c3bf427184e207ca86bc17f0306248a6e8cdd11d9d3e3e2248e88890711e42418f8ea1ab04048314ef79dee39ba869cf03026e39227bacd431eea3c02868c2ab0fd122762bc889ca19f10dc091868a9f3f3e7c2ca50618af24182866c0ef0f45432e23c81e8a1930c4c27e86ec961f0c4458750c786221bb2862c43d01de172a7e7c3cf1f9e3c4a861c6b90d12127c2d58f869c1338246e081191a3d430627b84ff149d35262988f4b09e2141c6a44d9b8b1e3c5a697c48d09220882678c1cd20dd094e1ba8cf107ae03dc02282529a5b366c6968d2ea17f077408082dc9ff310ec7fc41b185d609c40d850bd88623ca285dcdef1b46046468450b985de3cea304c123061a05f465a860905f142de1f685b4a16b113443d50258a060f441e98e81204942ce2878f2aa163048c17c50af8d421a6c38486ab028211aa75fcebf05b142b62819024a157168c155861ca1530e641da45cb877a172a853c4790b061592807c4871bf2143c81282530352011c120900e84e712ec139445b8b1a116c29b85bca14b0c4c1868a409b5304a40978169084d366e03b8d2d1b3608d46d4401d803a00b407b50a384e23cb21afc3a507f20d7a42bc0610732215a850c20320151b2e6b686cb03d1427e2868800a13b21cc0e690589cc7035c0954ded818637a602280849bcb16cc2e7cf7705990cbe73185cf065d33260188219043e09bc6644cf786ea3cc267accf519ee33ec0fb8dec99ef07ec0fa8cf699eb37a467a81f91bc9426e016801b03a14266283821304a9425e2858e7297e713dc5f94d8d89ee3632291c5870a4515762ae8e7883db123400f801d097a07b400680ab05bd424e0be873aa11715642aa843d1139418e2cd811d0c061bfa830c43d01de22727d8c07507523ec26c0cdbd1b02045c68d502982d240a2805c4f52015417628c8540a0b31444254502b8a0e13a27cbc5171f2d404e18785969bfb03d47e78f6c9bf30dd479b4df3839603d416644db82fa0a0c6fc8dfd09b637ca807c083012e3a8410d4f39887a10ec61a47afa026403c61a462b8b4215e482e45eb89fa146423f862a81b30b1c16780d9008a021422480f6817b02f481541e3817e3ce2003c03b00c1001602685e71dde17ac00385d10c360014031810103c5099613287ae83df152c83141b1836207ba815c25f1ddd1c561cc8714a04b121c2544fb782aa3eda810c38306fe110c21450118b6e13942b94e8582aa3a12800c3a7095a0d6a76dcedb0e8535961848d649fc73efc1104fe1888a0fc27d0c3f906b93c6e05d85ea8683) (ReplayFast.packedGroup 6 0x3dc6c146a580061f2c19c877a8cb3015c02a8da31c62342471b80fd022e0f8e1d283e287ff0b4402b80550eaa1d5c39f8e6d0dee0ffc32c87cf0f211966201873d0006447c18a87510ffe1cc427a860f861a351a1ffc7570eaa39b437b83ff0aea000c22c911f062a1d043a887ff0e6213d46ef43ff8e7e1d5c73686f50d261604201873d077a11341ff847105a2015c3a587cf06ae34246f784d3016e126438e8e2e8b231e7c0e8429d862e000a0f7c44b0b69000e001859d0c1e0a7425582f305a207bc051809300ae005c01186590986131c44c82a511620a142c887b303a241c473281bf0ca6385c70c8e0d0c5a1c548278edb0cdd16460f7860f0006167432c829d098e22c414284c3113213ec0518093054a0bcc2c880570d4a194c32b86b90b92150c28b84bd08ee127c0dd831d1a5e181c42046a583de183c001859d0cb20a7426388b1050a1a9436bc17d066119660f7859b0e02196c3fe873b06620c240f7860f050a000c2ce829d05e6131c18e8802853b1a940f7817d000616743d287ad113215dc14e86d705e61a940f780a301420c7440381a30b460c24218832d0e06196427b86b1115a2104294844719960a1c2268ece8f5b07bc3d6873a901f20b403d88308f5b0c440f747a988823dc214ec60f0f4a028c050809300ae005c011829d03a21ff40c88cf48f4b133436bc0030b3a0bcc0518093054a134c36b87a9101e1e923d4c1ef0dae000c2ce88a50b361c0432d90710c1d1b5e30780030b3a134c0518093054a1a940f780550f5a0a14408881703760b1425384a504d60cc432986550cae18b437c85c91d9a1ecc36b8f9d0402145c27587a8902f028c04982a50006167426987ad1022029485685390f53028c011821b03de183c14280030b3a0bcc18e87a90f6622b468288068f5307bc30782850b361eec38087a90cb641c2408c0030b3a0bcc407c1cd0a2242b440847ad8146024c15280030b3a0bcc40782c5215a1eb4288881184a20c746ea47ad83de000c2ce88b10b361c0432d860f20e21eb2407c1ef00061674458859b0e02196c051860f01260a943528055101e33c41358f010f59203e30781ef04fe0a1426784cd19e21eb2406c05700aa36740fb8da09017129c2da47fd83de05f4352c80b0d4a1d2430781ef09a213243aa874b050a1ff4393830f2072350a3fec1ef0c1e202c2688755050a13243a580a30126203465f86a50e92015c3fe85070ea214646838e2d03ee344a406c80b0e7e203414380fb089e16d43a084430e712036204880b8006183c17986a50e921d5c0f7831d0e62168c184873f0afe1654380865b20e20cac3938277050a1d540d1850d086235bc27b87510fb314a42a746a58006183c0f780a30142024c02b80550e7e1a943ec875709820bbc20383270f9e202c393829d04fe38a2405c2b70042005c07b8f6e8fb31cfc0f780030c1e164c73782f30e020c7432d873106120cac14284cd0ea91a96352873f03de0a1c07d87571cde1bfc35890908d4b008400b840301ee10243ab81ef0e7e15fc2ca87010cb6183c67890710e4d11561cc835887c7219c22a86a50cd63c8c1ac83c107c5183e01080170c1e03dc050809303221f6414384090e4a1db43c590c50ed11f6600181ef00aa118c0c1840b05de1f14392876901de355a307c1ef0806101c392876d0fb21e2c73783110c1d10462b883f0879b10441e647d189ea39f23ddc57d09ea14647cf471380aa113444484651c9a36c20ccc333001f32e438940038332003c39e8403000511f688f8750832f0c2417c400388fa06643ab82870e7e39bc37f86b10afe07bc0c180032121003e0cc847d0eae06640f783db0142015c02a8021002e1cfc73781970dee1c0432286890cb603dc83c8311087a1cc4094832b1f0e04cc67982f91bae003c6c741979cde1c0432d8197065a03a418490790e61065e73786f70e021a2432d8ec71f0d000e0cc81ef00ae01540cb8d951c0237bc67e83110006388a3c8c7d11b45099607b86948333066445188510d290666050809304ca100c0cc426588fa07bc02a87cb08060a1c0c38d9504ca21a408083f90fce1f942dc879084cb015414381871b2a1f2c3dd82650fe3446c2ca86ff0d621f1c1fc8ece8f770c446b9479580aa20f2115c76d04561da223ec84908f91d8e14281011b5911f60508021002e16242418407089a09d407b907884cb163c3c841ef84ca206c3dd88290afa07bc26988270ec6028c04982a508fa015c3dc81cd0f2a13f41408e431c4e12b47cf47bb81261d8c132881b08fa028402b805510921eec0ee84090fe2066485d426584ca07bc413847d0992130c414881709f615143dd85811cf211ec88f88208f83015c3dc426583de11f4051809300ae06ec429876283df07bc263881a83df07bc23e80a301423a5479d832683df099400b8023099a074428681ef0a9d099600b8023099a074428681bb102e07bc6b3857d08fa024c13285b510163b042248811101a41042ca88210dee13ac344856f1dea219a0f7c1ef0f7611f42db879083df14a4410847f0a2e11f4049801700461d8c0ee81e9099a07bc2a487c10d8a205c44381d088fb11f4413880f223a0a1a407c47d104e131c40d880f1acf1344414480f901e39bc37b86b90b26118c23e88270ec6133440b8d430f2a14344058f2b0815))) (q (q (ReplayFast.packedGroup 6 0x243c58725004603a402b8287053a1d7473686ff0c061f140bf811c80af002402b80230042005c02ac3db01ed008e011800908061da4004878b0e4a000c1ed80ef1bc21d747e9822a8047002439280a10126008c0c986948047000c19a8022809715542af87a2804b0ef444e402380aa0024011877919621d92011c009004a015400180170046126408284c70f0e13ec3b28447103a16d43c1851308f61d6c0e88daf0096165473c86f50806089434987690eda1f1428b83bd080211341c741058932002426990970ec9015e201876880ab000c01280090eda0414176875d0f8a1c9473786ff0d621c6414380a10126015c02a819308763b3c0bf87131b221144229846d21aa365c670825d00823c6a082c0030142024c0c9833c809716043ae40258f16002600480250bde112439c4025804a012c1238287053a39bc37f86030012040c20582870142024c02a8021002e11242208085032604ac3e6817f02020474695813b1b09040e73786ff0d62113c767402580960a740048247050e000c05280a100ae01543ab87e70202009443b8461089e33ac6df8da703f2102c1f78db306761f72025c8690e7e002412382870006028404980550042005c02585ef089202140c9812b10b20c540bf87ef0c1a048c3fc81171b09012e0048247004b110420540098262009412382870142024c02b80550542064c0c287570e2e1d24395873f223610ec00481750302012c6d18ce71b7236f46db81dd073220da025c057009638c4124878080971cac39f81030b221bdc88d85750e2e0a1c02b83f907ee3a7c0258fa31c5e1d4488f87ce80970e6402b804b020a34240ee81d91dd9041619f839900ae012c01d8747106e17440ee84790b7e32f4156861c8013015c02a8e051bfe33f47008def1b2a38fc01d80bb07320cfc0828008830b091c1438025012602840c98131054201543e581850fce1fc420e41858126091c05085ef004a064c3ca87cb067e0a1c3c4839900aa015c85d83db009607740ec87150cd219ac3308353000201646738cfd01fa0612150c0031b5e151423e84d282631e7c01287930146024c150880b0f8100962f781310006152420882c10126091c0508193004a0a1c05180570b6a213427984a3054210ec3a28cf5062a15ec0bf87571de61cc2208c411059915260128131048e0284049819309a6000c17682870146024c02b911f0b6a22442a48513054233d418a843b02fe1d5c398911b1de5152600185b5223e024c00b8515062a375419a8085049d009609885ef048e029401285b503463de4279854d0a920d940498003050e028402b83150eaa1ffc2bd8193087633d40bf87571a7e1c9a3aac003014a028401085bd062a11841e78da8826304c423ec4cd0ea904c62f78247058a0fc440582c500060bb40dd801700460744269888d02621d5c3a4911b208211f2098c7670142000c02b8315049a04c419a8d410ee633540fc8d248ee7015c02a87f9022e07e46c8476782fe0a1a3aac01700461d2e0d181d08b23446c2ca42498006028c0498017004616d419e82490b220a8239ec44f0d4b0c3486745ef848e102a1ffc0fd1fb10f8e15581d905b1091e12383e30346000c44782970126005c0118447010a3c642f743e3848e1334012802107c6111c222911708e6005c07b80a5087e0df444f80a11b9a10c42d9802303a20b347b6856b0ade3f5c88c87ff0ece1e5c18981bf0f1a22621f1c2470b6a425c3cf854d002e008c0e880a31ef2086c049808708060f8c1ff872701de1e6a1ffc055199a34b408b873887c7005c01181d1004203dc02b86a507c633640fa8cda87c707dc0fd8d7a848f0f8c12383ff0e7a16d428987be8e7b111c3df43e387c6000c18b873d03760ffc1238021002e1f8c3f381cd0faa100c07b87c320f210f43db830d1c151cf60108017059e100c07b43ff87fe028c04982a1048e000c2da843f088a1cf417687e30f1e1cac3e687c309fa0c4c2d083bf20c11cf6001847306791a9602b8d7719ae07e46bc43ff848e028c04982a107fe015c00b80230ee61ee21ffc00305da1f9c3df878f09e6141428787df207a1f521f1c2ed0005091e1f182470eae39b437b83ff089a223423a84470e710ffe34d873f08061cf41de800307fe1a943a0871d887e0cdc23a46a5800610d420b831502461cc21ffc69b0d1211bc22c85b50e8213cc2d0843510ce43ec20b43e387c6113420183ff0b0239b437b86f50d121a4c22c86a5108a212c42c46a5820210041e283bd108d0ffe226886910ca21521f1c3e31cda1bdc3448403014a028404980250042005c01180f707fe16d440785050a26391404182cd071615c47a2902087ff111c40743e3848e21a4080840310aa015c02a8021002e0ffc1f180f70cb303bc6ac43ff8806215402a8021002e03dc0778cd287c7100c42a805503f20f8c40682c501de356a1f1c40300060cec42a80a101260154010801708ea03dc6e6844701de021443542478146024c02b805508060ffc32c83e310d204046d18ce703f207dc6d68d9f0542091c88388408cb3008400b847104c90f8e73686f70d12100c051809300ae01541f181011b46339c0fc81f71b5a367c1508247220e203a1f1c6ff0c061bdc344846300aa211432c80ef0e3a0f8c352471d81fa36fc0aa811c87c7118c010801707c6) (ReplayFast.packedGroup 6 0x1b2a455c43b1155094e22182528aa315448454439887235ba675c2b51dbd338612f8e0299b706a468e4cd98b3e3632197c309065d16962bb90a68abb16942ae41e382aa078a43ec50710f9170613185c08caf3dcc32b46259a46189266bd04b09ee397c6ae8dea99ab0c3487c47359e2a1cd40874a3d86260c3451e4cbf862232fa480c3111201334e18988d499a30c4c50d472388f61c8a666c30d153924061868900997f0c3458f4cb9977a2e7c6a68baa8e470ef4391894a988f0c4c5224c3986220c4c5214c1d86220c4c5274bfd86220c3458d4acf86220c3459340818a2602041c94a978f1a012c80b4a6f8ae20b0465947878f060dfc0548f7f0f0d29b643c878c94bf15c487f8e4a94773ac43c647818b1a1e0229bc5370be920a621d882887bb15d423d8fa307ba171a09cc13905f91dd63ba8ba08f7f1efc6b747818c1a1e024bec43b1861237e84988de928f10f421b8ad8916315c465948ad878a42aa452c7010cb60a0c19548a38876289244fc2b908621dcc1f8489985721dcc6594891983a040449e488da21e2e52444c45921d63d3243cc5a30aaa157c2cf8b49219a244243bc43b17f921ce2d1859f167121c6186831312ed21ae1868313147121a618683111649218649f8f87128d217e5d48f87173521764338c4690b30c341898a3e90ab10ec4ab4853887a24e2428c1c90e2521362798f2b1a312126017837e908f25f445089b4908b10f421b8bd6908310f45ef4831887a10ec619482d8afe16045784829960a2efc17c8b6c904f0c242f7482196ba113c5a9481b9d963222324c47f0c91205e6928d3719a2371a408c5a30b3e26b22f7c5ef1add203e3e68d6e8bdf16042be8ace852714bc18d85ef05251f362be87cc8f8b0c443e2480d86260c3451d480b86220c4c5264807a1fe059c7bf82c8900710ec56547ff887a2e0a3fec43d11dd1fe621e8ab48fef10ec4e547f1a1823d8c5e247ef858e0b2484d8d3c8e270ae438947e794de29b427c8c388fc710f456347e1887a27123efc43b087a30b23eec43d0876276a3eac1831e011f3e2d1859f16f11f362bf858115d91c7e21f85670e3d1f2e21b8c788f8f10dc5fa47c58626292a3e1c43717dd1f062878eba8f7f168c2cf8b7c8f6f080c41d47b38b46167c51e471f8ada116438f80fa8f5b095412880c51bd11e964418f210a660df23d0c99f024626e23cdc5a30b3e2c9a3cbc4fd14bd1e564b784f911c9122e244848a8f2305f40c189588917122c3b9478f89ee302a158c44f06220ac23c5c311061a0c4c51647898062007c0e847718b461dc23c3c87b07521e0e1e78441085b36a406b842c8f03128c2b9477ba16e15ca1ebc3cf0ae50f561ea83d706fe0574215402b803e00aa3b9c0f50ee51de606b812e8b2f168c2cb477381e600ca3b8c59f16e51db606a82ea853b048c14e4769830610623b3cb7518b6053463c476581ae03da3aec4f710b9165e18585968eb70d3c0eb4757889e178a3aacfbf043d028e29485010145188e3118d4284eb118413a4751889e0f142f1474988f240520a6c1231ec1028e0a680a28e83048c54b473f8d6e1b0c7d547398b1a18342b947318afe0192395c2031c410f461f8841107a60f440e581c500651c9e04c80a9032108b66998d9f045a36aa392c0c90be91c6618b8d0d0be91c5e0c3877121a11c4e00e82cc8d8304ac731909b1ed9000e00191108d2b000c886468b8006442a028c00300a1195e00190248c4b000c84e461180063ec2306c00319d917e60018872851f000c14745f5800642522f7c0030fc11646001906c8527000c149402b800600aa2a4c0031f6515160018f5289c7000c74040ad800602b2019c0030065128e0018e66892b212c75e8e48883f107c79844838d8a07a223ec6cf0d89114614286d6883b0bcc83c4419889e3bda20bc1831c92355435643f788b2392c82f842a836f142c294837519ee09b40db42a78a5216f42b485670b1e10a4153885a82eb14a407d81750ad2163c42d82a71c950f9623c85831db90396072842a86c70e6c1d942f985f204e4196433b8006116c84a4335877a4182156c50b1d750a861888d46853b113c6f142878352216a132c56f05723a9442d4249852e142c3ec424788fe1e82115c435109603bc7be41b98a0a06e2112c12310963da417c420585520b1a09ec44f027a219c7618687026e21e209ec13d215e1b6a0bdc17b10c507fe2e484fb03fe150a0cdcd43037e09fc0bdc7f70d8105ce15587aa829b09b40db819b0bf1028e79880a310b5024e1df843501de0f941a8812308f6219c75a868d0d0e1a440bd81730d7a1b3434c86250c22127c20c8417029a06fc1b1844d0b8a0814049419b8ad241cc2108f34830b3ea470a83e08303000c8858df7006505d621f84590ada159c21384e301f504c60018494820b14c443840fb88b216f2070c183065902960c188a08143028445040a3892637ea050c6570b923e72049c58d0b7a145c17b856309bd015e298838e80430c4421b868a802f142c0cd400981c20432001c00300120bc40048849002e000c00484c910c21f1c2c28483089a3cfc18a8517099e1db43f7885f08f21b2a00bc017080e002200bc021002e015c2fa8265050e002407d844f089a132405280a30e823cfc26885391d421ce202bc4090011008e19f83528013)) (q (ReplayFast.packedGroup 6 0x1be42cf8575117624941e688d519a640b414090c900ca24842a184370b1a145c07d891a80b3010c00b8205054205dc2c085950e02196c04084510b021654380865b02fa228402c40818b260bcc14f84f50b021654380865b0dfa1724364859f05c20a1481685430102146c26180d285c316042ca87010cb635ac4508a4713010a8610284f5008616042ca86fd0d921bdc2cf859305e605dc15088df0f8a0f7481684c3123a2e72150c4030541050e1898147028608f46a88d7f037601147c642a189ea16042ca86fd0d921bdc2cf8575102a40b42618bbb1b6a2932102c20502ee005c0be8e691ae5081600b81771cd216042cf83cd1a1a2efc201877482ef010c2c9813985e61e4a069c14b1a1e390c720805b1dd502060bb833080b332c44bd4043802e16042ca86f90b3e15d402c80430686020486b891f10a6431a040c5810b2a1c0432d86f70b3e034c04084f508a20a844ee40d38b02165437b8689173603bc21e885e810316042ca87010cb628240be8f0105c2301a021c059002e16042ca86f70d72167c2c982f309ee218c0dd83430086081474a89011bce10c41e380d3010204e40df82a111b10f1e150893e840b165437b86b910c606ec27b859f123210f42708d6e80870d0c2c085950dee1ae443181bb09ee016400b87010cb6164c17983c70086138478e8651086216042ca87010cb61bdc2cf87e1010205f41508846808716042ca86f70d72218c0dd8e9509ee167c7358de7040a010a1e3c3430b02165437b86b910c606ec27b80590b3e164c17983c71d2a0f740df84e11e3a10c43ff8081087a2912040c593010241ba270ce950b261e2c5fe906f088e02060408f2687bb267c30789b4878f0d0c2c085950dee005c3448ba100f62eb217cc5810b2a1c0432d86f70c8a3a54188891305f2379a1a1c40300b10b867478e7281a716042ca87010cb626f445e40438b02165437b86b905c215d42cf847b0c3a0d0c43180430d9e138437a863b07ba2d2c86880d280b3005c2c085950dee1ae437c859f0b260bcc2ba805921ae0f1c389886310aa431a389c1bb1d2a24046f389170876242a1e3c59f123e01944318f33120101662c982f3002e27340ca83c70e2633dc26984ab19fa016470247138b260bcc2c085950dee1ae443181bb1d2a13dc4e687010cb6167c22885810b2a1c0432d86f70c8a39ac4148de6878f164c1798017139a06542c085950dfe1ac437e86c9078e2f1c5dc8cf7205a10ec2368cfd00b338046ff80590f090f1e2c982f30b02165437b86b90b3e13dc43181bb1d2a0f1c7e58d6f0f162ff483787130a263c9c02285bf84aa38ec12b43c78b260bcc00b89cd0b02165437b86b910c607040de86cf09c20b8423d83c70b260bcc35c886303763a5427b859f0aea1acc5c48bb111360f3c1e5889f20a10f1e1ed81bb1d2a16042ca86f50c761bdc2cf8575058e0aa444b861d06860d4c32f8cbf078e16fa523c3111a1927360ca8d6b09a612ac67e8e051bfe38040038f110e2926f6142902f120525e62848f810f89237e3c587c590a20adc74a90790f8a3faa40ac59f0aea26ec2458978802f133400b47c5839e1d923dbc2ab217d04e645c87b71169005e00b881502721f142c085950e02196c84b8b8b11be41c44e64139802e205467b87c51ae604e240ac5810b26005c2ca86f70d120bcc2868815137a3e0452381a3087e111c6984a47a0f2068c84b80e9087e2f6c4338d05129926f600b88150b02164c2ca87010cb60bcc67b881910d20cb240cc50d20f21fac20548158a1a16042ca86f70d12247c09c8f811736212c5d98633887e068a09cc8151032247c4de85810b26165437f86b10c061bd431d853b05e6065467b8bb91ba210ec236839b02722c9415583e317160ffc10380e901de0b244588b9a840f047c05d8ed8827326f474a84c7178634ec0ee8dee802f16042cf859305e613dc66e81391cda410437b81bb0d9e3a543c58de7040e291c524850b002e18cc1b08fc30a2e153c0628f9a94931f840df82a114a9291e48b8f50840f100c2cf84f7027233742c982f30b0241040dd8e950f16379c41789171f4a081c1e5889920a1245e73687010cb61bd431d858120d6220419581f51ad5081e4d081bf145d04e666e84f70b02167c2c982f30b2a1bdc35c86cf10c606ec74a878b1a1a292409c8d130c660d847108d47040d04e62c085950dee1ae4431859305e606ec74a85810b2a1bdc35c88630b3e13dc3c58d0d14921b3c322878d086e291c3d4878301d203d41b08fc30a2e04e428580171fde153a09cc91702722c6a524ca49037e26ea66ec5810b260bcc2ca86f70d72218c0dd906f058e3a5415c8cdd008a3c9c68e80851a4711240d14d1d8a1a025c14c902904a1344e4d981bf1485343621d878c9a0f287c4338a22923b03bc21e804b1a8d0f3627c84f514a1081e58e82031489034e73686f50c761bdc32285810aea0aac0cb883b040e42ac44b80d307990196032891c895f3c3c257448b89f236d2059c0b3106a122c44541398556290c5c2820302724352682c31121251896104862520b215bc6f94cf79cbe35745dc48998ae2226238bc3090e2d1c6618a8718873b0c247ee40c181820e72679c57d1a6915762aa855c8797110c1e54cf18aea444a17fc2ff1ad90ba6174901a99db168c86746cb8b0a) (ReplayFast.packedGroup 6 0x77440b448986ee10ba028c049035615cc028848903a10ffe65483ff1881208e51e8a3a87ff10f41ff481f805e007c07b481999aa1bb240acef30626234a3f8c30d11a51f6e28c85428f9f08fc7ff47c5945e296452a8eb511ad1b4636888628a6f027c29b82e685eb02dc0c542ed85da340417a422d92e631a454d8b19020208b2159c0ab01323a5c159471396a628cc38982268ea72aa450c8fa5044d1cd608089f28d97040458646b5984204045724691931a04044eb460b850206fc0bd46058c9e1a1a2fec20314e512be6788c3b169a2b94615847b0b0e41342f142479a9a0ef42bc85870556091a19ccc1f16962024614422588fe146436541f3824212ba0a4c2c705920124745412183e61cd41768b17044a100c19c84d312e2325c633805915320c4c09080e9038e304a090c17f0876040408e85ff0bfa181430586930d6a05247538ecf024242d4641433983e60bb458b84c312e2325c0bf8c67020232a464f8691023a03a419c8971192e10ec63387410f52320a348c43b0bfe3f7c19c422598ce25c40808c43081603bc03d86910c0a04740b883151e9a08945bf473583e61d4c20183170e6a25c46338b17020232b464b817f08760c543f88b7f06921d042ff8c83023a03a43d4475383e6319c4b88c43062e01ec58b86870c76434419cc31516fd07ce17884070ea61cd4204833109920c54267831903e6205419c896f162a319465187db14250ce639a831903e61f142bc833901d203bc16482cf12d225144888963055206ec1de85a307c90ce618c8735067213cc27d8d1921ae3aec5b990ef18ed0ce60f988250672258c62c877110322dca19cc7cf103e208c4888b551d2e0ce408085390f0920965778aad077a1ff2411c81f12221dd44d6481f8ffa3f7c1de863d1c9e27ba3e7c7cf12d2317c5bc8819861a0cd240acae10ff222446d147fd887a168c186889c8ff32b844f081dd18790896186822519051fc642687930f791f164ad8b03191e27fc3ed8c528f7b13cc7958c108f2b18f472747859b8236f429e8dac8eeb077485d475385e2378415a858b19d6007406d80d505d615cc25b9068895f2f4c2038409032a412c4918b9f01de2ef45d58cb90d221a2430286ab023a3b3c82d83f905de3802224ce110a3212ba1c9c4371851071e3d481c711150e0e5f8843317f5071e41a84490a1e42141c980470006071c041809907063a8a389c437169d18b621b8a588c1f10dc59845cf864a163c21f831d08b203ec07283ab06fe0fdc01781288aa3163c07d451b886e2e5a270c43d1729122e21e84371849114621b89f487ff15446b743dd862233321e6c31119a10f1e2cf878c868713dc5664331887a25f217cc86701d2173a170c5750b2a1bdc23d859f0c3a0aa44a542db9dc6220215ec123032d0a86221879e82ef07340bb423d913620ca11dc18320d5084621b8c6a82ef3e1c074817720b1081e23d859f0d72187443182a9151908165d2888c82ef15bc7b741438b3e122a069c2bd042202061838dcb1cc501660e68624808713dc4964017802e010c47d8d051581010e00b85810b2a1c0432d80431246232c02c907111c5016600b80431246232c2c085950e02196c37b864506220164488819720d60cac091904b050a2544319896e80b3005c021859305e6016449e843d20f203a4291894480b3005c021859305e61d4c2c085950dee1ae415b8e9520f237cc0dd81cd038a03cc4b18059088a08ec7c4878112d101662c982f31d2a06ec00b8043039a258c2ae8923062201644ad90d71a19010e682804280cb012467f4043802e010c59382ab0b02165437a863b00c9010e00b89bf008630742c085950dee293c305859305e60adc74a90791d3603a40908f8b0102034c4bc829f17a2416c1408dac81a7412c5de843b0291020600b80430b02165437b859305e63a540dd86f50c761ae45e287f1093e158c032d05b05b5010e682804280b30bcc40c40438b02165437b8689002e164c17980430f362b3c593805900ca1e4c5e240658b02165437a863b137e0f8c155806517a213ec6868bbd1cea2e3a032c5810b2a208c40f86ff0d62180c29d850d1f02412c5de843b1ba211b41ff839b171e081c07488b10591010e00b85810b2a1bdc344804300b32e7c03d8baa8087005c2c085950dee164c1798e95039a2f140e581c5037641e415b88250d7203cc0218bd11f521e045e540438a1a1faa00bc59f002e010c47588b70b361bdc380862d0cb60164468830f09f209fc7808eb30f1a23dc3fe814711da08f40dd80b280b3005c02188eb0b361c0432d86f9116e167c2ba805911fa13d41428311218e3434199843711ea05c47a688f280b3005c02188eb0b260bcc18880590f2623da02cc50d0b3e13dc3c68d0d0ffa3e0447a40439a0a010c00b859f1436334427c8d0d15761e3420187f88087341400b859f0b260bcc2ba87bd00862b0c2cd84f50dee1ae402c8e95058e333454e878d0e9a2acc55c83cb11321fe202cc1bb039a218c55e4043802e14340218e731565010e00b859305e61e4c55e84f70b3e2aec68688191999005e2cf859305e616042ca87010cb6005c021805902ee0a7c032808109ea0c446868651118a32c445e40818b021654380865b0dee18b446688e50f2a09fc7808ef90286129417c40658b02165437e85c90d92))))) (q (q (q (ReplayFast.packedGroup 6 0x1ea444d8ff30ee5344622c843f21b60fda115c12304550cbe0c1832e99fb16842d18908912b225427b8d6099f710f46214b95969a2b945d18a73188a17f45ca495b97022a6c64c8fc119511ebe4be87af0f95227644e895a976b207c00e8bb499d739ec67887591e722d345728ba30bfa22ca66ecc6318fe20246494cd398f631744048c8c99a310f45a648af92fa329c6348b81188a328458c8ccd077a22ba666cb81163242c464246498556048c324495197aa25cc0be8950924f40dc376486d924e21b2361c75909fa15e437886c3004a318c5ac90a118cd1a5e34b8a5299932f4c5bf8c8318863c344b84cbf8f16310229cc78b0a7205f43814927924e03bc5d1442d885a0dfc80c80a91efe10a260ec529183932e6592818316cd32b662e8c3b1a9a3232651c2ab07c921d65e48c9f16ee2c3443a8a8e98d716842d18b20979713bc27485351f59257e3c3874f0f0522ce1888d450de11c0e56087028547024404e82a3013d22be155864d0b4921b65d78f87174521262bc8be28d2f28ac5e58a88884f300456a8bed0d2e2fda1eac5a31e0d05d60ba815d9e9a116421f872707aa0fdc213884902b920ae2b3885a8f6b300459e8ad50e2e2fb2365c6cb18b9117622e83268eb3168c2cf8b7e801f05f400745399e0e257a26dc91512e6239c47f892710da25c204fc09d013e1d6441587b5115e22cc29c84da978b2f145e44c419ac631043814c53991a31ec62e89670d2e2c32623cb8112e62f5458c8c690e2e32625e2cbc51919059e0b3812c84db3a94136832700623942620c17d11cd2e0e27e8c14969f2e2c5a78b82983f14cc274487d90fa011484c4c1d9e5a16f2135c26b1ae233ec08b8d92980f18b43c64bf19d4a1e92525cfd1208221da3e1c78d0f8621dc5258382979b165437b86b920823e246054b2781b610fc593457d8afe15f45f44bc79eb616525dac4971c0d2e6e28085290146153c2b3907f10b521767c3885c971b37ec1be80a9199527364e687728ab711842ad4033826200cc2b980311d192d7e32786f0806704c4019874f09d213bc29a82188a37146c2cd4a8388f212c2525c57d2081229621e8b9a8a371e2c525851b14d222941c9c43d072529a621e843714d129462cd878b0aea24f44228a4b8df21bb42d085a312ca2c844528a3494730c9422c8551087e0c8c7ab80e48f3b428c02b455598461e743c58a390aaa16546b786f714962944541823b171928e63c5859b0f1a1bdc5258a5114711e762d085a3014a1e745af4b7595ee20245754a39947213f45ba40a58b4616844b28a35164202945ad4a83991613f45414bad8b42168c5984b8d944e13f458547498f9a15d42d18e2b15862ed45e68bad05560f143a448278b46209a051c529014616f22fbc2ab08f217da5a7cb8d170e11e45f84a5189f6404c5288a3f20d628a22aac57d0b022c242aa857d0b0238ac588418188b210fc52e81808fff1ffc2ca8d6f0dee157c34483e1170529460c18b4e9497292c27e84ff178d292e52884fb14952fc62ba83bf0cd92f2e52088e70e2e29e25e2c967161a2ddc38b8c5c977f13fc52d4bbd9d72304a521c4ff14852eae189831114a52e967f580a71cc52e7e5248926814f029c10d8dca91433d541c1400f91420a0c0074641861e19025ceced501ed0cd664f8ca112ce30ec62e8bc909ea0c4419a4b979942358c5e44b958506359258ac967187631ec5bb8f0d179128ce51989729247248c54d84fb151d2b0658a8ac0969f13fc27d8a86964f3b5480c842c962b0c2c1878b2a95c331140128c68958329041848a528bfb310c2fe8b4c948b29145608ca086e7124c6648372959f2f6c27f8a54958313ec60a4a8d9ece0942531c43d086e30aa28dc43d0a351e666908798904b141479b882509d1297621f8eac949b0c4462349398aee15e449c4a4982fe05f45e04a4782660e32522c4fb181128ce58c810118d1182659e8ad517ee18245c94979856e16446648978943715dc7384a198622334a44ec8631f5232923e5cf991139122682a82e086d717d41b5838a88bf17d4403845f091113c67588a8b122e31bc82087ca86f3124c01885f509e214cc1bc902a89e30c542fa8ea509e127361bd878289e314cc1bc84f0937b1f344c38595128a1bdc2d385a10b4610145ae498792ca24024bec5a10b462d924bcc56f06e616424b7c5a10b462d724b2c5a10b462d8a4adcca9204e328249fc93f122d25466228973190a3ad45c049458b2a35bc37b86b91289252e6228b19190a43a45c0437386e63cda4a2c86b1f522032278c49309e124fe3ef9041066124f649e84fd09f6297249ecc0709fe298a491c4fd09fe328248fcc6912e62c645c08c990e82321248ec4fd09fe259248dc80f10b228f4708880c849f093c12b85071fc5237e43888de8c93146432442ff8a0e0bfa48cc9911326263445b90ef130d245e4658d6e9203440442c8d6e91d713dc27a8a0891c7379420848df930234344c242e585ca039a46ccad511172fb4080888a919728f4820886a8e6b233c39a899c91630fbc7bc489f8502048c688488d87162b52445cb3d14ca2fdc42ac2030246362a429c2031ec9211e30b8ef090673fb44738a8114562904544874114f10bfe19e8ded05fe093a414ccff09d909a60638268904b09bc10c44ed89d613b403a8130902f) (q (ReplayFast.packedGroup 6 0x2872215c57501d20e0c3c183610b361bdc36788730f1a44044018877024a2fa459b892f17f622ac23390d487073ac43c687c70c5a183c43b8853070503ee0148cb105e6100c5f884cd103e0c6c7bf80fb07ef25140908c1517c629943248b3d04060fdc346807b17d90fde366900b181d03ee22c843f085a0fdc2158569075603ea5f8c01d103e32c428187fb17e1323600b87591cf632344594bad99e2005c3ac8ceb09f23ce443a8bad188b334c529429d853a2bf24adcd0317022c6462282ab0af2256a681cd0314a62f3c5958d3717a5340e79c829f050a33044544a2f850a330a3cbc79709fa28746798a2e93a734844e945eb8bd6285a669cac5179e2ebc59582ab0b0a11e47ae8d42991b09fc64681831a063dd45bd4c8d96de323464b48b38f16294c7838a88836707c400681b310b50d7e294848711060d7c669439d960e324c1ce8b6e89f3005c4088a151386261479c84f91165334e7d69087043114262848800999709fc51f4cb5802e2b145e78bd5205a2f4a454c0170eb232743818b0f11510f565c18cb5188a2e0464c857907a932d65c182851802060c1998be30ca615e41a48b3c9253270c4948a16994711e43ab4bad802e3fb43c58a8717ae06fc8138bac991b324c0cd8c8c8563060c158450b8a1614a42a7907d1dc211841338cca8fab1e2c61480171d6239ec5c98fed18122a1c2bb8c0113aa16c432d87d49853140429480a30ace216c13684e8984f2d945ac8b6f089e438a5d6cbad16fd2f5e4fc8a0313e6113c5eb4bad975a2c5a5f2cbad16fd2f5e4fc89e5133a43a44d84721950e2cf456a8bad0e4232d46074bad990621e46524a87925a2612459ca1513ca26744d882030af222ca53cc97d176e2f244e18a53158a2f3c5d78b2b17aa0f142bb81bf1945288e5d68d6e929732144a59007193124b65158a95148221e45404929940627944c289b1220615e427e8d028e7b41c454345eb942a28444c289b1220617aa102c97d176e2e8c5d78b2b178208142bc873c920330ac5728c3f13ca2d3443cc123073900a601482c89053426c41440e785023e7a014c02901ce0bcc3d4840b0e3b116438e441b883616f23ddc50909631fec205412d98222f642ba87cd0b2a1bdc37e86f90d121b2443c88191ade24044068a3d10e2146423f84b103ba1eec14088d100f6288204dc4a70ff500a6038806f0122026c014819105e61362073c2cd01ce04b449484cd125a102a4b8c68716ee1a6466946598cb2255248fcc97123e25c2143c1bb050e13c2496d09b025e043c84b828720f624d446c8c129253133420581bb212e211414387cd0b2a1bdc35c86891252288c425893110c624b2511cbdf10c62f6a494c9290b2a1bdc34486b914f203bc5114a79984e218c6124a2397ae3e1c5f2412d81ce04b42054339867230ca096c4d301ce0b241798329059a34ec0dd8cb118521c144a281f3182a0c6c09688e794f219264b6891511fe255432488e68cb319646154945908a1f3460885950dee1a244a2893314aa212c5f049458f9a165437e85c90d921bdc3448eb1104634946b78cd5101a40b428c894511a2212c5114c2999620b340e488d70a6a3eb43d28f210e9f16dc3a74a7997c619646148a2b152a290453c898503ba04040918d889853275442582810d1a18846078e5d15a919664fc8afd18fe313c0ee81010cb12e0e5c18a6494ab313403d8c28928b150c1408d2491af3a94441482b9056235c27e8932905720ac52c8a67219a2952415c4fd17ea16645f040e7859a06ec201882b01ce3fa426684f1980a228427889351812300469f891f128a1adc43149458c76251457e8c7f16ca313c1558585217d25163498ad51d4e2fb248fcb7f18ce2c5c3a08c8289e3301475887cd1196203a073c82b05920bcc20182cd03761ef407390b309e242947f68833123e048469e902712ce31ec5bb8c5d0e822c32278ceb10f9a165427886f7128a1ae46378863042310ec10840e790560b2417987bd08060b340dd80e7114226f44508eb1214a0484135cc0908f6286a073c2c905e620ac38287bd08060b340dd80030862350444f8833123e048449a8d3d01ce0a0469f40e78392073c25180e704d5350618d812c84d707240e784a309c617e41a68381200a3a5c1354d3f93f227cc4ce8741136134f65018c9316de34de14085ea913f3ac43e689010f9a165437e86c91d6234944078823101a1eec816851905022344699817f1a5520ae16682c905e63474385889f1056028a44fc89f09a534d650d8c0891433f6c4508fd08e370aac38d49bd927a26f244fc2cd05920bcc68e8657090e220c2db857284d3247c4198269113e2b5459e893517da1d045fb489f940631545b7889f18e534ce2ca86ff0d623e7c69282811a5611ac52c844f14ad34ae7798a369a4b21c440785a10b46269a52dcd2509fa296c46b4d2597fe2fd47308bea94b713f452b8a1d14b628bc3a08a589a4313f44bd4d1d86323eb2001c1c9039e000a143c0a31736159c143486d802e2e5464e857910d932fe6508a8f12ce2f24141826a95831d6458c8c691952311466682ab077a161c23d8f0891131634444886d94c61d6456087090d1e21b43ac8a63197e2542293c311061a2caa22ec5310a4e015c107845c8c13182449a4d1188b6163468847b597261ed449a4d13879e) (ReplayFast.packedGroup 6 0x6dc67f81d1035a216c60282a7214a1d6467887090dde1a3c35e8cad1f12303a153c7cd180a2f6402541b78f3e1eec225405181f606cc1638029009200cc266878902ba34740e881ad10b61e1c143403381f6014401987ee8097012c49f4033854e014401480fb03660b1c0ae80e90f82347401981b7184642942a68c9d1d621f2c5708a73187e10b462141b78f9a15d47588c230b2a1bdc37e86f90d121b240db8d6f103221644068a3d10ce3e1c22441b794fe219c53840338f820b1c0248487006606dc83242a789a601440ae8bd9036603ec01482c7009203a415390a50a720bb42a687591706157c63380251885157e3ac8b8315c2299421686c3187d153650b89850d86279229ccb83214a112c2da850313aa0e0c3d78c4287072e0c2b442a780a205745ec802901f606cc163804901d21f34153840d05da30442ca86fd0d920e0c42c8cd5101a28f42e5844988fe11221c1cd6f0097168c2cf804b16910bb616381c90032121c34a8ea5036d0a9e028815d089616d427985030541014602890b309a5014626982ed0366057407d82b300520b1c68e8f1501e6211c02480190392128c02881b70c1e0a9c1c089351826222c44642fb856617d2176c0fb02ba00a4163804903760bb40e881ad10a60f3c22083d70b72201c21442ed8366057407d82c71a3a00a40798049003207242fc84a30ae606dc3de82a1054f129c40042a1870616bc44f41b78b6e220a0d9c15d01f600a407482fb054e0a8467882ed03663ce41978539036e0d7c27c4539854e0a8401480e901f6057417d82ed03661ed21afcc8d10e90cbe6788bc913862cac5d185a3188906ce3c58017036e2f640d987cd0b2a1bdc344885f148610140dd85aa8367005c5ec81b30a521f343c5832f0bde209c6638cbd198a12b40258b46865f2b3c2ca86f70d123e1c52b84ff17cd0bb626982a1854e0bec0ae80fb005203a4176835f048e0a841974247802e1d645e08ac5179e2ebc5958ba3048e2f4a197c0171ff63ce427c878b07aa09fc19743d5802e1d64539857911650cbe3ac832f0af23a0a197cc35169a2b942fe832e85db03a417683d5201e327427c8509179e294c5ea842d17a5142679c8b950af222a21eac0e905da3ce43c58b8307aa2f045d78b2b174615e46c38d4c87ab03a417689291e721e2c1ea42ed802e403c3e6878b17b20bb42848d6f0b46012c58e4509853e14246b785a3198628bc66545098b2a35bc37b85a30abe1a241f089a285db1f344e9879717221e5c2ca86f50e0218ec32d82ed1e02060c39e42a785f6057407d80290a720a9c7f487b4866706546b587351b290a9e01480fb02ba0bec29c8509088203d43c580170f9a06dc2948501054e20a4226854f04ee15341998b890b5735bc2d18cbb133e2c940df8a2c86671f343c585950dee1bd438086b90c76196c1998d6b19ee1e446a181830f6d15362d5854d14862ee467b8ef7175115363c585950e02196c1998cf703062efa29cc4d301670a7c44d80f30a9a005c3ac8c9d188e1a5c29c83cb09c602ca29ccb931fb614e41418cc08a9b226c4e681c921590bee0ae82fb0a9a1c0c3e387d48e07133417d46cd802e2c5c5f28bd28a9b0bec0148fe901d230a42a640338a1e3dcc1b9803309c63fd217dc2fb02ba102a17dc4d3216600a41f780e905f61532325c5ab14b505760ae80fb08061fba0aec0fb00520b1c02484030eca03dc0ae80db1c950576014815d01f60b1c0e484031962207c32584cd07ed192e243850311ae2f2c40987a48c132754304892d14a518264be89d5053e2e0c5c9827f1aa2377466081350e0509b613685950dea18ec17687971ade28bc63542ed947e2a4c7278a2884db0d843c585950dee1a6c13688830a2e0bb46b780e712c90bb63cb8bf517c2192c59d415d996200a417680e902ba153600b860885db140c3fd8503090e03ec01482c717963e0440f826d0f4903ee01480fb0e3a1b34176840a866f2f646028871102217ba176c2f305da22c41568cf501121e0c400878706ee0cdc2a687248f6f23745428a77144a1edc51b455d8b2a1bdc35c81bf1a86232c2ae88631a1a323a46fc7710f191cae2ca86f70d9e3014438881111be26f468689ff0e5626a267ac50119d7200420548b19162334e7f4840a98a7314c63d812316ed22ae45588ce975b3ac4611886b10ba30643f390489163102c5d688b117f720cc60489d5037e13c24e5cc0513952eb63e682f304e20b141f785b51ef213cc2788eb1139628c40df862d17592fc66958a6108d52eb6279854d066e33d4530cd6f1a5605fc40a4a319d6221ac4de49cb9d6221c468689ca937b3f443c648ab9fda34fc50148a190d608443c64853927a22844de47c78a162eb238ec0fb005203a417986cd212e1c74201801d108a2e6c5da857b0f8e27546048be310a61a3435e842b14c9214e7c38bec8f8f211467885950dee1ae434487c710a622ac5308d0708f629645338867215628c2455c1bf1a86218c605485390ba2f6a3e3c845138e3e1c4e246cd81f6134a324c437087a2762215cd43181d03ee07d842b0815183e18d8f7e885700a416282f301f642cc26690ad0f7a10ac09089d50ad33054233cc0f14ca10b614085190a861b7c37086cf0d8e42848168ab088571f342158859101a28f443885950a321bf407386c9205a))) (q (ReplayFast.packedGroup 6 0x1c0432d821e845b2c8410fc31101c1081e3e685750b2a1bdc37a86450c76081c10f82bd17762e9c23c88ac843f393c63642079f4a2d6c59185a1062238ac5b68fe91665071e0a68189134e3e944cf8769134906260e384330b46165437a87010c76196c1038309107641ac440832b1c56067c0c4828a840f1e847b089b6838f08ec4dc414d8aea27d44d489e913fa3b342d083c50bed03ee3e6802900b2141c7c080fb1f1e06cc5fc85950dee1a6c0a68b75155106ce294888e829b15d42cd86f70dea1a6c3498bf9029a2fbc4048c5b0ce61d320a6cb5d16a63a9c486410f842227dc4d589eb132a27ec3a088c681f71f34434808301f6043c1558b25197235ca07dc211157a03ec57f410f90d2043c096c5950dea18ec16c81dd1b762f0a087cc8719e62d9a07dcaf70ed22baa041c9f7135627ac0a689fa80a301445798583162501462c2858718c500ce0a68c88805300a40288019010600cc02580fb081502ce05988c681f715ac7f4889914de0bec1e58097012a04b2025c70b081500ce041840b00520ae402581b3043e00cc07d8051003215c42b58d5f05763f3c2208801021e104428a82c101121e1c22f829b0f72261439a8d2c809703ec041804b00662fea07dc083005215c42b58d5f006601443e680fb0366071c5ec8c050f9a15d419b85950dee1bd431d82070aba1ecc3db8d0d19aa28f43918a56840f21ac46f41c780320aec2b585711f9e110440084111b521454160878706c20ddc2fa829b0f721caa0d9c08300a200640198029081606b615c856b1f9e11044e6841081f700a415480330106012c07d8c230f9a15d40d689ca81f700cc041804b00a2272c01482a90f9a06cc0e3862d0ad603ec18c831b025a3ac46028575050e13c42ca82cf0dee1bd437f80e90c76180c35887b71a1a29845f88823102a418c08f820707ea07dc16c8a20838f30143e6855c83673ac4602886b042235ba096c2b30ab503ee01483db00963ac40198c050f9a020c2b582a90ae20b044e583f10862165437b86f50dfe13c4367863b0d6228c42ae81c10f6e34344118fa314c22fc4406847b08da113470e85bd0a2e13742098760810700cc041909709a5020e0288019005215ac041829301f5020e0148a5f010627540198571080615ac6af82bb0582043c49a865914ca302421586bf0d1e212c5f140838052297c01980830f9a100c67882a9108a04b40d6ceb10b2a1bdc37a86b90d1206b40d98a5914ce171c23d8a90836706fc6a18863126231f44258c3c835b3ac45ed815d90ba05741df85c71096258c23f896082bb03bc4a6412d8f9a22f42ca86f70d12271442589c88167277442589f681071f34014840314be00cc1548265127a33c442280830166288c2ca85a719aa203437b84791eaa18740df83bf077a29d2059c93d10d625bc6b74083908a24f44388a2280a300cc014857100a2020c00b812d02ba110c1e59089113213e46788f39016505760198051025a134c7f487c6825b014484b80fb8066134a041c0510f1600cc01482b90ade09941b9882500ea0dd41b788991d4a0b7c67885170106308c2aa897d124629e44578641150d020e40e805180a2012c04140b386be0cba041c0170f690146019802914be012c00b8c091726275454386cd04fe06fc0bd8b3c809700a4019826509a500ce01482bb0ad600cc00c84cd0096073c27183190636014465887c112f2156c04c808306d5014607d80b300a2012c01482c3099a04b4059840a825b3f6c3d4891f0706275207dc029099a012c1618051016604b460887a9054102ce05980510052297c01984cd182a15c4201804b0ad643fc17482c30376357c4738120816700a42018a5f00a213344a2405180963cbc01482bf058600cc00c8cdb21fe0ba415d84e3099a15bc2818bcb06f2220c2da836106f6145c2dd843100a202cc13484d881671f3405989870b2a1bf42e4854304ee0cf40b88d3281673d7c32540519e5e063c26c404b8096102c025802900660ae400c856f0952143c27990ad043e13342b882a911c63c5416080890ee60d341b0805113aa0484233822c80a321cc48d9101100621dc7088be91fb20404497404b805242b401984cd14be100c2b784a90a1e0fda019c0290066012c0dd82bf0586073c6588051002e071c26680fa80a33dcc4bc404b8a1e3dda019c029006601440dd82bf0166133400b804b01f7256c2f540b3805215bc281805105762f2c7b984e306f604bc0198f2f05860afc0ca84d880a300cc01490ad099a014427c8017016603a4284824681670bcc16740518ade420c025c04b0f520b04059404b802e27541c186cc806700a415d8a5f00660b0c02580171086138c02884cd10d901462229084809700cc7978029057e0aec52f812f0ade09942818bcb1f0216d421886090862012c69287cd053e1e2c136404b8f9a0a7c3c5826d13a500ce0148a5f215a005c4ea8721172500a601480e901f605740d982c70376012401980511fd23ca415684311a3a1334678909b0f1207441ec81ad0356216c2bd8eb10096429473d82a705da10b623d8e7085db319c58b8c97188632945bf8c83077a328a153c971195906de5018a11133a26c44f989e5142a27e423f83bd0ead012e02587e70b2a1bdc3448bad10ce29f2028c03301f600a4163804903760574074805117b2) (q (ReplayFast.packedGroup 6 0x2dfa0c4ca03040e26c2010c0290576068c22084310a1a3e047f4810300a203843ac80590a4e03ec17486cd1d7206242bb802108f60aa418c822d15e63aa457e431996f62ac45ac8b65078a1eaa0c4c18916ed0ba64d8820714150b6e2bb88950d661bb431e86530d8a1aec65a82db113908963ac8b7b16fe439c0f8cb8116be40b2087c10f16ed07a60f88d3b19d1043e64f8ca11936089458641038052016407080170f9a3e3c20182bb0346143484f82970862223c28b8103021e07a41748acb05da0bee3ae888485db23ec57c8aef02fe1062174c5750b2a1bdc37e86c90eba432c3c7874d18f90b7e23d8887090507a63e68acd0b2a1bdc37e869b0d922fe416f84d703d2300a16fcc59101231da087c10f0b2a1bf43ae89d082070af416f8aa7154623a40818aa485bf2ccc73686fd0dea1d743498b6116aa3a9c48842bf9352269445c8103134d0af65b38b53121a040c5ae42bb80520a9e02c84d28527168c124c30d101d06ce02882ab13aa30046078293172505362ba8595138e273c37b83bd206503b62ca86f70d1227ac03d88c681c300a407085070962038401481b3049205340768c5319e206940e38f83184625f418682a70c7a1b1415d8af315fa2c1c58c880909f639fa15dc30d00a225f415582bb057a0afc63190f118d10afe4be8051061a0aac15d81231012113c35085e30c32126c38442bd8556280c6498c5503ba11e425982dd07f2178a15dcc7f21e23212153c0510d36337423c90ab15e62bf44048b06838f01447c18c3f186a2b946108ca3185506964be8cf118462d945ac8b7716de2d345c0844f09f604f43d7838d026618aa076c02901c206cc124814d038e03b43e68c230b2a1bdc0d287cd0b2a1bdc34d86890b4615d41868e2b20aa0f7c15390ab160a2bec4048af0854f11e424d843919210696611869b1fbe0ce2076c4d50446020e3e685751846165404186f70dea1a2434d863b04da21743448e9d07be010434d80ed034a082e5ba8afe834b0aac1f1889705560c34344864507be42ac1a283550cca18a4153812305fa069410542a798ea21bc240426d985a30944048c18849306cc07080290a0e068c294844b049209b42a78291183a159c42d823f20a1071e0d980e10f9a00a40a6829b1846165437b86ff0d121a6c35882a105660f8407781c719fa0a9a0e3cb6316da2d5c0e38418854f0acc1538e2a85670efc83342a78b2a1bfc35887a3219a050448589091c92241a150cc2316822cfc5a58b430b42434c27d90488537308c5a28b6716ba2d4c1de88211c7e1e8c0e3c1331ec106ce070881d038e06cc6788b3d04d20a2e56a82ab00a23e0c4be893505162fdc6078dcf10950a2e0288c3f1842279435a85a503ba173416e426980a230ec5058c9b18ba2c344b381dd055601ec36586870c760b72123cb93161e275211dc901174506ce0e3802903661f340e380290a0e16d4218881d0476168c123826d05420a6c13442478476168c3e681c70052141c2da8431103a091c14582a187ba2b346b784fb15a50a2e123823b038e00a428385b50862207414d828a848f00a4070824685370aac2d187cd0b2a2ff437a8e2b1ade18ec6068eb721bd0a2e11d81c7103a09a63e685950dee19145c582bd17dd08ee0e380290a0e16d4218881d04d209b411d8b3484db15bc2b58c1d041e216a134c1c70052141c2da8431103a038459a823b048f14a440e85070a9e0a4460e856710b613a411f8b8d103e0b3211dcb310b422ff413641c7805205360e690ac81c300a402c81b3038e0ae4070889b139a1ea2070c1c7055200a402c85071f0203844be80510a4e03ec0a681890aee08b45798afd16260f1440484791d5508b60288fed0536048c11682b3175d08b609183c5089e3662103c051133a0a9c4fc418998f6282c64d8b0d10f22f220a6c52700a22dec4d88ab105262caa07dc28b16dd038601485071f02135411180fb029a081c0c4822d01c106263e68189048d081e070822d133e269c20b89a4829b1f340a6820707ba08ea0a6c7cd029a264a0e3c0290a0e200401480590a0e3e040e38c53004206ce0d984d2804315dc4be802904d20a2c1508af315fa2b141e2844f0246008427d8ad51a462c62150c0510a4e0a2c14d857702460acc5e782a1175d0ace0c18642854f15dc50889f3054311e43a8429b855631fc5db89f9052707740c18ebe85172f046398a0302460e72134cb7b13622ac45958b6f03ba060c1798195058e34ec6f741c78052141c07d81c70b6a06cc134421f95ea2a9c10f8b0484d310c47c787cd1f0209a42ca86f70dfe1a6c358828705161a6c7ef880917d50a2e7ef8bf4850f2cc42d0826d21a62cba136ce2b167509a621887cd04ca10c43e685950dee1ae413485a1061a38ac5ff42699bb606ec1f782cc84cb2d6c638830d0b4635a210fc5a1061a38aa0e3c7cd0a0e3e0411181c707ba08ec070c7cd0b2a1bdc380869b0cb6038410f8ab710122a72070c3dd01c22ae2123c7cd132226244c784330306113c71f423b95ea168421b8d6f09f62b2c6918b04838f1f3426a81c7045b1f3410385950dee1a6c1168247047610cc18688090e923fa45c2424784762ec418687491fd22e1a116c7cd040e1654380865b0dfe1ac437b869b1f4a08b42d08247163e434c7158b291fd22c6a123c7cd0b2a) (ReplayFast.packedGroup 6 0x6fc38988d31a563a9c51a40ed95161dc445040e190021ea43c1851501ea0dc42c88d1281670084201802909862a2c2ba858d10e2204407085170b7a113405980ed13263fe445b40ed8aea16046f382ab0b2a1bdc32282f701da080c21d898081db260c6da89fe81c30084201802909862a2c438881101c203b44ba89991336264c21d822681db00842018029002e00642618a8b10e2204407085750b02379c2ca87f70dee1b3c07680fb02070f2c44c8d1281f731bc228847b09be10cc101897e81db25dc4d48143135903864fd873113d500a601084030b1a1234298875f0052020c2de831b01c211841d48d491c2503860d683d6816726a46e888b88107008403bc58d00a314c4246879d097900a62818556804300a4070802101f601dc0d1850d052e10c4266888f0a2e020c678875902060534059826900a20ab448f81c70eba0ba4346812480a3014456a8cf1055603b416f8c0e81db310c6338ca5077a03b20a6c05119e206240db4103810601440708759004200a407d8077099a33c414b888f0a2e143473a86331f062754059826917c6040c3ae847b0d1a1a14155812595e601ec47f410386da329415580ed83ba11e47a740b3840e2dda041c0fb005201dc0d18297111e145c26684310a1a008407087cd024a02cc07685950dee1bf434d8103055a020c0a6875d041505361768b0281071f342ca86f50c761bf436486f70d361a242d1857504460aac041875d02ba09b2041c2ab0f9a065c04190cb18be01ec4b441038f9a165437e810315a22b1c1a1875d0b462bfc18684388207168c3e682ab0b2a1bdc37e86890d92040c3ae830d029a43b44b0807b18ad05366168fc91a19040e3e685950dea18ec37e86c90dee1a240cb81b318b201ec4b140ed8f9a068c14b888f0a2e1334218850d01da053408182ad057a0acc170414d899a0a5c2868b4515422d1c16f8517111d03b65b98b79155a165437e86c9111e145c86540b3824a03843e68575005203ec03b81a3099a10c414b850d004220440bb817303e2089407682ad021e223c28b80b305562462076c7cd01da262c155814c844b277418684f7101d07c6408857521ba268c4d489a5087204f44d082ad134d05de40887cd0aea278450389ad141a27bc4cc8479077a0aac336412581c21f340148077034610c407d82970a1a008473a86331d62223c2668517024a05dc0f8822505f62b32112c5750556165437b86fd0dea0894344875d02b9089637e86f50eba18ec7278c3683e31f342ba836d0556165437b86fd0dea1a24364863b032e05740d9d0cb181505de3e689d1138a043c0b981770556262a0bbc575016505ce23d847f140902ce2e386850d0e1d7405941258f9a2684081ca9f0b2a1bf43648b390eba43b45b8407782ee05cc070810301f600840148e75063604840d9807719e209a41458459087e03941b08ad5182a303c092847d205901de0d987590a22073442887fb211a3e0c424807717c6014411281f115a908964b68c7f061a08aa0f8c2ab03ba11fc7a790ab0a3218f451982dc83672dec5588b59169a2e0448a902d0c0a01ea0b9c02102e6102a0bbc021081505ce081802101c200a473a81730fc621045ee8225220905ce0708021020600a473a817302ee3464149417780520384010810302e639d43e68511039a1fec0d981f1045a165437b868902ee0be4573422d839a14442ca86f70dfa1a24364817705f231248168c4c844b39b47ad902c83e31f348708ef28367073428887cd06da165415586f70dea1a2431d819705f205dc62541978ff2224416e41739cea1f340b987e3032e21020b9c7cd167205cc0cb8aa311d20ef486641978b2a1bf43648b37205a2cea0b9cbc716962a848168b468207008407081031362279421e830d02e5040e0708021005215d43e681970b2a1bdc37f869b0d6206cc2898e891d7610c40f88103044a23ac1a44225940e3f7c50941038a261f342ca86f70aea073448c84a9055611dc081810f215507c640889af135226b44d289a709ea434c82441b397b226843e689d11aea3bca0cbc0291cea038401089d11aea1f8440882491341043e1df9052820727844ec89df13ae0f1470e40fb8042038401480170206043c07d8ae515e62ac45838ac5032e3b0414e4197802e2b5207dc02901c20084081810f032e005c3ac852703663b0411d80fb0d9a07c462984f7045a15e42938c27165507c626681028367005c29381b31679065e00b852717ae062676089d4821f005c0288e750c6608ec7c18579021e2b5459e8c0f172621e45fb410f802e1d6450a8a11133a26c44e189f908fe0aac09185650c9a065a081c0e1002e01443ac8527004200a40818f3902e604e46788895021e1acc36286df196a06245898b1716320a143ed4189802e3ce43ac852705b62dfc5a68b810af213d4112417380a21d6450a8a11133a26c44f989e5142e11fc15583bd0af21f42081c02101c200a473a810314be116421f82f3058e0b240e58b9c8207005c84790fd00a21d64293823b1f0615e408186cd181e2b5429381730556149c0ee847f1e9e1b4c28c8647199905ce0f88b7a8207005c50a8a11133a05cc4d8402181c200a402c81030576068c2868fe91f0210c42208021052e223c629851703122b54174c207123e0b7c3ae869f19b9081e5bd8ab105be)))) (q (q (ReplayFast.packedGroup 6 0x64006803300ee04847c18029098633c46298125112a03b423d8141190a2c646348c990b0e1d5a0a0cf83024a03b423d897d1fda16340a0851302ee1bbc0ff85170b7a11346764177989e2bf41558f2481db319c64180ed192d05067c18bf717da03b460041258a0e3d2c02b83a906361182014c021001a00cc03b81211f0625f47f6894b098633c462984fb040a2c3c01441218986069203bc00d003200cc03b8f8f17ee24d4091842681272f4c5878a1480ef003400c8f8f167900ce00c80211cea050c01986a700ee3442019c00d003239d40198051861a2cf2019c0210032050c73a8403001a130c678908f167a00cc0288093024102e615580b8812739d44ea8be317ee20fc04989348173304c23d8e7d0b0e2fb2028d0fd0eb2423c1238ac08067008400c8e7509863024006c0210032130c00680331d82346405c805102ee05042c08125061a2f645978b2d0b2a1bd437b85a70aea1c8c59c417797b205dc1e38ad082ef16044398d6e82bb106c2da40338042130c05c8051001a308c019882d02ba06241868176831300cc0ae882d1d62308c0bb85951ade1bdc27b869b192a32044048c6482ef2d2c2448b7c82bb1d9c64540339d6200cc0ae8eb1184615d40bb821f061a16b45508aa5027a2a8a0bbc5810b2a1bdc37f86890d361ac4186858118460a8415983e105c203bc488415d8b5a308c2ba815d15fe2bdc56e813d15d505762c0830d053500ce611803309f628ea019c8df09ea31dc62c803316e50036010858d001a006205cc019004202e40ae86a700ed057600c8e7500a2211400c8e750042050c261805102ba05dc1868e75165e15fc2ca86f70dea15fc758857516721c8c5964177861a2d14554890d1d3a03bc7ea415d9d6234643c641439cea163424685070a62015c7a5842105cd02e622e801680a300640108059080600c400b8f8f00a2020c0dd80b91006160452540b9806206ec42680b9037600c47c78125061a050c5568fa71545050e2c09041167104961868b34817302e441687be8173382c46f40839002226c1e78f8f0b1a1ea44af878705820bfc14a845e80a300c400b884d1f1e100c2ba80510862200c7e88c6f1f4a1604736847b0dee39e485581bb077608f410485b51f1e16341e880f50c1a1d14160859105fe0d3414a85370701014651d8051105a165437b86ff0d361ac40418125061a2db2041c2bd1916316c4048c7880a328ec0288083028239b405c86f70dfe1a6c3588125061a2d420a0c30d153d02e62bf85950dfe1ac437b869b017204961868286817315fc2ca86f50d2618ec37e85c90172099408083c5080211341c785170a86434416b8b6b03ea4102041c30d0579014618682be80631634006c48d0a0e14c4275800d0979006601084c7003100b679c8c3b18ba259c07780248053280c4f980ed13f1006600c8029081500660108051005a3b5c00c80290e0a01dc0b3803101060494090801900ee33c47c18a63193a42940ae838f089a05040a1847b02e625244aa891511fe161c2f1417381de0f8434686bd10c606fc3d88a81012629020aec45b0e3242942dd872d181224d45f18b3d107e024c5fb4143895e30820a0cc3b161a31744328966824b261450a89b10e6a21544fc40838042014400c80770062059c382802d1dae32c409088d9126901de7a6818f067500c6010802d0052049403b838f089a00c43248947091629a47dc82ab1fb2411c21e8890806300b45458eb1005200c44358cd510e228f404185750ab215fc2c0903f0d4a2a8a041c5750b2a411437b86f50d121c8c53a884b11b500c6016803080ef00b40928a8b00a2008422d80290a2e01dc018886b19aa21c451e8859206a16ec38c872d14ae1f1450e81410a4501de324894714d20e4c2c080e680632a2c51d402d80520084205853100ae123422d8459005a00c47ca8e1280a300842638029004201dc028808309f2050c2848bd4828713e464e87591e721e2c1ea8b950a120a042bc8ac516562ebc5e985b10556080c1de86310c9a0bf411c813b0ff903b62278cec805b12342c68fa11d4a085467c802d07b101462c68051002d02963c5878d0f4e196c0524077805201dc01040b38eb20a046b180b281c32a6c5c08ca917aa3214101812304fe3762059cb2b17a603b45db407780ee005c64e8b950af22222014c021098e02cc0148759214a008464e840302860ca400c84c301c2314c7f688ab106607cc23d814d837e286a0a1c403005202cc14f82f3032a311c34b84db02860a045248df48287280c4ce89b113e61c5c4e141258986008207dc29f130a28544d8910313f203b610181231bb102ce01084c70042100c01480170032130c2c680b301c203ec28b85bd089a053409285950dfe1ac407641258afe3ff46e888f081db03b45458143024905362c0801701f6145c0768a8b0032165437b86f50dfe1ae431d86b1024a0aac16c81d3097a11dc2b78491091e127c3b98efa824b03b45458fa51d62245c0df8bf081f703b454580fb024a050c2bf8ffd105a40fc5108aef206a10cc1018cd8828715d42ca86f70692228c8228c6e824b2abc3a98aac81f716040768a8b0b2a1bdc37a869301f6049421d85811de5049636785810aea0494637847b208a3f0c855840f14f504962cb8d2a81f73e942c08eb1151635bc48b882310b2) (q (ReplayFast.packedGroup 6 0x4963c584c7021d0066006858f009606ac0dd80ed08160ad42b9871f01a611dc0328de10032049c19181a30a1a049423785bd0a2e152c0968139962a33245f1875d0d1a2fb403d8934825b15f42ca86f70dfa1ae4698849f0eba2fcc498859917bd049e06984d280331e2c3c4849717360062087cc051d6221140b38cf114a22c547c18cc9126a03ec74881e502e629ca00cc84519e224f4528895112fa2e4c49a89d50d66006432986d68207025480440ed9fc200342c782b5009606ac3d483f1196610c4764810f1be6040c7c884b9071e03b41928e9308c1040e006858f0376378406982b50ae611dc03284d3064604940818eb1024e2ef469a41279d621e3466b859b0e761bdc35c812710c62e3a093c81b176610645d44125892614a45c68f30821f00341f8843119661ea42c7804b03763f8406982b50ae611dc6f0810f091a131c7588c050f16029469a410f801a163c3c482b5002e0142081c5ad0a4e410c43440d3801a0ad42c785731bc212948374065801a0c7400682b5059a06a483a800d056a01947b782cd0352072c03980d30946090c11f840b02861f6426940d380ca003415a82cd0b1e15cc1078d2f09ca090c11f8f6f01a503b60b382e481a7153c2694065801a0c7402581a91d49012e0068de120dd005e006858f09a6100c28580a2801b003418a80d30816005c02584410346040c0e28065001a0bcc83c812509a5034e0068d01002e040c0e5804b038a1a2c03282b70c66116452e873909a5024e303825500fe0a9200bc065001a0adc00b809281732a645298a9b014f167c5874017802e0194006804b20763f3c2c6809b9fd2134a040ccf11d062e4a00bc00d056e019400b809280ef2eac813840517a6194c05c4017801a012c19080650206426c08987891da201dc00b82b71bfa3f3c1798cff0b1a16e440088390a2a0d9483e87270a560ccc49a90bb172605f47fb80ec80ef0194025800d056e01dc7b58507024e3a8404d81cb0101026e43e8f6c80ef012c750807681270bcc3f7407780ee140404d4077801a012c032810321363cbc76881bb056e1fec4008bd90102012404d8f79063e131c3ec82771d5e024c87989d500ee107c1834077975608041818077065601643298405151d024e3ec827717b21f3461c80a70b2a024c37e862103fa034c7e285ef17722af42b0812c81a7290c55981dd1785029e61c85950e02196c3ec8277065626ca04dc06502063b4467184d28103003415b8d01042e04c427784ed0b6e1092032c04b001a0adc6808103039a019474d812709c60204221850f06e20e22040c4cd0206073403280170096003415b8e9b1f16340409384e31ff6020404d89d517263f6c5d580b90ca6304c2cf88490d65026e0e6829f08824214162893517260654199911502fa37d2040c1030136012a032c00d0206073c0e4804b1a0206042818cea8033445400c402d930a279450b802d1385016618782371fca41c2025c0590096425c669404b801a043c02c804b00ca144c0698e73024a102a025c04b09a50196025800d056e043c0408065014e06a481d4065801a0bcc77e404b801a043c02c8139056e020481d81a9174a32c40254059801a0adc087808100ca040c121804900b216340698125221212d420585b508de0e3a092c2b71a0237cc079878082431214254410f883a0032041c73f10c5019602c800d056e020c04084c300ca040e81d800c810701640068f6d001a130c04181a919fe040c053c2b7014e3faa081c58d0a6207b2053c0a70d8103b654a81dd145502e6838832d03062a22049c5950dfa1c04310865b065607f41e681dd1015020e15b83071b961b0203bcbcf102e2b1202cc00d056e0bcc83c808100b201dc1098e95039a068c04183ef1769020e74a82b720f20204121823f0b6e153a03bc00d056e0bcc74a9079010201242668cfe80b300341798e9500b207342694059801a0bcc74a82b720f202040d4804919fe2e9424380592212195c2b94059801a0bcc74a82b720f202040d48ba5009233fc281805903de00341798e95056e41e404081a9009233fc5d285030fd5016600682b705e641e40408e95009233fc2bd81a9174a140c14f8f1501d207a47c085b5103e10c42db8d4b06fa1c9c02c89d500ee25cc58c8775194d01de0d7878480b30a7c02c859b10561bdc344808300ee218452a8d0510962e82041c3cd14321dd440540779ade28bc3ff405980b2043c3d14059949a22fc84989b480a306ac7a040338a6a14cc05640318d661e52016c5791ac500a62938b2b1e0e2dba010cfbf20e900661408a52801b008400c800d072214b40b78029111e0c9a014c50d0522153a006c019001a00a40168ec100a100b60068033006200a400c802109863b0402c8759167a3ce45228cf1005a2fb45f183bd01722b52016ca45005901662c685070a6205747a540318052003400c844100623a240284031801a006402c8021006222543ac8029088200cc03b832901063a240dd8fdb04d607ca03bc00d003201640108031112a1d6401980770aee024c64c8f0717a9024e010800d006600a444d809302063f6a049c0210b1a00640068033005200c402c8759112a01dc2bb889b08820f3c0499027037608243d48da901ea0d8430686790a2e0b9a03bc059178900a6019800d004201dc090830d0042) (ReplayFast.packedGroup 6 0x3d40798daf00861834010878b180a034a00bc00d0b1e000c00782b5005a0084201895f0ef236bc00b8018804303d40d1850d151a0fb401040199d62301400c8c09180215dc3c581951e0e00a452989c3173e2edc0df81231b89005e00682b50b1e00b44af80f501e636bc3cf83ed0ae618942fc878b002d00b607a80f311261404098877a801f000c006858f001e011c016804901ee442406d8477091a121418b8f1300de06ec20585cf028100b6023800f000600342c782b51b5e012c01681eb00ca33bc02b85130125015e007840b005a011c00680570976154202bc003001a0c947bf804b056a163c007804700ca01c4545802d19de36bc02b40718a1e0482032c81f091a094c703402d809600346d780470006003c00e8ce320ea00b4289860704aa01fc19182a4805b003c2058047001a000c192804b1ce6143c2798f7f088e003c00e8ce320ea36bc02b845908ea0034192804b088e003c6d78003008e338c00e90751efe39cc279850f00ae116407283611c960eec2a885170f1603a40b880650eb200b467d8cd1066a3f0c36a865b065a1ff45d1402d801a000c00780470096338c0748daf1ce613cc2878325003a41d47bf80570aa2145c223845901ca0d840b880650eb233c401680b9172e06fc07340658f16166c39d86f70f361b3c04f88a509c23f0c2bf8a4f01920ffa02bccf1053e146c531806501f5012e00682b505c600346d780470006003c07480710096015c5ec80731a322ff453689d50eb22e4c5708285010101ce288812080af0034001800f009636bc02380e90b9e130c02b8d19108a3ac4093852712a22e4c5f68285004a279202bcd1919e2211475881270a8e2e4a025c00d00e236bc0258003001e015a038c00d1b5e011c001800f056a338c205801d1d4a1e2c40f85cf1d1a342c0874047801e000c006858f056a011c02482c501ee052406d81b080df144c0374047801a011c001800f00e2102c2c782b5147239cc2878bb480e3011c007850500df39cc2054047801a011c001800f056a01bc205801d0b1e173c83a8bb50a221eb2037c00d1b5e012c0018057903e0ad4283858f08160c942da87fb08de3a342de9011006609440628254808f000c0068daf001e011c0378c110f16207c074840b164e015a037c00d0b1e000c0239065090e134a023c4d30006003c40f8047182200346d7878b01d2102c2e7805680cb038405980b880af3ac44228a970f962f8a025c07300de024404e90e4801f012c001800f01ea03cc006858f056a0fac2b9873900de024404e8317054a093c16284b71b35012e153800e808f3dcc27190ac801f003418b800301ea03cc2c782b507d615cc2018047091a3fcc68587810eaa01bc03a838b113601c43c5800e808f134c00683170806065415a858f00060fac2b980f501e6121c2fc875500ea226c41a8799047a02941514003801a0c7400140438a5a384a00cc78b0249005e3cc80ec800700640068de1056a005c021840b079e0fa426380031ede0f4403780750fe601e47a3823d17fa011a001c065003215b400b804308160f3c26380030372130c1e9812f009606ec0068de10b1e0c940048a8b053e06540948fed01f601dc65f40038032010c20583cf00ca005c02b8003001a37843c583d3025e003a02bc05708421ca2001c0190086102c1f483cf009600346f08003099a1e6411e80a51085010e00b804b037600346f082b500863dbc0a18e750b9e100c2638d19108a33c475881270a4e2c542168cc88087005c0068325009606ec00c856d00ca378402187892136445c04d840307b237e42a884591e9a145c29680e502e20d8405040e78a5a145c050c0e70eb2028467d86d1066902865458cf1005a02e45cb86d1195202840f940e795161e2c39d879b013e1384452857f1cee293c5e880c981ce26fa04fca8b0f19026e025804321361e2400b8019001a100c1ec85cf08b2015a021c4c3002f006400682b50086102c1f480171ede068c26940178032010c20583e9079e012c032800d1bc2027c00b809b019104a654580a5042239dc63740c98f1604a200bc00d1bc20064032804b0086102c1e783e9002e027e3c581950006133403a87f3210220d43cc8f73047a1e3404f404382ba012c0dd80190ada01940068de10b1e100c06484d31cea18cc42d81a30a1a211423785bd0a2e152c09c857d008616b45e6886880873ac4096857d0ac61e340218d05169d010e021893082bb003415a8f6f0193012c00c856d00ca003420180c90f12426c26983d910b6425c2e740c98096100c0068de10f16163c19284a7099a0a7c65887fb0b6a3cbc422846f08e603242de815d1d6230443c6895117c62e4c2bc8c4082bb3dcc019400f95160a7c0ca815d13aa3f6c6048935172603842bb800f14c9057654580a50fee21dc7e88eb30c59043e2e7810e825304946048a65181e304c4ea8b9303362cf2092ceb1180a301c7588c050f861e343fb81bf1fa103b675880d3905e011e3c688428033006400680ed08160c9406982b50b1e15cc73a8125091a3fcc22d82cd2136074409480471c96387c1c541259cea00342c782b5059a20743c48050803303b420580d3001a0ad42c7857308ee01946f0871f009606ec00c848d024a05040d1846f072105067588d19108a33c409385271ce22c52093cbfd0f19))) (q (q (ReplayFast.packedGroup 6 0x389c04480490f72383c12b823512f5022600080a51bae003c6a7813b1afa002443d856f0ad64422007c009000215c40528429088616cc2178dd70122030c6f781331afa011404482c3056e164415c837b001d0296052800081b7368c06f8d528107044c85d40178d46115a004c009002e353a004ce2f0206002468480db0ba219746f780011c6a025409a80831bae38cc071812b081a337a098c00d119d020e09f8082825b04cc6eb411381be0ad40894009820600042b7856b012a002485d4103820638ba08dc2b70431040e0818dd7012a025c04c85451a9e38d40338d09009a02442a48e27000215bc2b580091b46055c670806c8207025404b80990a8a353c71a80910a92389c68480c10dba177432e847102060174206811a818300042b7856b0ae2025c11182290181046e66f8e3281830c147124083828635f202fce631bad000602f8d4f1c6a38c40008099012e024468480831bde15240608e2f0376024404c80971bde15247138e35073200d4057833f023617842f2866b0cc61a0c772871506aa1bec1da858315063e147d4411b8122026404b85491c4e11c436e8223045238940ca83151f5903067138e0f00fe3c1401e40839a9e342471a8399015e020c33b867f0766118c081840d012a04fc4028148817b02c42e986610ba2199c01a83991e863b9409f83b5004605140a384fd0049017e00080178186005c71780c51c4e342471a8e31015e00ec02f85db0baa1a0c05e853d00d902f671a80c31bde0314713839900a602bc70d83b71c66118c02e8dd700d2054405e806d8b7638e200bcdef02363422000c0011c6238dc00b8e33012a025c04c8e3508ca37bc2a28d4f018e389c1cd806d044608d41148e0f1c4a43643bf8e3909aa097c29e86fb0a421a02036c095012e026471a84651bde15146a78d09006a01340638e27073602bc36e85e10bca19ac2ea868310fe0ed413d85c508a63b9471740179c6a11946f780c71c4e025404b80990a8a353c684839b068e005c36e85e10bba19ac32e821d089e0d9a00bce35015e025c11182350452383c712877f09aa0da433b865d0baa19ec43f82810769000671a8e37073638c40008d4f018237bc0638d091c4e00d40368e33029a005c13c876a80db342401a80c71c4e01b471a839b015e0ecc3b5867d0f72177c36e822304520502060cd091c6a0e6c057849d010705c404a812c80db38e40368e271a12031c6f780531c6a025404180c1020e19fc096c5d5027903060368e27018e37bc6848e35073602bc28f849d012a19ac2ea8f3d016204b46d140839bde019c71a839b015e078c386406d80ce014c71a839b015e097c060867d0cf6177c2f3863702b6375c6848da3006a04c2000ce3100a638dc71a80c50186389c6f780011c6601b40418e3904be14f401540839c660d1c0618def018a389c68480531c6a38dc28b8e2f073600ec073876b0cfe19f47db81fb0cc619d412d835501060d0203fc14f1a11000600085db0d0601fa000ce35073602bc00083b280ff38d41cd815c8003030c6f78d0900a638d41cd80af0cf600040628e270132097c12d8e391c4a139c03f874f06fd01fe0628e2704b6389412f8e391a1238d403f90d9029f38bc3dc80068003000431b814f2175057605783b28003013433f867b0baa078c000805e829f05946eb414d9a1200d40268e271c6a0e6c0578097002e0ecc3b58223045219ec3dc8e250c6e3eb41818dd6829335f47198143826a375c06b88a682834364712411ba176046c0b68d7c827b02c409cd0bb025b046c096413181ba01f41148fb51c4904b678f8d7c825315dc27d86f0824f0a040df8622824b0e8c6a1409397b210c404986270fbd024e3ee8c2317b23b0404981bf024a20c414085af109e1414198817b10c63d4481c83151f95049685e8bd8803b162c177801c82470bbc2c584c9080e0072090c4231bf5043e27e901c80c702dc03140fb8996000a07bc05300da0e7c77740f589f6249a079c313013903b6024910881cf0e5c37540e586023e4a070c5f30cce0fe41d28e3d0211036e01d805f0e8e02dc6f840d381a62354142827f11c9034e140827f1249032613380950549016613f8058817309cc8518f3e815702ac78540b5887a22fa059c993020227a2052c0951e89028e46688b5050622ea050c1cd1e7501e62c582b51d9201e40e48f3a813f1684158409d89fa3f1c80e401d856a00747648079038a3cea04dc5a10b4620444d38ea11341024e21d843d14d5007615a801d0596426c3718f168103080423b8f96803b007403cd0690eda3c5a03bc5a30b3e2442039c2a900e315dc773406f86261fc2032c1331e05015e27f814c801f003c2df404b89f62ffa010c1f90041011e2d0813c808715dc1f2402d861a33b2015c0bf1d0900a60ab8ee880430e646944019829e118200bc0b51dfd003e0228a8d1bd2025c110400d8b26000e006831d000600342c782b5001e005c02482c5003203dc884814901b60bac25b81b080330b1402483230b1e0ad40798fe91e2e00b47dd81a7064a257c1c8802b1d26118422284bf0e95005e00b840b001e131c0068daf001e005c001858f056a0c9484b81750a5e0c8c00c8bb5112614043ec80a3053202b200cc4cd001d005e0078fe9001a0ad4171800d001e005c25f82b50006163c016895f1d62) (ReplayFast.packedGroup 6 0x12b40f3866e801f003c0018a6b00320bbc05081228057067468f401995b6007c83b801900060bc40f48000803f13240014019803230cc00184c5185e00bc616802b003d00be00c80fb1865006656d8b99003230b41888003001e29ac4ed8285039a1304617832b0caa1b1c856902d186100660078a6b01262e644ed828509f615dc2508b43003200ac082802e8033024c5cc89db050a13ec2bb84a100322d0a017c0a7186100ae56d8d3b20ee005c00040238a0e307a007c02317320c5c007400983d20022007c0231732003c185802e801f006c61984fd00462e64049800f00561bb42d1802f862a2d0a015c5750aee30d42678c2c801f008c5cc8adb0df239b461a84c905e241dc0f4800e8047000c0158c3313b609fc0118adb0446132c2628c2d185e41dc0df83a31f9900ae01589db0ac2008c56d830f182e194432a863f0fd224da015c093061e13f429d832904460a7c1418937032a1b5c0be8653196e1aca011c023061e024c2d1802b186613f4141802f1a4e30d2017c02b18660a0c2d183290446024c177829f1982358a015c5a30006276c1878093099613146168c2f08f2015a011c31d1685007e5cc84990956024c4ed80191686168c184801b186604a431d8e4f15b60074001401b89a2000a00cce95002f1674001400f85e200060078def0002008c3834001804635f46848da3019a00047198e31073e003c6f780091c5e018c71b84711c6a003c6f78163000238cc1cf80090e8e02ec2e885db106e1974341834119be386c28c840d203e38e2007ce31000238cc1a380171c6a119405f83a1076619fc007866b08a9003e00b8023001d005e71b80171c5e0004719800908c638d401a8d08802f38bc0008e331c620d1c1cf80091c6a02fc6848747106e17442ed85d50cce19743418cdf06d242a420685191c720eb400c80548003008c6be802b1bde014c0008387007d00060158def1c5e008c6be8009000238d400f80a9072a0ea471b815508ca04cc0428dd71a12006c3a380170255007e01e802b1bde01d40118d7d000201140998dd7084604841c0802f003e0d2c019812f0aa6021a01ec02b1bde38d47178009000238dc1cd815508ca0214684801f0e8e0df400bc5d1081a005a007c03d001d00ae71a8e31001238bc68487470bb61a0c2e886670baa02ec02680010e2a00ac6d1805f02be04446eb806900ba056471b83230c2101761cc807500023bbc12c80ad075638e428f90a880570e6401580091c5e34243a385d10be6175405d804d0002042471b847100ba18446eb825900d2055c777402b804635f406580cd0055018e08483f90bf619c4791405f81ba354a029c13f1a9d00f61fc803c808b008c6be816302d204b46f740358e8e1ba407340239a1238c471a83991c5e008c23180090e8e1ba4375402781c21df2011ce3500be34247178def017e00243a385db0d06008c71b846506c5008e02980091c5e1d1c2e8866700463b947184023806a054c0048e2f0e8e176c34185d70c2602fc04980e9000232f40138d4f1da6008c3c9893705ea255c1dc831109f60092013c0090e8e176c34185d30bbe02fc65e80bd1c61008e0c18035004e207c0048e2f0e8e176431c80bf012603a40008cbd008a3b4c3b2859104461e4c6eb82c71d0e008c09b86171c4a0094713853f04b60a3202fc0011d31015607b8ce50a3e01b2029c16d1b4500d671a83db1c5e3424011c00900761d1c2e98661004638c2009c4070005002671a8013001237bc000803508e6064a01ac00902c237ba009c035001237bc02a805f1a12014c00080091bde015402f81910026022c0468329006a088c2da824d0496389c3dc828900fd017e0048def02be368c01a8d09022e35f46f68e750c69004e02a8035001237bc0c68d090026014e31a820d1afa006c08b810d1b45004e01a8d0901760ca4718839900a609342da8e0f048a092c0094055801237bc000819302be368c01a8d09022e35f46f68e890c69004e71387b90026389201fc3850b6900d601a8e2e807b05946d14035806a00243888dee806b34246a78e27007a198c6848e271a9e00d401ec5e10cee19fc36e803d0df6088c1148e0f1c7238940d490d904de086c71984d5068100d67138d09007e019c33585d510fe1ee40fd80351afa012402f8e311afa0154011405f9afa013406580d501ae368c6eb815719c238c419f839906b6008c77283550b06120454190c30d8900d60048def01d2045c3838da28057354c6d1400980123422007cdd7026635f2004c171217605ac0b881388003025400080350106017c6a78d09009a031471380091c6e00d46f781551c6a1194007839b000202bc04a802b1c4a01f412087b900c617442eb85db0c261a0c072818b020e375c13e8636805701340aa8465073601ac12d808f21ea00ac30985d503160a14031407d8002025c0da811a80bf01f46be80351bde003c04a813500bd01f601a813f1bdd00d604c8095012e15140638d4f1c4e02246be8035018204ec6eb40358122178404a8097013215146a78d09006a02bc03e4091811235f404a8097013215146a78d0900021754058811701b5022600082c3012a025c04c85451a9e342401a80c71c4e02bc3dc8e0f10fe08d42e985df00f9003e00480010ae202946eb84290b66110c0078d4f026a04ec6f78d7d018e)) (q (ReplayFast.packedGroup 6 0x3600d891d044624e40068013056e1fba006c1bf0b460c2c038896b125e0a04305809d00ae18bc040896880171a24355868d0b921af400d8003000e043c811846a800f2c2c6a18b10800b1c14006801b00660ebc1d88003080e09c400080050d561ab435786010b92001c0bc801d0a2e098c00540078d120ebc1d88023000e394c6dc803b0d22045c7c383e107820082003c6890d7217040138db7023a32bc0208007067e17442e986670cc21854372835509f63ea400a85430466070a013c691022e03447c383e7006a1dbc19f80388047339c08f80ef0d2100864f6898f0ede1fd2002c00304e2000400d8033075e0ec4027840700460074002846b01d241e43f690f701360b2416782a90376008468b8d1519ce00f419f83f90082056c066825d13da263c3b781df0de5008608b80371b6e36e46d68061067e00842e988570cc20fcc02183548047000428b82631e7e113423581790017002c08c85c11b71002e0008d170056002a002c033075e0ec4027801d08d6001468b8d1519ce0cfc1fc83590d2227b44c789eb0ede19a40ef80f903ad0016011815b0d22009c4f6898f13d61dbc0f080051e360d44729402787f604041fc8f87132e265434684791eb1008e6db8db9023a001c01d833f0bfe174c42b86890cc235341a9401d82e2119470485bb0fc9003e001801b00be101c049804d0e0a09c4004800f089a3cfc28b8023006600346c080e9004e007423640278d561abc34485c9007e15046a684fb13d5008e7f38e470e22381400ece551a3636f472b80b700760464013400f8006006c02f84070126013438282710012003c7f38033001a360423480e90d561abc35c86890b9200d40dd8e95003a00fc6a68867004627b44f589e70e6e165c7608ea1130500fe4c689df13ba275c08084fb007e150201ac0351f0e277c7d489dc807f36942568dc2806b27b47d489ea804735344e3401d934635344d2400f809a1c14723800f00061c441388e050002395468d8dbd1cae098c05b8153067e12b40a583a6801f39642dd8e5a8013000c02f812300be006c001801d05e20c5420380350126003c2d185790012255c49588f512ba008c4a0401f89f6033a004c003003a101c0078579062a00d42d1809305e2007c02f801b001200cc4c989fd13f627a4011c049055611e42c283bd03761b9c167868f2061002600e801f00be000c0048aff007e321a004c01d062a00d42d1800305e2101c00780930e0a006c00f800916022ba401180491609008e001801d05e2007c5658ccf06360c5413881bb037e0b1c3dc8a250ade0ae4744828f052a144c06c900d00464232024c3bd1f52010c35f82a90d1e08c2018c1f7022e0612004c2f100120774628810119ce36f46db8db900b60e6469c401d8006007c138801d13762aec5dd81dd0b3a000200ec003099e000c2ce801f0006012401a83090b46012c194801b003a1c1420380b90126003c2bc803100a21ee40dd80628063000c00d8407003a012401a804b06520a7c05580c900aa3b040188aca80c700040ee8b0501ea2bfa028c95919222c043b18c508093000c00f8017056e41e474a805f080e1624031856d00923c4c40f87651ed60142031c00320f23a54203858901d9017e26780028097012c00f89fc8097000c255804b13260bbc03c801c80970ca46b58195001a0b44001870501663fc2018c5a3001e15e4049804b094200c41428c9080a7014c7ba81dd030e23f202ec93b03ba23ba02ac58904e900562bb870e8027000c00984090069004e48380030026101c48240138026006c4898015122213d403b843b0af2351c37886ab004a1a64006805d121201544698ec112050156009801b1226005448884f5087601dc37686bb000603cc02a8519121a1304487405d80ca3922009c01b1226005448884f50b5201bc4838013120a240c0238ec11211005600a85a90b5a241c0098905008e240c7508908802b000c00a84cf12190056001800d0992243c48180151d4233f200ac90308f2006c48984fb0aee135421d80030e661cbc0948dc901ea015c34c864f037606f40e088d321723b0438588e9121224142c290cb07920d3c28b851d1cfa3cfc157844d002a17b420a405583ca0032029c27f037e0492018c309006101166a1822f021d003600184d1002602d445f8055008a231c01984fb0006003409184c9118222dc46483bd0b0e0c5445c809b0e35003602288c7006600346b581951176231427d8013016a01542bb88bd1182027c4618ec100a60a7c0cc400d801a10244674055861a0c4445c8315117501162678130806701544e08033140223340c38045133627c4080805d13c601ec0778f4880bb00342038a1680ab003450b80451336233402a840713c501160068045142d011e21a804680ab27c42c383bd0992283c2bc8315135e133c2d182ab141211e42e3868700f5012e0258bf880a7034c0514035800600d42678b66806b00d459184c916d20bc44d4849902462a9c0f4802e806b26a4194804d00a62d9c006803516dd014e00684cf16dd01360018045899e048a00ec407003900f62ce8d0e806b00f400f8034807f0774004c2f1001100f600684d116dd00d65b68b23050a2a9c27d857716d2242c0938407146e024c5998ec116b605f42d083111ba500ce2048002805f07740004019a002) (ReplayFast.packedGroup 5 0x30812005c00184c9000e0024026805f0006101c049800f000a1c1413880011b6e36e467380bb03f207dc6d68d9f001a36ac03582610e223fc42328dbf001616ec6e084ad1dd605e449d400b84e200043828ce703f236b40fb8d9f001a36ac130819f1b720cfc027800b0032370423285bb1b7d00367d78efd0f9d002e05d839900760cfc0ec81dd03aa052c37288370cd219ac2e18eef01d60f0c0bc8f4907c1001e004804d00be000c00d84070126003c0028705009e09c4000800d0026001c080802f03b203e407e81d50296315c63083b1075e17a4777866b06ba1d6c72940078006006c2038005002609c40008705009e001c3e48af115da2bac1d883af1592002c0ab815b002205e47de40118d721a6c6a186db14423b04573400b83b6042c7778011078619ac01883591a2d001e001801b080e00140098007001600545148ad31d822bec0bf884b1d6a113c3448aaf0d560c548488ac2802b0ef42bc827100021c1400f83df1a9a0d3c0748115022e00546558d170d520fe41fe87d3034200742dd8d1e803f13ec1de8579000609c4000868d0d0e1a2435e85c90d5600540b88187023220f46558d17069e0ff40d0801d0a8609dc0fa8f7b1f122afa00ec2630031005623583f91a2e380438887768017289c5668ec115ee05fc24a400781fe09c4000801b0e0a013c0038b0b0fae2c241d883af03b6179c32f80151a9a1a3400585c9023206740874015822e03c468b8d1506ae0d52003c3bd00361c1402784ff037e0054588800700a6160c35f8ac30d1e0c546a68aaf01d2168c03982c8802b06fc1de80ff04e200041d883af0502005400e810f0dbe1b84344861f20ae353200ec14b037e13fc1318eef0be2186c36c87430a4a01643058abf062a2aaa00ac00100620674022401384e2000400d801315c62b7456f8ad709f615dc5638015143e0a04022819d095a046472187111c0100567608ad9013e0f14227802d156a0c545504013820200bc60d400d8006013413880010012017c2038093001e001402e805f0006006c2038939009a09c400080090126003c002801505a60b540ee896112d6250c49784fb077a00344708ec1129e168404f8012801b2584001840700190056001801b080e24e4049804d001223dc47e88f911da23c41d883af03b6005401488d11a863b1435b88fb0d323a848014015803623f427d8ec111e6011c2d0844f0c56291c0124013877a24e400d801512d62384490892f09f60c547608013129e113c0164015877a24e400d84790b8e1b4c343869d07c203a483c8013002a24cc4728ec11012254a00ac479003d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26413 : (runProg 6 (evenMask 217) (s26413,get4 s26413 0) p26413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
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
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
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
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [27, 54] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  intro h14 h28 h38 h52 h64 h76 h84 h90 h94 h95 h100 h107 h108 h116 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u108 (R u100 Z1852 100) 108) 116)
  have u98 := (R u116 (R u108 (R u100 Z1858 100) 108) 116)
  have u104 := (R u116 (R u108 (R u100 Z1861 100) 108) 116)
  have u68 := (R u116 (R u108 (R u100 Z1864 100) 108) 116)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s26413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4408,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1023,(R Z5175 u84 84),Z1023,Z1023⟩,⟨(R Z2212 u44 44),(R Z5736 u38 38),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3434,(R (R Z7446 u28 28) u99 99),Z3434,Z3434⟩⟩,⟨⟨Z292,Z4655,Z292,Z292⟩,⟨Z1195,Z5290,Z1195,Z1195⟩,⟨(R u57 Z2521 57),Z5832,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3694⟩,⟨⟨Z503,(R Z4813 u76 76),Z503,Z503⟩,⟨(R u95 Z1485 95),Z5489,(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u126 Z2800 126),(R Z6794 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3864⟩,⟨⟨(R u14 Z773 14),(R Z5066 u84 84),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1921,Z5584,Z1921,Z1921⟩,⟨(R u57 Z3022 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4454,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z5213 u107 107),Z1075,Z1075⟩,⟨Z2332,(R Z5759 u107 107),Z2332,Z2332⟩,⟨Z3512,(R Z7530 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z327 71),Z4698,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1231 u84 84),Z5421,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2586 u52 52),Z5860,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3739⟩,⟨⟨Z599,(R Z4833 u76 76),Z599,Z599⟩,⟨(R u127 (R u95 Z1595 95) 127),Z5513,(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨(R Z2849 u63 63),Z6884,(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z825 1),(R (R Z5104 u38 38) u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1992 7),Z5614,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7216,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4546 u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5233,Z1108,Z1108⟩,⟨(R u126 Z2380 126),Z5783,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R (R Z7689 u28 28) u98 98),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1317 90),Z5439,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u116 Z2694 116),(R Z6493 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3783⟩,⟨⟨(R u14 Z664 14),(R (R Z4869 u76 76) u107 107),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u1 Z1666 1),Z5543,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2899 u52 52) u64 64),Z6933,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩,(R Z4018 u76 76)⟩,⟨⟨Z880,(R Z5124 u84 84),Z880,Z880⟩,⟨(R u57 Z2091 57),Z5636,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩,(R Z4328 u38 38)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4602 u107 107),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u7 Z1141 7),(R Z5264 u38 38),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2449 u107 107),(R Z5808 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3633⟩,⟨⟨(R u65 Z428 65),(R Z4779 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1367 u31 31),Z5469,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2744,(R Z6749 u68 68),Z2744,Z2744⟩,Z3828⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z4889 u76 76),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1871,Z5562,Z1871,Z1871⟩,⟨(R u57 Z2944 57),Z7053,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4136 u84 84)⟩,⟨⟨Z935,(R Z5153 u84 84),Z935,Z935⟩,⟨(R Z2159 u44 44),(R Z5714 u38 38),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3375,Z7350,Z3375,Z3375⟩,Z4356⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4416,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1044,(R Z5180 u84 84),Z1044,Z1044⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z5741 u38 38),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3451,(R Z7452 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R Z298 u78 78),Z4666,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1203,Z5296,Z1203,Z1203⟩,⟨(R u121 Z2541 121),Z5839,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨Z515,(R Z4818 u76 76),Z515,Z515⟩,⟨(R u62 Z1504 62),Z5494,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2809 126),(R (R Z6808 u28 28) u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3874⟩,⟨⟨Z778,(R Z5089 u84 84),Z778,Z778⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5601 u38 38),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7175,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5219,Z1079,Z1079⟩,⟨(R Z2344 u125 125),Z5765,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3524,(R Z7581 u99 99),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z331 71),Z4710,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5425,Z1235,Z1235⟩,⟨(R (R Z2611 u98 98) u122 122),Z5869,(R (R Z2611 u98 98) u122 122),(R (R Z2611 u98 98) u122 122)⟩,Z3758⟩,⟨⟨(R Z646 u78 78),(R (R Z4851 u38 38) u76 76),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1606,Z5518,Z1606,Z1606⟩,⟨(R u127 Z2853 127),(R Z6891 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R Z3984 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z5108 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2018 71),(R Z5619 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z3190 62),Z7227,(R u62 Z3190 62),(R u62 Z3190 62)⟩,Z4238⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4560,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1115,Z5240,Z1115,Z1115⟩,⟨(R u126 Z2391 126),(R Z5791 u107 107),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3594,(R (R Z7705 u98 98) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R (R Z4763 u76 76) u84 84),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z5455 u38 38) u107 107),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z6715 u68 68),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z3789⟩,⟨⟨(R u14 Z675 14),(R (R Z4874 u76 76) u107 107),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u65 Z1703 65),Z5547,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2905 116),Z6947,(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4026 u76 76)⟩,⟨⟨(R u90 Z899 90),(R (R Z5140 u38 38) u84 84),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u57 Z2100 57),Z5641,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3335,Z7295,Z3335,Z3335⟩,(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),Z5269,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5814 u107 107),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3644⟩,⟨⟨Z440,(R Z4799 u76 76),Z440,Z440⟩,⟨(R u95 Z1379 95),(R Z5474 u107 107),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R Z2766 u125 125),(R (R Z6757 u68 68) u99 99),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3835⟩,⟨⟨(R u71 Z746 71),(R Z4894 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1894 u38 38),Z5567,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2956 121),(R Z7058 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4150 u84 84)⟩,⟨⟨Z958,(R (R Z5158 u84 84) u107 107),Z958,Z958⟩,⟨(R u108 Z2163 108),(R (R Z5720 u38 38) u107 107),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3384,Z7400,Z3384,Z3384⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4438,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1054,(R Z5185 u84 84),Z1054,Z1054⟩,⟨Z2302,(R Z5747 u38 38),Z2302,Z2302⟩,⟨Z3458,(R Z7494 u99 99),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z318 71),Z4678,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5303,Z1212,Z1212⟩,⟨(R u121 Z2548 121),Z5844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4822 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u62 (R u14 Z1516 14) 62),Z5500,(R u62 (R u14 Z1516 14) 62),(R u62 (R u14 Z1516 14) 62)⟩,⟨(R u126 Z2816 126),(R (R Z6832 u68 68) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3878⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5094 u84 84),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R Z1975 u98 98),(R Z5605 u38 38),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u121 Z3059 121),Z7189,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4518 u38 38) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1086,Z5225,Z1086,Z1086⟩,⟨Z2348,Z5770,Z2348,Z2348⟩,⟨Z3534,(R (R Z7590 u28 28) u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z335 7),Z4722,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1253 57),Z5429,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2635 u52 52),Z6245,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3762⟩,⟨⟨Z651,(R (R Z4855 u38 38) u76 76),Z651,Z651⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5534 u38 38),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2862 127),Z6906,(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R Z3994 u76 76)⟩,⟨⟨(R u65 Z851 65),(R Z5113 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2050,Z5625,Z2050,Z2050⟩,⟨(R (R u62 Z3194 62) u64 64),(R Z7243 u104 104),(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩,Z4245⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4576,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1124 u94 94),Z5244,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2406,(R Z5797 u107 107),Z2406,Z2406⟩,⟨Z3614,(R Z7724 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z402 1),(R Z4769 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z5460 u38 38),Z1341,Z1341⟩,⟨(R u116 (R u100 Z2709 100) 116),(R Z6720 u68 68),(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩,Z3805⟩,⟨⟨(R u7 Z707 7),(R Z4879 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1732,(R Z5552 u107 107),Z1732,Z1732⟩,⟨(R u57 Z2933 57),(R Z6982 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4034 u76 76)⟩,⟨⟨(R Z913 u84 84),(R (R Z5144 u38 38) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2117 121),Z5647,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4628,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u95 (R u71 Z1172 71) 95),Z5274,(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u108 Z2487 108),Z5820,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3651⟩,⟨⟨Z455,(R (R Z4804 u76 76) u107 107),Z455,Z455⟩,⟨(R u90 Z1433 90),(R Z5478 u107 107),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2771 u125 125),(R Z6767 u68 68),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3841⟩,⟨⟨Z758,(R Z4899 u76 76),Z758,Z758⟩,⟨Z1902,Z5572,Z1902,Z1902⟩,⟨(R u121 Z2963 121),Z7071,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4156 u84 84) u107 107)⟩,⟨⟨(R Z967 u84 84),(R (R Z5162 u84 84) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z5727 u38 38),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,⟨Z3390,(R Z7418 u104 104),Z3390,Z3390⟩,(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4447,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1070,Z5208,Z1070,Z1070⟩,⟨Z2320,(R Z5755 u107 107),Z2320,Z2320⟩,⟨Z3500,(R Z7515 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z322 71),Z4686,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,Z5308,Z1224,Z1224⟩,⟨Z2560,Z5850,Z2560,Z2560⟩,Z3733⟩,⟨⟨Z551,(R Z4828 u76 76),Z551,Z551⟩,⟨(R u127 (R u95 Z1588 95) 127),Z5506,(R u127 (R u95 Z1588 95) 127),(R u127 (R u95 Z1588 95) 127)⟩,⟨Z2826,(R (R Z6842 u28 28) u68 68),Z2826,Z2826⟩,(R Z3903 u84 84)⟩,⟨⟨(R Z809 u76 76),(R Z5098 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7199,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,(R Z4212 u38 38)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4535 u38 38),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1100,Z5229,Z1100,Z1100⟩,⟨(R u62 Z2360 62),Z5775,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4754 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5435,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u116 Z2644 116),Z6307,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3776⟩,⟨⟨(R u14 Z656 14),(R Z4862 u76 76),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u95 Z1640 95),(R Z5538 u38 38),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨Z2874,Z6920,Z2874,Z2874⟩,(R (R Z4006 u38 38) u76 76)⟩,⟨⟨Z859,(R Z5119 u84 84),Z859,Z859⟩,⟨(R (R Z2056 u36 36) u38 38),Z5632,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u127 (R u95 Z3256 95) 127),(R (R Z7250 u28 28) u99 99),(R u127 (R u95 Z3256 95) 127),(R u127 (R u95 Z3256 95) 127)⟩,Z4316⟩⟩,⟨⟨⟨Z155,(R Z4590 u107 107),Z155,Z155⟩,⟨Z1129,(R Z5260 u38 38),Z1129,Z1129⟩,⟨(R u127 Z2430 127),(R Z5803 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3618,(R (R Z7760 u28 28) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z421 65),(R Z4774 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5465,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2726,(R Z6735 u68 68),Z2726,Z2726⟩,Z3823⟩,⟨⟨(R u7 Z720 7),(R Z4884 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R Z5557 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u57 Z2940 57),Z7040,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4044 u76 76)⟩,⟨⟨Z922,(R Z5149 u84 84),Z922,Z922⟩,⟨(R Z2131 u107 107),(R Z5710 u38 38),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3357,Z7332,Z3357,Z3357⟩,Z4348⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4644,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1183,(R Z5283 u107 107),Z1183,Z1183⟩,⟨(R u57 Z2509 57),Z5825,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨Z496,(R Z4808 u76 76),Z496,Z496⟩,⟨(R Z1470 u31 31),Z5484,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u62 Z2781 62),(R Z6781 u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3860⟩,⟨⟨Z765,(R Z5060 u84 84),Z765,Z765⟩,⟨Z1909,Z5577,Z1909,Z1909⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7084,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4166 u84 84)⟩,⟨⟨Z976,(R Z5170 u84 84),Z976,Z976⟩,⟨Z2207,(R Z5732 u38 38),Z2207,Z2207⟩,⟨Z3428,Z7438,Z3428,Z3428⟩,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4410,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1032,(R Z5176 u84 84),Z1032,Z1032⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z5738 u38 38),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3437,(R Z7447 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z294 u78 78),Z4658,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1197,Z5292,Z1197,Z1197⟩,⟨(R u57 Z2522 57),Z5833,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩,⟨⟨Z509,(R (R Z4815 u38 38) u76 76),Z509,Z509⟩,⟨(R u95 Z1487 95),Z5490,(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u126 Z2803 126),(R Z6795 u68 68),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3866⟩,⟨⟨(R u14 Z774 14),(R Z5069 u84 84),(R u14 Z774 14),(R u14 Z774 14)⟩,⟨Z1923,(R Z5598 u38 38),Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R Z7134 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4174 u84 84)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4455,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5214,Z1076,Z1076⟩,⟨Z2336,Z5761,Z2336,Z2336⟩,⟨Z3515,Z7567,Z3515,Z3515⟩⟩,⟨⟨(R u71 Z328 71),Z4700,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1232,(R Z5422 u107 107),Z1232,Z1232⟩,⟨(R u116 Z2587 116),Z5863,(R u116 Z2587 116),(R u116 Z2587 116)⟩,Z3750⟩,⟨⟨(R u14 Z609 14),(R Z4834 u76 76),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u127 (R u95 Z1597 95) 127),Z5514,(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨(R Z2850 u63 63),Z6887,(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z3947⟩,⟨⟨(R u1 Z827 1),(R Z5105 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1993 7),Z5615,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7217 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4548 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,(R Z5236 u38 38),Z1109,Z1109⟩,⟨(R u126 Z2382 126),Z5784,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3589,(R (R Z7690 u28 28) u99 99),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4760 u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1322 90),Z5440,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z6495 u28 28),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z3784⟩,⟨⟨(R u14 Z665 14),(R (R Z4871 u76 76) u107 107),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u1 Z1668 1),Z5544,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6934,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,(R Z4020 u76 76)⟩,⟨⟨(R Z885 u26 26),(R Z5125 u84 84),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u57 Z2093 57),Z5638,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3319,(R (R Z7273 u99 99) u104 104),Z3319,Z3319⟩,Z4330⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z4604 u107 107),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u7 Z1148 7),(R Z5265 u38 38),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2454,(R Z5809 u107 107),Z2454,Z2454⟩,Z3635⟩,⟨⟨(R u65 Z430 65),(R Z4780 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 Z1372 95),Z5470,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z2757,(R Z6751 u68 68),Z2757,Z2757⟩,Z3829⟩,⟨⟨(R u71 Z740 71),(R Z4890 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1885,Z5563,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z7054,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4138 u84 84)⟩,⟨⟨Z938,(R Z5154 u84 84),Z938,Z938⟩,⟨(R Z2160 u44 44),(R Z5715 u38 38),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3378,(R (R Z7357 u28 28) u104 104),Z3378,Z3378⟩,Z4358⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4426 u38 38),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),(R Z5743 u38 38),(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,⟨Z3452,Z7489,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z304 7),Z4668,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1205,Z5299,Z1205,Z1205⟩,⟨(R u121 Z2542 121),Z5840,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z519,(R Z4819 u76 76),Z519,Z519⟩,⟨(R u62 Z1509 62),Z5496,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2812 126),(R (R Z6811 u68 68) u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3875⟩,⟨⟨Z783,(R (R Z5091 u38 38) u84 84),Z783,Z783⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5602 u38 38),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u121 Z3048 121),Z7176,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4464,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1081,Z5220,Z1081,Z1081⟩,⟨(R Z2345 u125 125),Z5766,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3527,Z7582,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z332 71),Z4712,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1248 57),Z5426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2613,(R (R Z5991 u28 28) u68 68),Z2613,Z2613⟩,Z3759⟩,⟨⟨(R Z647 u78 78),(R (R Z4852 u38 38) u76 76),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z5519,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2855,Z6902,Z2855,Z2855⟩,(R Z3990 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5109 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2019 71),(R Z5621 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z3191 62),(R Z7228 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,Z4240⟩⟩,⟨⟨⟨Z88,Z4564,Z88,Z88⟩,⟨Z1118,Z5241,Z1118,Z1118⟩,⟨(R Z2396 u78 78),(R Z5792 u107 107),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3595,(R Z7711 u98 98),Z3595,Z3595⟩⟩,⟨⟨Z387,(R (R Z4764 u76 76) u84 84),Z387,Z387⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5457 u38 38),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u116 Z2703 116),(R Z6716 u68 68),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3792⟩,⟨⟨(R u14 Z676 14),(R Z4876 u76 76),(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u65 Z1704 65),Z5548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2911 116),(R Z6949 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4030 u76 76)⟩,⟨⟨(R u90 Z907 90),(R (R Z5141 u38 38) u84 84),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u57 Z2102 57),Z5643,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3337,Z7296,Z3337,Z3337⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4616 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2477 u44 44) u64 64),Z5817,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3645⟩,⟨⟨Z444,(R Z4800 u76 76),Z444,Z444⟩,⟨Z1391,(R Z5475 u107 107),Z1391,Z1391⟩,⟨(R Z2767 u125 125),(R Z6761 u68 68),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3837⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z4895 u76 76),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1898,Z5568,Z1898,Z1898⟩,⟨(R u121 Z2957 121),Z7068,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4152 u84 84)⟩,⟨⟨Z961,(R (R Z5159 u84 84) u107 107),Z961,Z961⟩,⟨(R u108 Z2166 108),(R (R Z5722 u38 38) u107 107),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3385,Z7411,Z3385,Z3385⟩,(R Z4380 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4442,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1058,(R Z5187 u84 84),Z1058,Z1058⟩,⟨Z2306,(R Z5748 u38 38),Z2306,Z2306⟩,⟨Z3472,Z7501,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z319 71),Z4680,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,Z5304,Z1217,Z1217⟩,⟨(R u121 Z2550 121),Z5845,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R Z545 u107 107),(R Z4823 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5501,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R u126 Z2818 126),(R Z6838 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3879⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z5095 u84 84),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5606 u38 38),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z3071,Z7191,Z3071,Z3071⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4524 u38 38),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1087,(R Z5226 u107 107),Z1087,Z1087⟩,⟨(R u62 Z2351 62),Z5771,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3545,(R Z7591 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z337 7),Z4724,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),(R Z5432 u38 38),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2637 u52 52),(R Z6255 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3763⟩,⟨⟨(R u14 Z653 14),(R (R Z4856 u38 38) u76 76),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5535 u38 38),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u127 Z2865 127),(R Z6907 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩,(R Z3995 u76 76)⟩,⟨⟨(R u65 Z853 65),(R (R Z5116 u38 38) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z2052 u36 36) u38 38),Z5626,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u126 Z3207 126),Z7245,(R u126 Z3207 126),(R u126 Z3207 126)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4580,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5245,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2408,(R Z5798 u107 107),Z2408,Z2408⟩,⟨Z3615,(R (R (R Z7741 u28 28) u98 98) u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z405 1),(R Z4770 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1355,(R Z5461 u38 38),Z1355,Z1355⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z6731 u68 68),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3806⟩,⟨⟨(R u7 Z710 7),(R Z4880 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5553 u107 107),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u57 Z2936 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4036 u76 76)⟩,⟨⟨Z917,(R (R Z5145 u38 38) u84 84),Z917,Z917⟩,⟨(R u121 Z2119 121),Z5648,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3352,(R Z7310 u28 28),Z3352,Z3352⟩,Z4344⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4631,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),Z5275,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 Z2493 108),Z5821,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3661⟩,⟨⟨(R u90 Z476 90),(R Z4805 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5479 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2772,(R (R Z6769 u28 28) u68 68),Z2772,Z2772⟩,Z3854⟩,⟨⟨(R u14 Z759 14),(R Z4901 u76 76),(R u14 Z759 14),(R u14 Z759 14)⟩,⟨Z1903,Z5573,Z1903,Z1903⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7072 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R Z4160 u84 84)⟩,⟨⟨(R Z968 u84 84),(R (R Z5163 u84 84) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2200,(R Z5728 u38 38),Z2200,Z2200⟩,⟨Z3422,Z7423,Z3422,Z3422⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4450,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1072,Z5209,Z1072,Z1072⟩,⟨Z2323,(R Z5756 u107 107),Z2323,Z2323⟩,⟨Z3501,(R (R Z7524 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z324 71),Z4688,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,Z5310,Z1228,Z1228⟩,⟨Z2566,Z5855,Z2566,Z2566⟩,Z3735⟩,⟨⟨Z557,(R Z4830 u76 76),Z557,Z557⟩,⟨(R u127 (R u95 Z1589 95) 127),(R Z5510 u38 38),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩,⟨Z2829,(R (R (R Z6843 u28 28) u68 68) u104 104),Z2829,Z2829⟩,Z3914⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R Z5099 u84 84),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7203,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩,Z4214⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4540 u38 38),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1101,Z5230,Z1101,Z1101⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5777,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3572,(R Z7633 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4755 u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5436,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u116 Z2646 116),(R Z6363 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3778⟩,⟨⟨(R u14 Z657 14),(R Z4863 u76 76),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1649,(R Z5539 u38 38),Z1649,Z1649⟩,⟨Z2878,Z6921,Z2878,Z2878⟩,(R (R Z4008 u38 38) u76 76)⟩,⟨⟨Z864,(R Z5120 u84 84),Z864,Z864⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u127 (R u95 Z3257 95) 127),(R Z7251 u28 28),(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩,Z4318⟩⟩,⟨⟨⟨Z158,(R Z4592 u107 107),Z158,Z158⟩,⟨(R u7 Z1132 7),(R Z5261 u38 38),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u127 Z2435 127),(R Z5804 u107 107),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3619,(R (R Z7762 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4775 u76 76) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5466,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2735,(R Z6737 u68 68),Z2735,Z2735⟩,Z3824⟩,⟨⟨(R u7 Z723 7),(R Z4885 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1788 u36 36),Z5559,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2941 57),Z7042,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4122 u84 84)⟩,⟨⟨Z924,(R Z5150 u84 84),Z924,Z924⟩,⟨Z2136,(R Z5711 u38 38),Z2136,Z2136⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩,Z4350⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4650,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1189,Z5285,Z1189,Z1189⟩,⟨(R u57 Z2512 57),Z5826,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨Z497,(R Z4809 u76 76),Z497,Z497⟩,⟨(R Z1471 u31 31),Z5485,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u62 Z2783 62),(R Z6782 u68 68),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3861⟩,⟨⟨(R u14 Z769 14),(R (R Z5062 u38 38) u84 84),(R u14 Z769 14),(R u14 Z769 14)⟩,⟨Z1914,Z5579,Z1914,Z1914⟩,⟨Z3018,Z7096,Z3018,Z3018⟩,(R Z4168 u84 84)⟩,⟨⟨Z982,(R Z5172 u84 84),Z982,Z982⟩,⟨Z2208,(R Z5733 u38 38),Z2208,Z2208⟩,⟨Z3430,Z7441,Z3430,Z3430⟩,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4412,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1038,(R Z5178 u84 84),Z1038,Z1038⟩,⟨(R u108 Z2280 108),(R Z5739 u38 38),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3439,(R (R Z7448 u28 28) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R Z295 u78 78),Z4660,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1200,Z5293,Z1200,Z1200⟩,⟨(R u121 Z2535 121),Z5835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3706⟩,⟨⟨Z512,(R Z4816 u76 76),Z512,Z512⟩,⟨Z1490,Z5491,Z1490,Z1490⟩,⟨(R u126 Z2806 126),(R (R Z6796 u28 28) u68 68),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3868⟩,⟨⟨Z776,(R Z5071 u84 84),Z776,Z776⟩,⟨Z1959,(R (R Z5599 u38 38) u107 107),Z1959,Z1959⟩,⟨(R u57 Z3033 57),Z7173,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4176 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4456,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5215,Z1077,Z1077⟩,⟨Z2339,Z5762,Z2339,Z2339⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z329 71),Z4702,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1233 u84 84),Z5423,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u116 Z2590 116),Z5864,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3753⟩,⟨⟨Z625,(R Z4835 u76 76),Z625,Z625⟩,⟨(R u127 (R u95 Z1598 95) 127),Z5515,(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨(R Z2851 u63 63),Z6888,(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u1 Z830 1),(R (R Z5106 u84 84) u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1995 7),(R Z5617 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z3181 62),(R Z7222 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4554 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,Z5237,Z1112,Z1112⟩,⟨(R u126 Z2386 126),Z5786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3591,(R Z7691 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4761 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 Z1328 90),Z5441,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u116 Z2697 116),(R (R Z6543 u28 28) u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3786⟩,⟨⟨(R u14 Z666 14),(R (R Z4872 u76 76) u107 107),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u1 Z1669 1),Z5545,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R Z2903 u52 52) u64 64),Z6935,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩,(R Z4022 u76 76)⟩,⟨⟨(R u90 Z895 90),(R (R Z5138 u38 38) u84 84),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2095 57),Z5639,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7293,Z3326,Z3326⟩,Z4332⟩⟩,⟨⟨⟨Z194,(R Z4608 u107 107),Z194,Z194⟩,⟨(R u71 Z1158 71),(R Z5266 u38 38),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2463,(R Z5811 u107 107),Z2463,Z2463⟩,Z3639⟩,⟨⟨(R u65 Z431 65),(R Z4781 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 Z1373 95),Z5471,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨Z2758,(R Z6753 u68 68),Z2758,Z2758⟩,Z3830⟩,⟨⟨(R u71 Z742 71),(R Z4891 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1888,Z5564,Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z7055,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4146 u38 38) u84 84)⟩,⟨⟨Z940,(R Z5155 u84 84),Z940,Z940⟩,⟨Z2161,(R (R Z5717 u38 38) u107 107),Z2161,Z2161⟩,⟨Z3380,Z7398,Z3380,Z3380⟩,Z4360⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4430,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1049,(R Z5183 u84 84),Z1049,Z1049⟩,⟨Z2295,(R Z5744 u38 38),Z2295,Z2295⟩,⟨Z3454,Z7490,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z314 7),Z4674,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,Z5300,Z1206,Z1206⟩,⟨(R u121 Z2544 121),Z5841,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4820 u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5497,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨(R u126 Z2813 126),(R Z6818 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3876⟩,⟨⟨Z794,(R Z5092 u84 84),Z794,Z794⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5603 u38 38),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7177,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4514 u38 38),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5222,Z1082,Z1082⟩,⟨(R Z2346 u125 125),Z5768,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3528,Z7587,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z333 71),Z4714,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1250 57),Z5427,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2632,(R Z6193 u28 28),Z2632,Z2632⟩,Z3760⟩,⟨⟨(R Z649 u78 78),(R (R Z4853 u38 38) u76 76),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5532 u38 38),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u127 Z2856 127),Z6903,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R Z3992 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5111 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2023 71),(R Z5622 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z3192 62),(R Z7238 u28 28),(R u62 Z3192 62),(R u62 Z3192 62)⟩,Z4242⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4570,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1121,Z5242,Z1121,Z1121⟩,⟨Z2401,(R Z5793 u107 107),Z2401,Z2401⟩,⟨Z3596,(R (R Z7713 u99 99) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4765 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5458 u38 38),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z6717 u68 68),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩,Z3801⟩,⟨⟨(R u14 Z677 14),(R Z4877 u76 76),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R (R Z1706 u98 98) u99 99),Z5549,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨(R u116 Z2917 116),Z6959,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R Z4031 u76 76)⟩,⟨⟨(R u90 Z908 90),(R (R Z5142 u38 38) u84 84),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2105,Z5644,Z2105,Z2105⟩,⟨Z3339,(R Z7297 u28 28),Z3339,Z3339⟩,Z4338⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4624,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z5271,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5818,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3647⟩,⟨⟨(R u14 Z447 14),(R (R Z4802 u38 38) u76 76),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨(R u90 Z1421 90),(R Z5476 u107 107),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R Z2769 u125 125),(R Z6764 u68 68),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3839⟩,⟨⟨(R u71 Z749 71),(R Z4896 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1899,Z5569,Z1899,Z1899⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z964 u84 84),(R (R Z5160 u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2169,(R (R Z5723 u38 38) u107 107),Z2169,Z2169⟩,⟨Z3386,Z7412,Z3386,Z3386⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4445,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1062,(R Z5188 u84 84),Z1062,Z1062⟩,⟨Z2316,(R Z5750 u38 38),Z2316,Z2316⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z320 71),Z4682,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z5305,Z1222,Z1222⟩,⟨(R u121 Z2551 121),Z5847,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3718⟩,⟨⟨Z547,(R Z4824 u76 76),Z547,Z547⟩,⟨(R u127 (R u95 Z1583 95) 127),Z5503,(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩,⟨Z2821,(R (R (R Z6840 u28 28) u68 68) u98 98),Z2821,Z2821⟩,Z3881⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R Z5096 u84 84),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1977,(R Z5608 u107 107),Z1977,Z1977⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z7192 u28 28),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩,Z4202⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4528 u38 38),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,Z5227,Z1088,Z1088⟩,⟨(R u62 Z2354 62),Z5772,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3546,(R (R Z7592 u28 28) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4751 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5433,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u116 Z2640 116),Z6281,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3764⟩,⟨⟨(R u14 Z654 14),(R (R Z4857 u38 38) u76 76),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u95 Z1637 95),(R Z5536 u38 38),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u127 Z2866 127),Z6918,(R u127 Z2866 127),(R u127 Z2866 127)⟩,(R Z3996 u76 76)⟩,⟨⟨(R u65 Z854 65),(R Z5117 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5629,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7247,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4582,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z5258 u38 38),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2423,(R Z5800 u107 107),Z2423,Z2423⟩,⟨Z3616,(R (R (R Z7743 u28 28) u98 98) u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z415 65),(R Z4771 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z5462 u38 38),Z1361,Z1361⟩,⟨Z2719,(R Z6733 u68 68),Z2719,Z2719⟩,Z3809⟩,⟨⟨(R u7 Z714 7),(R Z4881 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5555 u107 107),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u57 Z2938 57),Z7037,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4038 u76 76)⟩,⟨⟨Z919,(R (R Z5146 u38 38) u84 84),Z919,Z919⟩,⟨(R u121 Z2126 121),Z5650,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3353,Z7320,Z3353,Z3353⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4636,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R Z5277 u107 107),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z5823,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3663⟩,⟨⟨(R u90 Z486 90),(R Z4806 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1464,Z5481,Z1464,Z1464⟩,⟨(R u62 Z2774 62),(R Z6779 u68 68),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3858⟩,⟨⟨(R u14 Z762 14),(R Z5058 u84 84),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨Z1905,Z5574,Z1905,Z1905⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7079,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4162 u84 84)⟩,⟨⟨Z971,(R Z5165 u84 84),Z971,Z971⟩,⟨Z2202,(R Z5729 u38 38),Z2202,Z2202⟩,⟨Z3425,(R Z7434 u28 28),Z3425,Z3425⟩,Z4394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1073,(R Z5211 u38 38),Z1073,Z1073⟩,⟨Z2325,(R Z5757 u107 107),Z2325,Z2325⟩,⟨Z3505,(R Z7525 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z325 71),Z4695,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),Z5418,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2581 u52 52),Z5857,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3737⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4831 u76 76),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1592 95) 127),Z5511,(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2831,(R (R Z6845 u28 28) u68 68),Z2831,Z2831⟩,Z3915⟩,⟨⟨(R u1 Z814 1),(R Z5100 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1987 7),Z5612,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7204,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4544 u38 38),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1102,Z5231,Z1102,Z1102⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5779,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3574,Z7642,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4757 u38 38) u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5437,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2665 u99 99),(R Z6411 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3780⟩,⟨⟨(R u14 Z658 14),(R Z4864 u76 76),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5540 u38 38),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2888,(R Z6922 u28 28),Z2888,Z2888⟩,(R Z4010 u76 76)⟩,⟨⟨Z868,(R Z5121 u84 84),Z868,Z868⟩,⟨(R u57 Z2086 57),Z5634,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R Z7252 u28 28) u104 104),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,Z4320⟩⟩,⟨⟨⟨Z162,(R Z4594 u107 107),Z162,Z162⟩,⟨(R u7 Z1135 7),(R Z5262 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u127 Z2437 127),(R Z5805 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3620⟩,⟨⟨(R u65 Z424 65),(R Z4777 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5467,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2740,(R (R Z6738 u28 28) u68 68),Z2740,Z2740⟩,Z3825⟩,⟨⟨(R u71 Z733 71),(R Z4886 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1790 u36 36),Z5560,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u57 Z2942 57),(R Z7043 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4130 u84 84)⟩,⟨⟨Z926,(R Z5151 u84 84),Z926,Z926⟩,⟨Z2141,(R Z5712 u38 38),Z2141,Z2141⟩,⟨Z3372,(R Z7343 u28 28),Z3372,Z3372⟩,Z4352⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4652,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1191,Z5288,Z1191,Z1191⟩,⟨(R u57 Z2515 57),Z5828,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3690⟩,⟨⟨Z499,(R Z4810 u76 76),Z499,Z499⟩,⟨Z1472,Z5486,Z1472,Z1472⟩,⟨(R u62 Z2787 62),(R (R Z6783 u28 28) u68 68),(R u62 Z2787 62),(R u62 Z2787 62)⟩,Z3862⟩,⟨⟨(R u14 Z770 14),(R Z5063 u84 84),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨Z1919,Z5581,Z1919,Z1919⟩,⟨(R u57 Z3020 57),(R Z7097 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5173 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2209,(R Z5734 u38 38),Z2209,Z2209⟩,⟨Z3432,Z7443,Z3432,Z3432⟩,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4414,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1041,(R Z5179 u84 84),Z1041,Z1041⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z5740 u38 38),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3446,(R Z7450 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z296,Z4662,Z296,Z296⟩,⟨Z1201,Z5295,Z1201,Z1201⟩,⟨(R u121 Z2538 121),Z5838,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨Z514,(R (R Z4817 u76 76) u107 107),Z514,Z514⟩,⟨(R (R Z1498 u94 94) u125 125),Z5492,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u126 Z2807 126),(R Z6806 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3873⟩,⟨⟨Z777,(R Z5088 u84 84),Z777,Z777⟩,⟨Z1960,(R Z5600 u38 38),Z1960,Z1960⟩,⟨(R u57 Z3034 57),Z7174,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4458,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1078,Z5216,Z1078,Z1078⟩,⟨(R Z2342 u125 125),Z5764,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z330 71),Z4704,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),Z5424,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u116 Z2599 116),Z5866,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3756⟩,⟨⟨Z644,(R Z4836 u76 76),Z644,Z644⟩,⟨(R u95 Z1600 95),Z5517,(R u95 Z1600 95),(R u95 Z1600 95)⟩,⟨Z2852,Z6889,Z2852,Z2852⟩,(R Z3982 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z5107 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),(R Z5618 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z3183 62),Z7224,(R u62 Z3183 62),(R u62 Z3183 62)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4558,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,Z5239,Z1114,Z1114⟩,⟨(R u126 Z2388 126),(R Z5790 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3593,(R (R Z7692 u28 28) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4762 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5454 u38 38),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R Z6567 u28 28),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩,Z3787⟩,⟨⟨(R u14 Z667 14),(R (R Z4873 u76 76) u107 107),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u1 Z1672 1),Z5546,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z6936 u28 28),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩,(R Z4024 u76 76)⟩,⟨⟨Z897,(R (R (R Z5139 u38 38) u84 84) u107 107),Z897,Z897⟩,⟨(R u57 Z2099 57),Z5640,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3327,Z7294,Z3327,Z3327⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4612 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z5268 u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2469,(R Z5812 u107 107),Z2469,Z2469⟩,Z3642⟩,⟨⟨Z436,(R Z4782 u76 76),Z436,Z436⟩,⟨(R u95 Z1378 95),(R Z5473 u107 107),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨Z2761,(R (R Z6754 u28 28) u68 68),Z2761,Z2761⟩,Z3833⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z4892 u76 76),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R Z1893 u38 38),Z5566,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2955 121),Z7056,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4148 u38 38) u84 84)⟩,⟨⟨Z943,(R (R Z5157 u84 84) u107 107),Z943,Z943⟩,⟨(R Z2162 u44 44),(R (R Z5719 u38 38) u107 107),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3382,Z7399,Z3382,Z3382⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4434 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1053,(R Z5184 u84 84),Z1053,Z1053⟩,⟨Z2300,(R Z5745 u38 38),Z2300,Z2300⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z317 7),Z4675,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1210,Z5301,Z1210,Z1210⟩,⟨(R u121 Z2547 121),Z5843,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4821 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u62 Z1515 62),Z5499,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u126 Z2815 126),(R (R Z6829 u28 28) u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3877⟩,⟨⟨Z804,(R (R Z5093 u84 84) u107 107),Z804,Z804⟩,⟨(R Z1974 u104 104),(R Z5604 u38 38),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7178 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4516 u38 38),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,(R Z5224 u38 38),Z1084,Z1084⟩,⟨(R Z2347 u125 125),Z5769,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3531,(R (R Z7589 u28 28) u98 98),Z3531,Z3531⟩⟩,⟨⟨Z334,Z4716,Z334,Z334⟩,⟨(R u57 Z1251 57),Z5428,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2634 u52 52),(R Z6195 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3761⟩,⟨⟨(R Z650 u78 78),(R (R Z4854 u38 38) u76 76),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1630 u31 31) u64 64),(R (R Z5533 u38 38) u107 107),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R u127 Z2859 127),Z6905,(R u127 Z2859 127),(R u127 Z2859 127)⟩,(R Z3993 u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z5112 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2038,(R Z5623 u107 107),Z2038,Z2038⟩,⟨(R u62 Z3193 62),(R Z7241 u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩,Z4244⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4571,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1123 u94 94),Z5243,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2402,(R Z5794 u107 107),Z2402,Z2402⟩,⟨Z3613,(R Z7717 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4766 u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5459 u38 38),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z6719 u68 68),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z3803⟩,⟨⟨Z705,(R Z4878 u76 76),Z705,Z705⟩,⟨Z1720,(R Z5551 u107 107),Z1720,Z1720⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6961 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4032 u76 76)⟩,⟨⟨(R u90 Z910 90),(R (R Z5143 u38 38) u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2115 121),Z5645,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3341,Z7308,Z3341,Z3341⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4627,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),Z5273,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2481 108),Z5819,(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3649⟩,⟨⟨(R u14 Z453 14),(R Z4803 u76 76),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u90 Z1424 90),(R Z5477 u107 107),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R Z2770 u125 125),(R Z6765 u68 68),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3840⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z4898 u76 76),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1900,Z5570,Z1900,Z1900⟩,⟨(R u121 Z2962 121),Z7070,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4155 u84 84) u107 107)⟩,⟨⟨(R Z966 u84 84),(R (R Z5161 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 Z2175 108),(R Z5726 u38 38),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3388,(R Z7413 u28 28),Z3388,Z3388⟩,(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4446,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1067,(R Z5190 u84 84),Z1067,Z1067⟩,⟨Z2318,(R Z5754 u107 107),Z2318,Z2318⟩,⟨Z3498,(R Z7514 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z321 71),Z4684,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,Z5307,Z1223,Z1223⟩,⟨Z2556,Z5848,Z2556,Z2556⟩,Z3719⟩,⟨⟨Z548,(R (R Z4827 u38 38) u76 76),Z548,Z548⟩,⟨(R u127 (R u95 Z1586 95) 127),Z5504,(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩,⟨Z2825,(R (R (R Z6841 u28 28) u68 68) u99 99),Z2825,Z2825⟩,(R Z3895 u76 76)⟩,⟨⟨(R Z808 u78 78),(R Z5097 u84 84),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u7 Z1981 7),Z5609,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7194 u98 98),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4210 u38 38)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4532 u38 38),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1098,Z5228,Z1098,Z1098⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5774,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3547,(R Z7594 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4753 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5434 u107 107),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u116 Z2643 116),Z6305,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3775⟩,⟨⟨(R u14 Z655 14),(R Z4861 u76 76),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u95 Z1638 95),(R Z5537 u38 38),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u127 Z2868 127),Z6919,(R u127 Z2868 127),(R u127 Z2868 127)⟩,(R Z3998 u76 76)⟩,⟨⟨(R u65 Z856 65),(R (R Z5118 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2055 u36 36),Z5630,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u127 (R u95 Z3255 95) 127),(R (R Z7249 u28 28) u98 98),(R u127 (R u95 Z3255 95) 127),(R u127 (R u95 Z3255 95) 127)⟩,Z4314⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4584,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),(R (R Z5259 u38 38) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2425 u63 63),(R Z5802 u107 107),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3617,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4773 u38 38) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5464 u107 107),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2725,(R Z6734 u68 68),Z2725,Z2725⟩,Z3818⟩,⟨⟨(R u7 Z716 7),(R Z4883 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1779,(R Z5556 u107 107),Z1779,Z1779⟩,⟨(R u57 Z2939 57),Z7038,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4042 u76 76)⟩,⟨⟨Z921,(R (R Z5148 u84 84) u107 107),Z921,Z921⟩,⟨(R u121 Z2128 121),(R Z5709 u38 38),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩,Z4347⟩⟩,⟨⟨⟨Z247,Z4642,Z247,Z247⟩,⟨Z1182,(R Z5278 u107 107),Z1182,Z1182⟩,⟨Z2507,Z5824,Z2507,Z2507⟩,Z3665⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4807 u76 76),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R Z1469 u31 31),Z5482,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u62 Z2777 62),(R Z6780 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3859⟩,⟨⟨Z764,(R Z5059 u84 84),Z764,Z764⟩,⟨Z1908,Z5575,Z1908,Z1908⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7082,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4164 u84 84)⟩,⟨⟨Z973,(R Z5166 u84 84),Z973,Z973⟩,⟨Z2204,(R Z5730 u38 38),Z2204,Z2204⟩,⟨Z3427,(R Z7437 u99 99),Z3427,Z3427⟩,Z4396⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4453,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1074,Z5212,Z1074,Z1074⟩,⟨Z2330,(R Z5758 u107 107),Z2330,Z2330⟩,⟨Z3510,(R (R Z7526 u28 28) u104 104),Z3510,Z3510⟩⟩,⟨⟨(R u71 Z326 71),Z4696,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1230 u84 84),(R Z5420 u38 38),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2582 u52 52),Z5858,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3738⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4832 u76 76),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5512 u107 107),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2832,(R (R Z6847 u28 28) u68 68),Z2832,Z2832⟩,Z3918⟩,⟨⟨(R u1 Z823 1),(R Z5102 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1990 7),Z5613,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7205 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4545 u38 38),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1103,Z5232,Z1103,Z1103⟩,⟨(R u126 Z2377 126),Z5781,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3575,(R Z7646 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4758 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1316 90),Z5438,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u116 Z2693 116),(R Z6455 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3782⟩,⟨⟨(R u14 Z663 14),(R Z4865 u76 76),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u1 Z1663 1),(R Z5542 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2894,Z6932,Z2894,Z2894⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨Z877,(R Z5123 u84 84),Z877,Z877⟩,⟨(R u57 Z2089 57),Z5635,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3317,(R Z7254 u28 28),Z3317,Z3317⟩,(R Z4326 u38 38)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4598 u107 107),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u7 Z1139 7),(R Z5263 u38 38),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u127 Z2441 127),(R Z5807 u107 107),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3632⟩,⟨⟨(R u65 Z427 65),(R Z4778 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1366 u28 28) u31 31),Z5468,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2741,(R Z6745 u68 68),Z2741,Z2741⟩,Z3827⟩,⟨⟨(R u71 Z736 71),(R Z4887 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,Z5561,Z1791,Z1791⟩,⟨(R u57 Z2943 57),Z7050,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4132 u84 84)⟩,⟨⟨Z932,(R Z5152 u84 84),Z932,Z932⟩,⟨(R Z2157 u44 44),(R Z5713 u38 38),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3373,(R Z7346 u99 99),Z3373,Z3373⟩,Z4354⟩⟩,⟨⟨⟨Z289,Z4654,Z289,Z289⟩,⟨Z1193,Z5289,Z1193,Z1193⟩,⟨(R u57 Z2518 57),Z5830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨Z500,(R Z4811 u76 76),Z500,Z500⟩,⟨(R u95 Z1484 95),Z5488,(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u62 Z2790 62),(R Z6790 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3863⟩,⟨⟨(R u14 Z771 14),(R Z5065 u84 84),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨Z1920,Z5582,Z1920,Z1920⟩,⟨(R u57 Z3021 57),(R Z7118 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4171 u84 84)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5174 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2210 u44 44),(R Z5735 u38 38),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3433,(R (R Z7445 u28 28) u98 98),Z3433,Z3433⟩,Z4406⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26413 ok26413)
