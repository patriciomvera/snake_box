import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s18844 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119859653820480) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 1044957168468213768) (lf 26940786663433) (lf 26940786663433)) (lf 1008921229322190992) (lf 3162411)) (node (node (lf 112711552966797) (lf 1008922877246570580) (lf 112711552966797) (lf 112711552966797)) (node (lf 62125695672361) (lf 7674593216869081333786) (lf 62125695672361) (lf 62125695672361)) (lf 122610245066907) (lf 92368037019688)) (node (node (lf 14295408773) (lf 8265105231896812109908) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 1044957172494745668) (lf 12819325111) (lf 12819325111)) (lf 15638257891) (lf 123154362826848)) (node (node (lf 6375596059) (lf 6124994647185017716744) (lf 6375596059) (lf 6375596059)) (lf 12101460473106039095364) (lf 132507057660081) (lf 7896071247040891846696))) (node (node (node (lf 1335443) (lf 119860995997780) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957412) (lf 7305649320498383061004) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 186922882998292) (lf 3547567)) (node (node (lf 1695883) (lf 15704997988) (lf 1695883) (lf 1695883)) (node (lf 132504104607913) (lf 7674737335355692335136) (lf 132504104607913) (lf 132504104607913)) (lf 14832803997) (lf 116560447496276)) (node (node (lf 14563860629) (lf 1117021364810612822) (lf 14563860629) (lf 14563860629)) (lf 12953452704) (lf 136904835915945) (lf 100066027929628)) (node (node (lf 10805829789) (lf 6493974564656153624584) (lf 10805829789) (lf 10805829789)) (lf 1679437) (lf 2023607) (lf 7896161319033439420456))) (node (node (node (lf 11074117765) (lf 1117015865104990304) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 7674539170375017906196) (lf 1417261) (lf 1417261)) (lf 118211661586583) (lf 3359063)) (node (node (lf 9731940489) (lf 1035933474257403968) (lf 9731940489) (lf 9731940489)) (node (lf 12013838485) (lf 7969786164642314584102) (lf 12013838485) (lf 12013838485)) (lf 14967038159) (lf 14631256203)) (node (node (lf 1270031589404983306) (lf 107762474844186) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 55530505183301) (lf 16175177933) (lf 9150548916650155622428)) (node (node (lf 11208532131) (lf 6494001586253917896712) (lf 11208532131) (lf 11208532131)) (lf 8707800064226900869260) (lf 3227907) (lf 128655075672108))) (node (node (node (lf 11342585993) (lf 116560715481160) (lf 11342585993) (lf 11342585993)) (node (lf 3288719403) (lf 6494001593950499291158) (lf 3288719403) (lf 3288719403)) (lf 66526963769429) (lf 3441009)) (node (node (lf 10403094675) (lf 123159932829768) (lf 10403094675) (lf 10403094675)) (node (lf 105015911276715) (lf 7674728336952530599984) (lf 105015911276715) (lf 105015911276715)) (lf 1013431976714764448) (lf 119860995612756)) (node (node (lf 88521223397525) (lf 5460866824533992112136) (lf 88521223397525) (lf 88521223397525)) (lf 127008023109831) (lf 1925327) (lf 1008906383364194344)) (node (node (lf 11342749829) (lf 1044931879700398088) (lf 11342749829) (lf 11342749829)) (lf 1695947) (lf 3227927) (lf 1053965469650518060)))) (node (node (node (node (lf 548883) (lf 1116998272918945856) (lf 548883) (lf 548883)) (node (lf 2751766537) (lf 7231817308207136849932) (lf 2751766537) (lf 2751766537)) (lf 14430150867) (lf 3211569)) (node (node (lf 7527046286980976582794) (lf 1117009268303659092) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 91882494649641645491159056) (lf 1044953871141240858) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 999920078253867162) (lf 1008898684568207400)) (node (node (lf 1237015) (lf 119860995326036) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1044949476047454278) (lf 12819292319) (lf 12819292319)) (lf 15638257831) (lf 126452897726564)) (node (node (lf 10805829783) (lf 7674521149379438624776) (lf 10805829783) (lf 10805829783)) (lf 120410416455883) (lf 2023635) (lf 8855301938875533361192))) (node (node (node (lf 872488965) (lf 1080980471016194132) (lf 872488965) (lf 872488965)) (node (lf 1044931881915941000) (lf 7674611223571009454092) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 119311307415701) (lf 3457353)) (node (node (lf 1433759) (lf 136355146842232) (lf 1433759) (lf 1433759)) (node (lf 8855234388183685070992) (lf 6494001601647080685604) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 53332690001951) (lf 123157517230176)) (node (node (lf 10805747849) (lf 136355147104376) (lf 10805747849) (lf 10805747849)) (lf 13356277955) (lf 131957033582760) (lf 119859250954268)) (node (node (lf 12953329821) (lf 7674566185375712411656) (lf 12953329821) (lf 12953329821)) (lf 44535388872717) (lf 2039929) (lf 8855392010868080934952))) (node (node (node (lf 13221798021) (lf 128658296979558) (lf 13221798021) (lf 13221798021)) (node (lf 26941055082509) (lf 7674638249566820237332) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061571222) (lf 3440993)) (node (node (lf 10805715081) (lf 1080976068271767624) (lf 10805715081) (lf 10805715081)) (node (lf 1343636) (lf 7969876236634862157862) (lf 1343636) (lf 1343636)) (lf 53332690018337) (lf 136351925231736)) (node (node (lf 120409073901723) (lf 107763951239216) (lf 120409073901723) (lf 120409073901723)) (lf 117111747289221) (lf 16175161575) (lf 819749701456068648)) (node (node (lf 11476983971) (lf 7674593206973476683784) (lf 11476983971) (lf 11476983971)) (lf 1695823) (lf 3211529) (lf 128655344107564))) (node (node (node (lf 352267) (lf 12483067976) (lf 352267) (lf 352267)) (node (lf 11879702699) (lf 1044931880639922198) (lf 11879702699) (lf 11879702699)) (lf 136904298930391) (lf 3252619)) (node (node (lf 12013723795) (lf 128657893621832) (lf 12013723795) (lf 12013723795)) (node (lf 104466155454634) (lf 1044943977012838448) (lf 104466155454634) (lf 104466155454634)) (lf 15772475619) (lf 1035944471588290644)) (node (node (lf 88521223348365) (lf 6124949611188743929864) (lf 88521223348365) (lf 88521223348365)) (lf 1035945575865442438) (lf 1080992568866095278) (lf 1080963977402253352)) (node (node (lf 88859811084653856798556166) (lf 7305793433487435923464) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1712209) (lf 3244315) (lf 9150666019036560490540)))) (node (node (node (node (lf 1204357) (lf 123157516910664) (lf 1204357) (lf 1204357)) (node (lf 128104447402149) (lf 1044919785340747788) (lf 128104447402149) (lf 128104447402149)) (lf 14698602707) (lf 3227961)) (node (node (lf 81605370723245044590002182) (lf 123159933567072) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 1044926383752790048) (lf 132504104607919) (lf 132504104607919)) (lf 15101305051) (lf 1080956278606266408)) (node (node (lf 10256777031044682629126) (lf 1080980466318475348) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4362592289) (lf 1044953874765119568) (lf 4362592289) (lf 4362592289)) (lf 15504007335) (lf 131957099946096)) (node (node (lf 12819095707) (lf 6125012661583527231496) (lf 12819095707) (lf 12819095707)) (lf 129206509461699) (lf 1728691) (lf 92365688209448))) (node (node (node (lf 1409392645) (lf 117659958804566) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 7969786150348663422988) (lf 129204361732267) (lf 129204361732267)) (lf 1761367) (lf 3391821)) (node (node (lf 1187857) (lf 8265096213702441074752) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1044926384021225508) (lf 1499315) (lf 1499315)) (lf 15101321431) (lf 126456052113510)) (node (node (lf 87970997764232) (lf 9150666047623862812768) (lf 87970997764232) (lf 87970997764232)) (lf 13624729795) (lf 15906726059) (lf 7527136358968959959068)) (node (node (lf 12953329809) (lf 6493992579054663139336) (lf 12953329809) (lf 12953329809)) (lf 121510062301387) (lf 16712122584) (lf 1053965469382082600))) (node (node (node (lf 581639) (lf 918839889582719040) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 7674737328758622568468) (lf 95119232770189) (lf 95119232770189)) (lf 1777753) (lf 3375461)) (node (node (lf 14027071633) (lf 1008922871206674504) (lf 14027071633) (lf 14027071633)) (node (lf 1107989974220161190) (lf 1044949473899970598) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 123710025212121) (lf 14630838344)) (node (node (lf 8043618172539944263818) (lf 118760409858116) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 116561454579844) (lf 1974503) (lf 774711501595705384)) (node (node (lf 15235113123) (lf 7674611221371986198536) (lf 15235113123) (lf 15235113123)) (lf 6375989323) (lf 3178765) (lf 128654403764268))) (node (node (node (lf 1400971) (lf 954875283671515212) (lf 1400971) (lf 1400971)) (node (lf 11745452199) (lf 7674737329858134196246) (lf 11745452199) (lf 11745452199)) (lf 15101272277) (lf 3473785)) (node (node (lf 1243008891726479364) (lf 136355146301512) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1564735) (lf 7674737351848366751806) (lf 1564735) (lf 1564735)) (lf 15772442787) (lf 1117009265149542484)) (node (node (lf 990879889489084556) (lf 7674476113383164837896) (lf 990879889489084556) (lf 990879889489084556)) (lf 40136939708425) (lf 202317723467824) (lf 1008908582387449896)) (node (node (lf 6715398561535624495238) (lf 7674737322161552801800) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62128917192777) (lf 3440925) (lf 116560716283988)))) (node (node (node (node (lf 1335431) (lf 954875283403079756) (lf 1335431) (lf 1335431)) (node (lf 128104984289445) (lf 7305631306099873546252) (lf 128104984289445) (lf 128104984289445)) (lf 14698569875) (lf 3350935)) (node (node (lf 1433745) (lf 136354073100408) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 8191147090228696973344) (lf 106114751766673) (lf 106114751766673)) (lf 15101305045) (lf 105565331185728)) (node (node (lf 14429905047) (lf 9150666041026793046100) (lf 14429905047) (lf 14429905047)) (lf 106115624206496) (lf 135805189808295) (lf 7527028272577902870556)) (node (node (lf 14966841503) (lf 1044919785072312328) (lf 14966841503) (lf 14966841503)) (lf 8634004080183119200394) (lf 16712130775) (lf 8265060171711282511912))) (node (node (node (lf 10000343173) (lf 15705260214) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 7674737324360576057356) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 122610110881991) (lf 3424597)) (node (node (lf 5435957261) (lf 119859653148736) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 1044953871812329508) (lf 12550856883) (lf 12550856883)) (lf 14967070935) (lf 136351656763512)) (node (node (lf 118757994430600) (lf 81373255860236) (lf 118757994430600) (lf 118757994430600)) (lf 15235375299) (lf 1062978719843958954) (lf 8855301932278463594524)) (node (node (lf 8265006124671624773776) (lf 7674584199774221926408) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 121510062301325) (lf 2023615) (lf 1116985074618499112))) (node (node (node (lf 1630343) (lf 105565599334464) (lf 1630343) (lf 1630343)) (node (lf 1062946280693907620) (lf 6493974572352735019030) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 53332287348809) (lf 3506533)) (node (node (lf 1543675923) (lf 119861129429064) (lf 1543675923) (lf 1543675923)) (node (lf 8120705065) (lf 7674728333653995716650) (lf 8120705065) (lf 8120705065)) (lf 123710025113761) (lf 954875280248963148)) (node (node (lf 18143888236557) (lf 118761215164496) (lf 18143888236557) (lf 18143888236557)) (lf 98531217821735768159698950) (lf 1974447) (lf 100066833006632)) (node (node (lf 10773096719422698307588) (lf 7453277314084833198088) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14966989007) (lf 3244303) (lf 1053958872580653100))) (node (node (node (lf 80999653353768227677749252) (lf 1080976073238118476) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433767) (lf 7674566195271317061658) (lf 1433767) (lf 1433767)) (lf 122610379350227) (lf 3416479)) (node (node (lf 14295408787) (lf 9150593979034708475980) (lf 14295408787) (lf 14295408787)) (node (lf 12953575611) (lf 1044943978355015748) (lf 12953575611) (lf 12953575611)) (lf 195719848296484) (lf 1117010364661170262)) (node (node (lf 2214846487) (lf 7674512142180183867400) (lf 2214846487) (lf 2214846487)) (lf 48933703852101) (lf 16175145169) (lf 1116994973444538408)) (node (node (lf 8486322024707295297670) (lf 7969930263337716285448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 123709085556881) (lf 3162407) (lf 15704998070))))) (node (node (node (node (node (lf 286725) (lf 105565330899008) (lf 286725) (lf 286725)) (node (lf 2751782921) (lf 7305577262904345001996) (lf 2751782921) (lf 2751782921)) (lf 1080978823360118928) (lf 3244331)) (node (node (lf 6346382602072256233604) (lf 116560715612244) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 1044926383350136858) (lf 62126769446957) (lf 62126769446957)) (lf 122610245001371) (lf 954855489039663144)) (node (node (lf 1745045) (lf 963886875201421396) (lf 1745045) (lf 1745045)) (node (lf 12819325103) (lf 7674755370644922777670) (lf 12819325103) (lf 12819325103)) (lf 128108608643271) (lf 128657893974112)) (node (node (lf 4228112407) (lf 6272568599774962565128) (lf 4228112407) (lf 4228112407)) (lf 1663051) (lf 132506789224625) (lf 8265006128515753967656))) (node (node (node (lf 1597587) (lf 1008922876978135124) (lf 1597587) (lf 1597587)) (node (lf 8560081976655523119240) (lf 7969732107153134878732) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1531272257522401300) (lf 3162439)) (node (node (lf 1302663) (lf 131953878499428) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 1044943975939096608) (lf 132504104607889) (lf 132504104607889)) (lf 14832738461) (lf 117659959091286)) (node (node (lf 10805764233) (lf 128657894621280) (lf 10805764233) (lf 10805764233)) (lf 1597507) (lf 136905372803241) (lf 1080963976596946972)) (node (node (lf 12953329823) (lf 7231844327605877866504) (lf 12953329823) (lf 12953329823)) (lf 44535388921925) (lf 16577781975) (lf 8265096200508301541416))) (node (node (node (lf 13221601413) (lf 15704965220) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 7231844334202947633172) (lf 26941055131685) (lf 26941055131685)) (lf 135804116066455) (lf 3318163)) (node (node (lf 10805715085) (lf 1080969471202197568) (lf 10805715085) (lf 10805715085)) (node (lf 1458340) (lf 1044931881713664038) (lf 1458340) (lf 1458340)) (lf 14967038111) (lf 12483354724)) (node (node (lf 120407194837147) (lf 118757591285786) (lf 120407194837147) (lf 120407194837147)) (lf 55531042054213) (lf 16175177901) (lf 1080983767806246940)) (node (node (lf 11476967587) (lf 7231871349203642138632) (lf 11476967587) (lf 11476967587)) (lf 8707854109071898132620) (lf 3482023) (lf 102266124697644))) (node (node (node (lf 756683911430455428) (lf 117660227125320) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719399) (lf 7674593214670058078230) (lf 3288719399) (lf 3288719399)) (lf 66526426865737) (lf 3457393)) (node (node (lf 12013707411) (lf 15705260104) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276699) (lf 7969876242132420296752) (lf 105015911276699) (lf 105015911276699)) (lf 1013431976714698912) (lf 1008922873824018516)) (node (node (lf 88521223397517) (lf 5534653800828964536328) (lf 88521223397517) (lf 88521223397517)) (lf 963883583311200390) (lf 1925295) (lf 100066833236008)) (node (node (lf 11611185285) (lf 7231979435594699227144) (lf 11611185285) (lf 11611185285)) (lf 14966972615) (lf 3277079) (lf 8855446056262632734764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116560447045704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670217) (lf 7305604284502109274124) (lf 3288670217) (lf 3288670217)) (lf 14698586323) (lf 3244337)) (node (node (lf 7527046286980775231620) (lf 119861130248278) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318524526761) (lf 6125057710773940551712) (lf 97318524526761) (lf 97318524526761)) (lf 999920078253801626) (lf 92368037249064)) (node (node (lf 1252017190627065862) (lf 1008922871475208276) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 7084410014100092207262) (lf 1044953874094030918) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 135805324288199) (lf 15704612964)) (node (node (lf 12819112095) (lf 1044917586049024008) (lf 12819112095) (lf 12819112095)) (lf 120410282221763) (lf 2023603) (lf 9150449844055423057960))) (node (node (node (lf 1409359877) (lf 1117009268035223636) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 7969759128750899150860) (lf 1400875) (lf 1400875)) (lf 990910679573217428) (lf 3490121)) (node (node (lf 1695903) (lf 1117024661466447984) (lf 1695903) (lf 1695903)) (node (lf 8855301943827497320592) (lf 7231871364596804927524) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 123710025195735) (lf 123157517262944)) (node (node (lf 14563942549) (lf 1117024663613931632) (lf 14563942549) (lf 14563942549)) (lf 13624713411) (lf 136355080093864) (lf 102265051185180)) (node (node (lf 15100813469) (lf 8191075019440519381000) (lf 15100813469) (lf 15100813469)) (lf 1495239061920104516) (lf 25233924184) (lf 9150539916047970631720))) (node (node (node (lf 73735) (lf 131957100298352) (lf 73735) (lf 73735)) (node (lf 1351106279510458404) (lf 7305793440084505690132) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 9076770979996205891734) (lf 3473761)) (node (node (lf 11879456905) (lf 1117004865827602504) (lf 11879456905) (lf 11879456905)) (node (lf 105015642841239) (lf 7674737338654227218470) (lf 105015642841239) (lf 105015642841239)) (lf 1585320401457315920) (lf 112159246352456)) (node (node (lf 120409073868947) (lf 15570698288) (lf 120409073868947) (lf 120409073868947)) (lf 116561924366530) (lf 1974507) (lf 7084324435803647606824)) (node (node (lf 12013854883) (lf 7969741112153366380552) (lf 12013854883) (lf 12013854883)) (lf 5436465227) (lf 3227913) (lf 1116994973712973868))) (node (node (node (lf 614411) (lf 15704997960) (lf 614411) (lf 614411)) (node (lf 11879702695) (lf 7305793441184017317910) (lf 11879702695) (lf 11879702695)) (lf 15101272279) (lf 3408249)) (node (node (lf 12013756563) (lf 1117015860944044104) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 1044953872617635888) (lf 104466155454618) (lf 104466155454618)) (lf 15504007363) (lf 128657088667732)) (node (node (lf 121506572181645) (lf 6493884492663606050824) (lf 121506572181645) (lf 121506572181645)) (lf 8486466157489704943750) (lf 1974385) (lf 102265856262184)) (node (node (lf 100616656707747) (lf 7674728314962298044424) (lf 100616656707747) (lf 100616656707747)) (lf 53331750395977) (lf 3277083) (lf 105565600006208)))) (node (node (node (node (lf 1335429) (lf 12214632520) (lf 1335429) (lf 1335429)) (node (lf 97318121824393) (lf 6051252709085342334988) (lf 97318121824393) (lf 97318121824393)) (lf 14430134467) (lf 3277113)) (node (node (lf 1187979) (lf 14631256164) (lf 1187979) (lf 1187979)) (node (lf 106114751766697) (lf 7231916398394055458848) (lf 106114751766697) (lf 106114751766697)) (lf 14832853205) (lf 1116985075625295912)) (node (node (lf 12282159251) (lf 1117009263874310228) (lf 12282159251) (lf 12282159251)) (node (lf 4362477601) (lf 1044957173300052048) (lf 4362477601) (lf 4362477601)) (lf 127008828350631) (lf 6346436651858344083484)) (node (node (lf 14966579355) (lf 6272586614173472079880) (lf 14966579355) (lf 14966579355)) (lf 129207314800843) (lf 135255098540210) (lf 128654135328808))) (node (node (node (lf 2483134469) (lf 128657223237718) (lf 2483134469) (lf 2483134469)) (node (lf 129205167038635) (lf 1044931879968833548) (lf 129205167038635) (lf 129205167038635)) (lf 52232641372183) (lf 3490125)) (node (node (lf 1140957193) (lf 954868680830386240) (lf 1140957193) (lf 1140957193)) (node (lf 1532083) (lf 7969759141945038684196) (lf 1532083) (lf 1532083)) (lf 15101321423) (lf 15704965255)) (node (node (lf 972865490509791368) (lf 131957099724900) (lf 972865490509791368) (lf 972865490509791368)) (lf 14161600707) (lf 15772442827) (lf 7822284264148849655836)) (node (node (lf 15100813457) (lf 7231862342004387381256) (lf 15100813457) (lf 15100813457)) (lf 130306155323595) (lf 16712007896) (lf 8855446054063609479208))) (node (node (node (lf 1122439) (lf 954868686601748544) (lf 1122439) (lf 1122439)) (node (lf 97318390243469) (lf 1044943975133790228) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348821) (lf 3391845)) (node (node (lf 14027202705) (lf 128657088217160) (lf 14027202705) (lf 14027202705)) (node (lf 1107989974220161174) (lf 1044953871946547238) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025212113) (lf 123154362794056)) (node (node (lf 8043618171440365453450) (lf 15570862148) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 116561924366468) (lf 16175128783) (lf 9150359772062875484200)) (node (node (lf 8338730055520019054755) (lf 1044928581165465608) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6375989319) (lf 3195149) (lf 1053954474534076460))) (node (node (node (lf 1663115) (lf 119860459159628) (lf 1663115) (lf 1663115)) (node (lf 12819226795) (lf 1044953870872805398) (lf 12819226795) (lf 12819226795)) (lf 16711885013) (lf 3506553)) (node (node (lf 1220755) (lf 8855392030659290234956) (lf 1220755) (lf 1220755)) (node (lf 1432179870104141854) (lf 1044953873557159998) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 1053968771877191842) (lf 119861129830486)) (node (node (lf 990878240020267148) (lf 1044912088490803208) (lf 990878240020267148) (lf 990878240020267148)) (lf 48933703852103) (lf 202317723467824) (lf 102265856491560)) (node (node (lf 8486285992611741450374) (lf 7969885227341442498568) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 123709085573325) (lf 3211553) (lf 14631256246)))) (node (node (node (node (lf 1597575) (lf 112162400665676) (lf 1597575) (lf 1597575)) (node (lf 128104447385737) (lf 7674566187574735667212) (lf 128104447385737) (lf 128104447385737)) (lf 8043744303020015894674) (lf 3408193)) (node (node (lf 1695889) (lf 123157785378912) (lf 1695889) (lf 1695889)) (node (lf 132504104607917) (lf 7305793446681575456800) (lf 132504104607917) (lf 132504104607917)) (lf 15101305037) (lf 12214919240)) (node (node (lf 7896026205551422750854) (lf 1053965472469090390) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12953567408) (lf 9076843046387410583718) (lf 8264898035527627112476)) (node (node (lf 1318945) (lf 6051252706886319079432) (lf 1318945) (lf 1318945)) (lf 8634058124478226456714) (lf 16712130743) (lf 918826689671823400))) (node (node (node (lf 11074084997) (lf 123157516943456) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 1044953870201716748) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 122610110881943) (lf 3473749)) (node (node (lf 2214731785) (lf 1117012567241195584) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 7674611237864660615206) (lf 12282388627) (lf 12282388627)) (lf 122610245099679) (lf 12483354696)) (node (node (lf 1269787) (lf 118756651761676) (lf 1269787) (lf 1269787)) (lf 8338874188302428700867) (lf 16175177963) (lf 8265060165114212745244)) (node (node (lf 2617548835) (lf 8191093033839028895752) (lf 2617548835) (lf 2617548835)) (lf 121509793800333) (lf 16577716415) (lf 1080992564704575528))) (node (node (node (lf 9740061023700435124228) (lf 128655746875456) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062946280693907596) (lf 7231844335302459260950) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526963769431) (lf 3359079)) (node (node (lf 1812111379) (lf 1008923970718318664) (lf 1812111379) (lf 1812111379)) (node (lf 20938489896) (lf 7674737340853250474026) (lf 20938489896) (lf 20938489896)) (lf 123709890961617) (lf 112159246549068)) (node (node (lf 15944730714125) (lf 122059750096976) (lf 15944730714125) (lf 15944730714125)) (lf 118211393151171) (lf 1925351) (lf 954863187835650088)) (node (node (lf 11342749859) (lf 7674638242969750470664) (lf 11342749859) (lf 11342749859)) (lf 1712335) (lf 3260687) (lf 1053959972092297260))) (node (node (node (lf 81000833945388945089052676) (lf 1117004870257147980) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1564847) (lf 8191075029336124031002) (lf 1564847) (lf 1564847)) (lf 122610379350219) (lf 3383707)) (node (node (lf 1286293) (lf 1117004865827799116) (lf 1286293) (lf 1286293)) (node (lf 12953575607) (lf 7969930296323065118788) (lf 12953575607) (lf 12953575607)) (lf 195719848296484) (lf 123159933149280)) (node (node (lf 6375612447) (lf 1044916486537379848) (lf 6375612447) (lf 6375612447)) (lf 44535120437257) (lf 16175145137) (lf 864783492264230952)) (node (node (lf 1384489) (lf 8191291192222633558024) (lf 1384489) (lf 1384489)) (lf 132505178579089) (lf 3227943) (lf 136351925583992))))) (node (node (node (node (node (lf 548869) (lf 128655746842688) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 6051207673089068548108) (lf 3288670245) (lf 3288670245)) (lf 1080987069898670224) (lf 3440941)) (node (node (lf 7526974222789667537028) (lf 128657089052756) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 62126769446953) (lf 1044942876024799258) (lf 62126769446953) (lf 62126769446953)) (lf 120410684874907) (lf 963862688294420520)) (node (node (lf 10537312389) (lf 1053959974776651860) (lf 10537312389) (lf 10537312389)) (node (lf 12819325087) (lf 8191264204709729747014) (lf 12819325087) (lf 12819325087)) (lf 16577798375) (lf 1117015861950873696)) (node (node (lf 6375596055) (lf 7231799291609604079624) (lf 6375596055) (lf 6375596055)) (lf 12175202411205714526218) (lf 1085497268139327664) (lf 864783494143279144))) (node (node (node (lf 1597603) (lf 116560447176788) (lf 1597603) (lf 1597603)) (node (lf 1044928033423917192) (lf 8191093036038052151308) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 117112149942421) (lf 3260743)) (node (node (lf 1433735) (lf 136351925076068) (lf 1433735) (lf 1433735)) (node (lf 7084346957107568115856) (lf 1044949473497317408) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 8265136760400524181660) (lf 117659959124054)) (node (node (lf 14563942551) (lf 131956025983076) (lf 14563942551) (lf 14563942551)) (lf 5033730115) (lf 136355549880550) (lf 102265050955804)) (node (node (lf 15100813471) (lf 7305631303900850290696) (lf 15100813471) (lf 15100813471)) (lf 44535388921869) (lf 16577781943) (lf 954855486690852904))) (node (node (node (lf 11074183301) (lf 131953610063972) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 7305631310497920057364) (lf 26941055131661) (lf 26941055131661)) (lf 9076798002144061571270) (lf 3375457)) (node (node (lf 11879456909) (lf 1080992566315188288) (lf 11879456909) (lf 11879456909)) (node (lf 1458324) (lf 7305793449980110340134) (lf 1458324) (lf 1458324)) (lf 8265145767599913156766) (lf 15704998027)) (node (node (lf 120407060603027) (lf 114359947362336) (lf 120407060603027) (lf 120407060603027)) (lf 55531042086981) (lf 15906480301) (lf 1080949679992897564)) (node (node (lf 12013838499) (lf 7305658325498614562824) (lf 12013838499) (lf 12013838499)) (lf 8707854107422429315212) (lf 3514795) (lf 119859251085356))) (node (node (node (lf 106507) (lf 14631256136) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 1044926383081701398) (lf 3154468903) (lf 3154468903)) (lf 66526963769417) (lf 3482023)) (node (node (lf 14161191059) (lf 131956025983048) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 7674737344151785357360) (lf 105015911211163) (lf 105015911211163)) (lf 1013431976446263456) (lf 1008922874092453972)) (node (node (lf 86322065875085) (lf 5682227753418909384712) (lf 86322065875085) (lf 86322065875085)) (lf 1035941177349128326) (lf 1892559) (lf 1035927981128466472)) (node (node (lf 774711505958748292) (lf 7305766411889671651336) (lf 774711505958748292) (lf 774711505958748292)) (lf 1695943) (lf 3293463) (lf 1080958476085919788)))) (node (node (node (node (lf 1106053) (lf 117659958689864) (lf 1106053) (lf 1106053)) (node (lf 97318121824421) (lf 7453178237092054122508) (lf 97318121824421) (lf 97318121824421)) (lf 14295916739) (lf 3178809)) (node (node (lf 385041) (lf 1008923976758198358) (lf 385041) (lf 385041)) (node (lf 106114751783085) (lf 7231871362397781671968) (lf 106114751783085) (lf 106114751783085)) (lf 990912328639266970) (lf 1035920282332479528)) (node (node (lf 10256777031044682629126) (lf 1053965472334872660) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581121) (lf 1044957172628963398) (lf 1581121) (lf 1581121)) (lf 128108608413863) (lf 136348502524004)) (node (node (lf 14966595743) (lf 5903651732698609958920) (lf 14966595743) (lf 14966595743)) (lf 129206375243971) (lf 1859795) (lf 918826688061177896))) (node (node (node (lf 2483101701) (lf 119861130215510) (lf 2483101701) (lf 2483101701)) (node (lf 10994466657705893576714) (lf 7231916387398939181068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 972894631594852500) (lf 3162443)) (node (node (lf 1695919) (lf 7896161332227578953792) (lf 1695919) (lf 1695919)) (node (lf 8855301943827497287824) (lf 7305658340891777351716) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 123710025195727) (lf 12214919268)) (node (node (lf 14563844233) (lf 128657893654624) (lf 14563844233) (lf 14563844233)) (lf 14161584323) (lf 1117024664621465768) (lf 128655343976476)) (node (node (lf 106113677893777) (lf 1044923083607244808) (lf 106113677893777) (lf 106113677893777)) (lf 1495239061920104460) (lf 136905775456473) (lf 8265105207707556298792))) (node (node (node (lf 188423) (lf 136355146809464) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 7674728321559367811092) (lf 97318390292645) (lf 97318390292645)) (lf 9076798002144061472918) (lf 3490145)) (node (node (lf 14026940553) (lf 963886874261880904) (lf 14026940553) (lf 14026940553)) (node (lf 105015642742935) (lf 7969885243834116915238) (lf 105015642742935) (lf 105015642742935)) (lf 1585320401457315872) (lf 116557292929096)) (node (node (lf 6862900449933387776138) (lf 108864805060676) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 954875284410613892) (lf 16175161551) (lf 7822194198753371848744)) (node (node (lf 15235080355) (lf 8191102041038283653128) (lf 15235080355) (lf 15235080355)) (lf 5436465223) (lf 3260681) (lf 8265006130714777223212))) (node (node (node (lf 1155211) (lf 131953878499400) (lf 1155211) (lf 1155211)) (node (lf 12819243183) (lf 7674728322658879438870) (lf 12819243183) (lf 12819243183)) (lf 16711885015) (lf 3424633)) (node (node (lf 14161240211) (lf 15704293448) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 7305793463174249873470) (lf 104466155389082) (lf 104466155389082)) (lf 15504007331) (lf 1080980467862077524)) (node (node (lf 720662262378037388) (lf 7231754255613330292744) (lf 720662262378037388) (lf 720662262378037388)) (lf 44535120453701) (lf 24696987728) (lf 918836589839876136)) (node (node (lf 127005875314855) (lf 7969876220142187741192) (lf 127005875314855) (lf 127005875314855)) (lf 62127843418185) (lf 3326235) (lf 12483739720)))) (node (node (node (node (lf 1597573) (lf 15704965192) (lf 1597573) (lf 1597573)) (node (lf 128104984289447) (lf 6125039685380314759180) (lf 128104984289447) (lf 128104984289447)) (lf 14430134419) (lf 3309881)) (node (node (lf 1187975) (lf 15705260218) (lf 1187975) (lf 1187975)) (node (lf 97318390276241) (lf 7305703374689027883040) (lf 97318390276241) (lf 97318390276241)) (lf 14832853197) (lf 12483739783)) (node (node (lf 12282224791) (lf 1080992567657365588) (lf 12282224791) (lf 12282224791)) (lf 1441187619047604256) (lf 16577781959) (lf 819747501627473948)) (node (node (lf 12819095703) (lf 6493947543058389352456) (lf 12819095703) (lf 12819095703)) (lf 129207314768067) (lf 2040055) (lf 1116985074618269736))) (node (node (node (lf 4630618117) (lf 1080981570527821910) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 7969876222341210996748) (lf 129205167055019) (lf 129205167055019)) (lf 1540282755513507910) (lf 3375445)) (node (node (lf 2214731789) (lf 8265105220901695832128) (lf 2214731789) (lf 2214731789)) (node (lf 1466531) (lf 7969786163542802956324) (lf 1466531) (lf 1466531)) (lf 15101321375) (lf 15704965259)) (node (node (lf 118757323341960) (lf 136355146301540) (lf 118757323341960) (lf 118757323341960)) (lf 15235342531) (lf 15772442795) (lf 8265006121918684200988)) (node (node (lf 15101075617) (lf 7305649318299359805448) (lf 15101075617) (lf 15101075617)) (lf 121510062301381) (lf 1941725) (lf 9150593959243499175976))) (node (node (node (lf 1237127) (lf 119859653853248) (lf 1237127) (lf 1237127)) (node (lf 130304007577765) (lf 1044949472692011028) (lf 130304007577765) (lf 130304007577765)) (lf 48934106603593) (lf 3424613)) (node (node (lf 7674638256168252833928) (lf 1080980466318344264) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1107986125593821334) (lf 1044957170481479718) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 123710025179345) (lf 9060515912)) (node (node (lf 8043618172539877081226) (lf 118760544075846) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 56630687899719) (lf 16175128751) (lf 102266796572712)) (node (node (lf 1351717) (lf 7231916385199915925512) (lf 1351717) (lf 1351717)) (lf 14027448523) (lf 3244301) (lf 8265096202707324796972))) (node (node (node (lf 1155085) (lf 112162669101132) (lf 1155085) (lf 1155085)) (node (lf 1433771) (lf 7231844337501482516506) (lf 1433771) (lf 1433771)) (lf 16711950553) (lf 3187075)) (node (node (lf 14295408787) (lf 9150539935839179931724) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405487) (lf 7674737355146901635140) (lf 106115691405487) (lf 106115691405487)) (lf 23891583044) (lf 1008923973335646294)) (node (node (lf 990879889489035404) (lf 5682263782215928414216) (lf 990879889489035404) (lf 990879889489035404)) (lf 44535120453641) (lf 16175177961) (lf 128655344074792)) (node (node (lf 8486322021408760414342) (lf 1044943974328483848) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 132506252353743) (lf 3244321) (lf 123157786050656)))) (node (node (node (node (lf 1335435) (lf 128656552149068) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 6125057699778824273932) (lf 128104984289417) (lf 128104984289417)) (lf 1744981) (lf 3440961)) (node (node (lf 1302667) (lf 1080987068354396256) (lf 1302667) (lf 1302667)) (node (lf 132503030833297) (lf 7674728328156437577760) (lf 132503030833297) (lf 132503030833297)) (lf 15101304989) (lf 112162400985164)) (node (node (lf 10805764245) (lf 9150593984532266614870) (lf 10805764245) (lf 10805764245)) (lf 12953567392) (lf 136905372803303) (lf 8855193845887406506012)) (node (node (lf 53330676293661) (lf 6125039683181291503624) (lf 53330676293661) (lf 53330676293661)) (lf 8634058123378647646346) (lf 2023655) (lf 8855355982071061905448))) (node (node (node (lf 13221568645) (lf 128657894326368) (lf 13221568645) (lf 13221568645)) (node (lf 8633913990596238000266) (lf 7231817312605183361044) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 135804250415303) (lf 3490133)) (node (node (lf 3288473609) (lf 1008911876358930496) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 7231916401692590342182) (lf 12550824099) (lf 12550824099)) (lf 14967070927) (lf 12483387464)) (node (node (lf 10404098780955983101962) (lf 15570403340) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 1613893) (lf 15906726093) (lf 954848889621086236)) (node (node (lf 2885984291) (lf 1044925282630533128) (lf 2885984291) (lf 2885984291)) (lf 8707854109071898132676) (lf 1827007) (lf 9150666016837537234984))) (node (node (node (lf 9740205138888510980100) (lf 1116998273187381312) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1062944631225090188) (lf 7305631311597431685142) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 66526426882121) (lf 3285391)) (node (node (lf 1812127763) (lf 128657222451272) (lf 1812127763) (lf 1812127763)) (node (lf 20938948648) (lf 1044953872214982698) (lf 20938948648) (lf 20938948648)) (lf 123709622460577) (lf 963886877550231636)) (node (node (lf 18143888187405) (lf 122060286967896) (lf 18143888187405) (lf 18143888187405)) (lf 127007486173379) (lf 15772475599) (lf 963870387090407464)) (node (node (lf 11611185315) (lf 7969786148149640167432) (lf 11611185315) (lf 11611185315)) (lf 13893198023) (lf 3227925) (lf 119858310971436))) (node (node (node (lf 81000834017446539126980612) (lf 963886880972783700) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450033) (lf 1044923084815204378) (lf 1450033) (lf 1450033)) (lf 122610379350171) (lf 100066833522728)) (node (node (lf 14295474325) (lf 9150666036628746534988) (lf 14295474325) (lf 14295474325)) (node (lf 12953575599) (lf 1044949475913236548) (lf 12953575599) (lf 12953575599)) (lf 1892455) (lf 15705260167)) (node (node (lf 2080595991) (lf 5903633718300100444168) (lf 2080595991) (lf 2080595991)) (lf 48933166948361) (lf 16174948529) (lf 7527136365566029725736)) (node (node (lf 2751782949) (lf 1044949471886704648) (lf 2751782949) (lf 2751782949)) (lf 132506252353681) (lf 3260711) (lf 105565330669632))))) (node (node (node (node (node (lf 286739) (lf 1080969475899916352) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 6272586616372495335436) (lf 26940786647049) (lf 26940786647049)) (lf 1080987069898653840) (lf 3178801)) (node (node (lf 7527046280383705464964) (lf 1080980471284629588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91880723694654925561987088) (lf 7674737332057157451802) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 999920078253867210) (lf 119858042822696)) (node (node (lf 14295474325) (lf 9150548947436481200212) (lf 14295474325) (lf 14295474325)) (node (lf 12819292335) (lf 7969930297422576746566) (lf 12819292335) (lf 12819292335)) (lf 15638257863) (lf 1117015862219309152)) (node (node (lf 10805829787) (lf 7305586267904576503816) (lf 10805829787) (lf 10805829787)) (lf 1486229663507824650) (lf 2023651) (lf 8486367057400671240232))) (node (node (node (lf 7158066364012550996100) (lf 128657089019988) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044931881915957384) (lf 7231889365801174908940) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 121510599237829) (lf 3408201)) (node (node (lf 1695879) (lf 131957100331120) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320616) (lf 1044953871543894048) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1826911) (lf 14631223431)) (node (node (lf 14563860617) (lf 136354072559716) (lf 14563860617) (lf 14563860617)) (lf 5033746499) (lf 1117024664621465768) (lf 954865386053599260)) (node (node (lf 10805813393) (lf 7453205256490795139080) (lf 10805813393) (lf 10805813393)) (lf 42336231399437) (lf 16577650871) (lf 1053958872312217640))) (node (node (node (lf 13221666949) (lf 136351656640612) (lf 13221666949) (lf 13221666949)) (node (lf 24741897609229) (lf 7674566191972782178324) (lf 24741897609229) (lf 24741897609229)) (lf 8191327264458147414166) (lf 3408225)) (node (node (lf 14026940557) (lf 119860458258504) (lf 14026940557) (lf 14026940557)) (node (lf 11946721428) (lf 7674728331454972461094) (lf 11946721428) (lf 11946721428)) (lf 1843297) (lf 136351925198968)) (node (node (lf 120409073885339) (lf 15570567200) (lf 120409073885339) (lf 120409073885339)) (lf 117111747289283) (lf 1080994218401956012) (lf 1116978477548732444)) (node (node (lf 15235063971) (lf 7453232278088559411208) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898083468) (lf 3178761) (lf 102266124927020))) (node (node (node (lf 221195) (lf 123157785346120) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 7674638250666331865110) (lf 4228243495) (lf 4228243495)) (lf 14564384981) (lf 3506545)) (node (node (lf 10403111059) (lf 136354072559688) (lf 10403111059) (lf 10403111059)) (node (lf 102816351084699) (lf 7969885249331675054128) (lf 102816351084699) (lf 102816351084699)) (lf 1013430876934635680) (lf 116557293060180)) (node (node (lf 121506572230805) (lf 5903588682303826657288) (lf 121506572230805) (lf 121506572230805)) (lf 1035945575395639430) (lf 1892527) (lf 128655075639336)) (node (node (lf 10846892702916925472774) (lf 7674701293364533772296) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 1827023) (lf 3195163) (lf 1080992564973010988)))) (node (node (node (node (lf 1138821) (lf 14631223368) (lf 1138821) (lf 1138821)) (node (lf 92919941079177) (lf 7674539165976971395084) (lf 92919941079177) (lf 92919941079177)) (lf 14295916691) (lf 3211577)) (node (node (lf 385055) (lf 1117010367815286870) (lf 385055) (lf 385055)) (node (lf 106114751783081) (lf 7305658338692754096160) (lf 106114751783081) (lf 106114751783081)) (lf 999919527894007962) (lf 128654135844904)) (node (node (lf 1252047977422446598) (lf 9150593983432754987092) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 4362592305) (lf 8191291228506517274698) (lf 4362592305) (lf 4362592305)) (lf 15504007367) (lf 1080990363466727526)) (node (node (lf 10671579287) (lf 6051225685288554807304) (lf 10671579287) (lf 10671579287)) (lf 129207314784459) (lf 1859763) (lf 954855485617012776))) (node (node (node (lf 4630585349) (lf 1008923976489762902) (lf 4630585349) (lf 4630585349)) (node (lf 10994466657705893576714) (lf 7674638245168773726220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 990909030104334484) (lf 3342667)) (node (node (lf 7600842271574581133446) (lf 981901279884902464) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827363070096) (lf 7674593222366639472676) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 15101321435) (lf 12214952036)) (node (node (lf 14563942537) (lf 1117021365481701472) (lf 14563942537) (lf 14563942537)) (lf 15235326147) (lf 136355549880488) (lf 1116994972639232028)) (node (node (lf 123708011454621) (lf 6125057697579801018376) (lf 123708011454621) (lf 123708011454621)) (lf 1495239061920055308) (lf 16712122600) (lf 9150548923247225389096))) (node (node (node (lf 319495) (lf 105565599105088) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 1044942875622146068) (lf 97318390292621) (lf 97318390292621)) (lf 9076798001593970114710) (lf 3514795)) (node (node (lf 11879587985) (lf 119860995194952) (lf 11879587985) (lf 11879587985)) (node (lf 855784546461073558) (lf 1044943976341749798) (lf 855784546461073558) (lf 855784546461073558)) (lf 1585320401054597152) (lf 117656804573256)) (node (node (lf 8043492070650799079562) (lf 114362363281476) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 112163408068740) (lf 16175161519) (lf 8264916056523206393896)) (node (node (lf 12013887651) (lf 1044926382142177288) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 3293449) (lf 864785693166534700))) (node (node (node (lf 1269899) (lf 136351925076040) (lf 1269899) (lf 1269899)) (node (lf 1450159) (lf 1044942875756363798) (lf 1450159) (lf 1450159)) (lf 136904298930389) (lf 3449251)) (node (node (lf 1220629) (lf 136347495727176) (lf 1220629) (lf 1220629)) (node (lf 102816283967642) (lf 7674728344649111994430) (lf 102816283967642) (lf 102816283967642)) (lf 15772442819) (lf 1117009264881107028)) (node (node (lf 990879889489084564) (lf 7305541231908302716936) (lf 990879889489084564) (lf 990879889489084564)) (lf 48933166964805) (lf 24696987696) (lf 954865386858905640)) (node (node (lf 127005875298467) (lf 1044942874816839688) (lf 127005875298467) (lf 127005875298467)) (lf 62128917192781) (lf 3391773) (lf 112162669772876)))) (node (node (node (node (lf 1204359) (lf 136351656640584) (lf 1204359) (lf 1204359)) (node (lf 97318121808009) (lf 7231844329804901122060) (lf 97318121808009) (lf 97318121808009)) (lf 14698569923) (lf 3244351)) (node (node (lf 1302673) (lf 131956026589296) (lf 1302673) (lf 1302673)) (node (lf 132503030833321) (lf 7674638256163890004000) (lf 132503030833321) (lf 132503030833321)) (lf 14832853149) (lf 12483739787)) (node (node (lf 14429708439) (lf 1117021364676395092) (lf 14429708439) (lf 14429708439)) (lf 106115691323553) (lf 15503777959) (lf 7084306414808068325404)) (node (node (lf 14966579351) (lf 7674539163777948139528) (lf 14966579351) (lf 14966579351)) (lf 8043708269824413548682) (lf 16712130791) (lf 7822338313941447966760))) (node (node (node (lf 9463472261) (lf 1117010367546851414) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1044942875085275148) (lf 129205167022243) (lf 129205167022243)) (lf 119311441748167) (lf 3391829)) (node (node (lf 3288473613) (lf 963875880085143616) (lf 3288473613) (lf 3288473613)) (node (lf 1466515) (lf 1044931881579446308) (lf 1466515) (lf 1466515)) (lf 122610245099727) (lf 131953610252400)) (node (node (lf 118757994446984) (lf 107761266884616) (lf 118757994446984) (lf 118757994446984)) (lf 14161633475) (lf 15772246187) (lf 864776897073512476)) (node (node (lf 123708011454609) (lf 7453223270889304653832) (lf 123708011454609) (lf 123708011454609)) (lf 130306155323589) (lf 1933532) (lf 1080956277062664232))) (node (node (node (lf 1368199) (lf 1008911882130292800) (lf 1368199) (lf 1368199)) (node (lf 792728653582860428) (lf 1044953870738587668) (lf 792728653582860428) (lf 792728653582860428)) (lf 66526426882133) (lf 3457381)) (node (node (lf 1204243) (lf 1117009263874179144) (lf 1204243) (lf 1204243)) (node (lf 1107989974220062870) (lf 7969786166841337839658) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 123710025179297) (lf 136348502523976)) (node (node (lf 18143888236565) (lf 118760812511306) (lf 18143888236565) (lf 18143888236565)) (lf 98530627489893313900199942) (lf 1974479) (lf 864791195288076328)) (node (node (lf 55528357437477) (lf 7305703361494888349704) (lf 55528357437477) (lf 55528357437477)) (lf 14027448519) (lf 3260685) (lf 954857685714108460))) (node (node (node (lf 42334217805837) (lf 128656552181836) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 7305631313796454940698) (lf 12819226791) (lf 12819226791)) (lf 1117015867454570708) (lf 3219847)) (node (node (lf 10537312403) (lf 1080983771027472460) (lf 10537312403) (lf 10537312403)) (node (lf 106115691405471) (lf 7969885260326791331908) (lf 106115691405471) (lf 106115691405471)) (lf 23891583012) (lf 1008923973604081750)) (node (node (lf 2214846491) (lf 5903624711100845686792) (lf 2214846491) (lf 2214846491)) (lf 48933166964745) (lf 16175177905) (lf 1080966176425508904)) (node (node (lf 8486322024707362447494) (lf 1044946173351772168) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 132506252353741) (lf 3195173) (lf 12483739748)))) (node (node (node (node (lf 1597579) (lf 963886880704348244) (lf 1597579) (lf 1597579)) (node (lf 792726454291169416) (lf 7231862344203410636812) (lf 792726454291169416) (lf 792726454291169416)) (lf 186922882998340) (lf 3522881)) (node (node (lf 1433739) (lf 1117015865373425760) (lf 1433739) (lf 1433739)) (node (lf 106114751733905) (lf 1044942876427452448) (lf 106114751733905) (lf 106114751733905)) (lf 14832804045) (lf 116560447463508)) (node (node (lf 10134659209) (lf 128657222565974) (lf 10134659209) (lf 10134659209)) (lf 106115624206496) (lf 132506789404841) (lf 9150341751067296202780)) (node (node (lf 10625612834976808796176) (lf 6272613635771236352008) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8634058124478159274122) (lf 2023639) (lf 9150503887250951602216))) (node (node (node (lf 10000375941) (lf 1080987068085960800) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 7305604288900155785236) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 119311441649815) (lf 3539285)) (node (node (lf 5435957257) (lf 8486511185782886891584) (lf 5435957257) (lf 5435957257)) (node (lf 12550824083) (lf 7305703377987562766374) (lf 12550824083) (lf 12550824083)) (lf 14967070879) (lf 116560715898964)) (node (node (lf 10404098780955983101962) (lf 118757322850326) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 46734412161093) (lf 15906726061) (lf 9150539909450900865052)) (node (node (lf 2886000675) (lf 6272640657369000624136) (lf 2886000675) (lf 2886000675)) (lf 8117504253868195217548) (lf 16510599358) (lf 100067101671468))) (node (node (node (lf 9731907717) (lf 112162668904520) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693858444) (lf 8191075027137100775446) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 53332287332425) (lf 3408241)) (node (node (lf 10134659219) (lf 1117010363385823304) (lf 10134659219) (lf 10134659219)) (node (lf 171531867521064) (lf 7305793455477668479024) (lf 171531867521064) (lf 171531867521064)) (lf 1013431976714764496) (lf 963886877818667092)) (node (node (lf 1279039888305635348) (lf 15571026008) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 127008023044291) (lf 15772475567) (lf 119858982617128)) (node (node (lf 11611218085) (lf 8191147077034557440008) (lf 11611218085) (lf 11611218085)) (lf 14966972619) (lf 3162391) (lf 1117012565899018284))) (node (node (node (lf 112711552868493) (lf 119860996030548) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416605737) (lf 6125057707475405668378) (lf 35737416605737) (lf 35737416605737)) (lf 121510733373595) (lf 102265856778280)) (node (node (lf 1220741) (lf 981902380738723924) (lf 1220741) (lf 1220741)) (node (lf 12953575583) (lf 1044953873959813188) (lf 12953575583) (lf 12953575583)) (lf 24025817158) (lf 131956026171504)) (node (node (lf 4228112411) (lf 6051207670890045292552) (lf 4228112411) (lf 4228112411)) (lf 48933703852041) (lf 132507057856721) (lf 7822284270745919422504)) (node (node (lf 3288670247) (lf 1044953869933281288) (lf 3288670247) (lf 3288670247)) (lf 1080987069898670284) (lf 3309863) (lf 963875885588070464))))))
set_option maxRecDepth 524288 in
private def p18844 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16da0bfc17f0bc6079a5e8c1fd0376079a5e7c32f06992f361f2836497970ac41614bc980aa06540574bc78b3e12c42df4bc580520dec1d4805d176601ea5e1c53d0a712f06137857b05512ee602a8bb8977f127c2db4bbd85ee02ba2e0c26d033217025d8c54116512cde0cc8b36975f153405740df81be046a5d2c04906992e7e015805a8be7174c2f94b578076018a5a8c32f06a12d2601481590bb12cde13d8b488cf714ec29c46698cd22e7a33cc57f0b6d05ae063816b0772021233bc329069919d6012834e8cdf07140f2460388520d4216bc2d70c0519a62fe861305b519962ef8b988cbb0304031465b82ee055c01585d88bbb0ca41a8422f848a0984034865b000608ba2eac031016e03c60ad80790baa177406d80f0865f0cbc19685928beb09ec18542d78bea2e7a167c2cf0b160b5a117c261045d196e0328ba48cab01645a8444d81fe1132193c3d1064d193e0678b3681b305e406c45e182f217822f2c0650bc90d5e1bf8b5680b7012c02d405d809601720f3c04f03cd01f6032807c827f019c09f414180ce050203cc06500f10146028835686b301441ac41e9809e07a2086c04d0219043e026810e870b01ac1c2438780d60e1a03dc06500f518c633786548c5b19e431845ef8cf217ba308c6690c21177633485dc8c4319d4316461f8c42187a326c64f0c9918f6327863c8c67193c319462b8c9e18aa314c6650c51195e33286568c8719ec32d46158c861852309c65d0c2517de33b85f68bb302ec02585d8974f09cc2a582f9047d2e7e0278ba6973303740268b9e96cb015c5d74b6380e22d92336c0710cd92d2e0388b629657016459544d981a213621cbc073072d022e036808a810f01b404341f180ae07c21ccc07307310e76039839c83f3015c0fc41f580ae07d20f9c05703e507de02b81f6847f01c411f423980e208e211dc071047508f6038823c86cb01641b2411b80aa046a042c06d0109020e0368082811301b40444b2180de2c820a7c06f029d0536037814c82a701bc0a9436780b20d9a1b4c05906d10d8e02c836296370cc45a540cd819a2cc2300c057163508be300822e8bb3176402d49d989de009a317c53d0b6d05fe0bf804f176104f606e804d02790dae02c836a800f080400345fb81a2100a179c267009e05fc17985fb1731185e0ff862e8bf717ec33486168c5f080c4ec46198c3218ba085c1ff0ead036606c810a9777008c008835080c7014c03142178076085a5dcc189015d2ede0e081e48bb7045c22540918bb602422e0c0d307b202ba005c00b0b8217525dac6230b8d2e9e1328b98973b01c413480ae873701cc1cd45ff809601740028356873f01cc1cf411181ba04422f4c09b05591796014807c8b8319a42e045e18096043208ac11505a5001e05e80068b97172c30540078096173c32185ff03ce001c0018b9c8b9f012c2e785e5174d04f60be8069027a2ec42f085e88bb317640cf42a5812e0a925d9c5cb0ba92ec606e810a8c6f015c31b422d80d208b25d5c06d018a094c5d54baf84d607c25d6c44f024a11125c9c11d063917162e2863c8c6f09ac5c946078cf218da300c6010c0e0a1a5cbc0c3172d2ea60608ba88beb19a42fd45d98bea172e33485ca8223013404885d90221174e33b85d2975701040414ba980da00dc0414327864e10cc1ac4b2d80762cb25d3c05b0002042a598c03b16612e9603c82870ba619dc3044ba38bb202422f0c6690bc117662f086690bb12e5e0368169172d177e33a85de8bd719742f54ba183520c825cfc17d021517e633a85f88bcf19dc2f346238cea188a0a8c06f02a1178e2f1865d0bf92e76085805b0bbe19d42e34b9b809a042a0aac06f02a92e660df81e682ab039c0aa4b97807e020a5cac05704ee2e4e0e081f08cc7015c13b81c103e5170e2e18662972301bc0aa41cd836a0c820e5c1cb039a164a5c7c595171b11cc2d845c58b8a19ca5c5c3f109952e260308136970f046416a4b85834e05d25c1c0fb170110d61aa843497030ac41624b7f8b3616c25bec1c5004d1f9614287e496f701040f24b7981f62dde15982c496eb102423384a101fa10aa5b9c2b316e3040c1624b6f892a16da5b6c59908da16c231cc66f0c712dae28e8b698b2e16ba31ac6350c8319ec320429185460a440574b678042008c2794b6583a209d411d4b6384e608e2336c2710475192629e8495071e0ef2203c66d0cde19221ffc3ff0136101a5b0c455083d2d7e17582ef16bb01c40e1827304752d6e17c82ea96b301cc1ee8331073d181e33a860696af0dcc4fa4b558c4a2d4e32e85e296a30d94281850b0b252d3e15982c2969b02840538026838b07140e38592969701641ee836296930f9c0574b4781ca106a5a2c18d09892d0e196832f0582164a5a0c49b078d2cfe04a80a303712cf62a285b6967716542d844d989b22ce61ec8404966f0ab459ac0a903712cce29485970b61085e02980cb042e018a598c0530436018a597c0cf0555113607981dd004d111e2268589088d2cb602980cd00c52cae1eb83629653128c2db4b278cd6194e33c8652964b1514591c49b0b6d2c86076814e963f10342078026963b0a0c2b94b1b839209c40fc4b1988b20fac58a4b17962e2034232882e962f116c22e88108ed30b643b4424b8506092a47cc3ed07e223e258ac3550701) (ReplayFast.packedGroup 6 0x102c2444cc589da009a1d1c32507460e120cfc08f011a05641238033033d2f362838bcc8cdb07243364cc38176016a660c1c103f132fe1198258997b010c04146e3997a1b8c22d86dc997b118422b86f49977128c0ba4ae780aa2b9c1b8837514d932e624f842e996b191c26744838906053a659c4db0b6d32c657c837b161126a624a83c29347268c4d4836d13492b9e02a8053130a2a6e1b6898894ef2b9c2b645c58b8a16aa505c5910b16113a4bbcaf906fa2c2a4bac37106ee2bfa304c37706ea2c422fbc5f70c1125864fa836f13dd1b9e2a185b68db31b6c36c83410dcd1a4654d837515391a36584837f16151a2e3458a7702b62862345c15d02ae282a088c17d022110262cf84088cfb19f44bb896102b225d233ec67d12ce056c4c6467d82ba055c4b24435996632dc33e84350a4632ac344ccb10d5110d659d8473086a2cec2368473196632dc33e805900ae014c00d800d19561aa434f86a307e21adc28e86b10d5a0d441aa83430c6b32d44f44435996632dc59d84510cfa1a24341846d0d221a2c342868d068618d421a4cb78b2a16ba65ac203158932ce655869a94970dd41bd8a4a8d23148428e869099630fc435b4caf803600341a84cad86ea2802348c68107e21a4259fc137026a03ec59f4cab8b36191234cc699050a1ada204c05900aa1024225467d8cfa2cea654c0a7012a10142a08400994f166c2d74ca5892e16da31ac635083d191602b80550c8919f62ca805700aa11cc23685af18f219f2650c0571942082c1048aa89943015c02989c1040a26ba64fc05900a607fc10189d68cfb19f4322c2b105a9190621a84cb0c82191233ec0530036003434d86a30d3e327c65083550d62148433e86ad06a2080c1a189ea99431a7c34d80590036003435683511941328e1aa8ca186862bd264fc69b00b2015c029801b001a2b2c4e4837106a22b1a63cc0a7012a31e2312c05700aa0bec16745ff8b9a18941ba85fe993b125c0ba4c9b969a0d9264cc0db02b604fa64bc1cb03e112de20983398672164a1c4c495071212da64ac3e10a660ce41cc413380aa014c0da81329927169c2c94c918b420bec2df4c8f8822121c5d1844e991b0d0427a4c8b8686303a644c38f078918ce3198658990f11c46094c858086022a641c0ef059119862ca85290b5d18c63188660990301b4038829318ff077c12b4c7d859204a41904c7b893618ba2bfc4950afd2d260bb8b4898cf01b403784a118cd31e62bc84048aff0284049807300da007c0078351077e0f142bf840498ef03bc1624c758b220b12237c46f167531ce2ca859988ea16c2234c4690b3131c615081cc98df06d418e4c6d868a13d2635c63d083d31a624f862e98cb12446324c6781fa05ca5f5c40908ce2faa62dc06d00e20a6c62d417180da01bc0b84c6580e601bc257848a82e312740d7817098c701cc037849308161232630c02900b5317e2e6861305bd3176280859298b7150c12d4c5780e601bc62b4c5983be097262bc4110972123a62ac2170641314e33585aa98a312c42704c4f880a0f0a626c07300de10442464c4b805201745d985e4989317142104a0f82ba055c5074c478b5619ac622c65309ed310e13881c903e51e961068bb68f2f09ac0e0820d03e51e3e3d2879706821e3a0e7c1cf03a2164a620c0ff059130fe0c580ae987b033c0c680ae98770f941b44c3984d2093461bc1c30471278661b89e104062b0a61bc1ff0416273a619c05518652fee2088bfa986b01245a84c2f985e02bc03782ee8db730d436583430db530d61a2833f0da92b9e2e1867080a32b9c0284c3380b2111a618c26d061530be0388273015d08b624b8172837f09140df822c985b01240134c2b89d616942c94c298532151403f825a9833063c073811a87c710e41f1836897470f7460c410f82f22e8c0874c2783220b94139830a855f031404342a7855e02641534081894602040ba4c25984a0c821a9c1b509320d4a612c5c109cd194622984208c87190c3284c2381f60b12610c58b0589307e2088488983b03840a645ef8bde191a60dc53b0b6d3066198836486a7139c27083210b820c721a5c34b002a0d4a60bc5c30ae5305606380868b3316642d84c138926102c2154c1185660bba607c65309e93036205842e98170acc1634c098c5a191a603c5a705a5301615882c6980708cc1774c01835e0c725ffc495071e121a5fec38b090d2fee0a3848897f30a841904bf783be2f2a5fac33d09e92fce205848697e312442db4bef8ab202ba5f6c107058d2fae081842a97d30a6c1904be785660ba25f2c1c304752f8e08382c897c30f842b445f3892a12320cfc19f0be601e25aac39b073e0cac5a04327817e02cc05e8a2e821b0134219832716aa043206cc031009a02d45f080d90bbe17425f0c15d00f12ed624e817495cf2ed402e4ae395c62b9c1be8ade95c70dc41bb8ae297bf00dc04244b7896e2f76208848697b7063c073814c890312045904b9b81d60acc0a6418383062e6a5ecc411092212ac2434bd7823610ec09c4b0f81c2061c0b0814c8753079415a82c480fb02e401a83a900f903b60a6815101da121a582c2a9015a100a301c0470c05276627889d896072c141e783d316052c1658783cd16092f5628785150b252f4e27985928bc709b41554333866a0ccc2c943b7876e)) (q (ReplayFast.packedGroup 6 0x370e24888389b83077c5a74dbf9b7216fc18e8dbd863636ee1378c3c9b730bfc17e80ae9b6f12bc2714db5833a13326d9c82708ae20ca67eccfd11a611944864db184de0aa21e2c06d00e60f126d7c06f00e612326d3c97513fd361e08982d4818303040434d5d825e05d2682cd5d02d9074e0f581d29057179c2e44811902220aa2aac5490aaa08fa677c18b02d9100604a80a7080130ae209833a970b07045c34ad7856230aa55ac4ab183d2ace2d18cee9463341411c4a2b80e6369a511c0fb170909260cc82ea848f092456b8a31048e2ad2124ca23048609245154a2394460914559491d8b1224720a2c1451b0d324e2088c929b5b09a411c42a581520a926d5c1c3047936a60c88b909b4f0cac0134d999b32219c23188809b3311846cc4da58536097a468c3d11605204646884651021301e08c8b87180e368e13b81f2822310cc0884da1972205ba572c9db15c20dc45724d9f82861222408c80b1022118440b4d9d9b2a308a6cdc3291b2936662328860995b2c346568b129b2f14e42a7823881ef03dc0134d95856a0adc0134d93882236226c8c3d90801298655f843314c12ba64c5843313e929a6534843315d1058e0b181650271363e1f584ce9b1b050c0d0816e882b169c20a82bb0b2505ce0ba817303422e42693c1191a4e111c2098364908303ec164482b908220aa6c5c53f1949038e07180e50b2534060d38d009b13125c2434bbd87d62ef26c3c4190911231e1f88d4f118d2ef619f845f15f50bd617a8bbc9a23105c1cc48ff9a22234c22e8904919f233c231845711b1233e47f845d119d29b61d985b694d72f945f3498594da26141ba8a6a9b0b30640b74d83893a16da617c58b0b610ff6194836687eb0fd41fe8c2e919735ec16143f9868a0d0c46543f387f20fcc0574b7b83862dea6c0c5a30b2633162758cc489db13b40134147828e0baa6bfc347085d35f601281e49af7076c0f080269aeb04ac6ba4b878b4e2e1a69cc41309d634e2310c4131855174631085d091930d141a188c89af3237c6b884c48c5718ac32c4d0f88a6343a6bbc045176d35d608e844a9ae718c42b94cf587e2322c67a4d7187ce237a6b7c3e1066e0e7a604c30304ea2f9a1d5cc09075535b60ea8b4e86d70ccc1b54d6b99fe13ea6b4c279192d359e1aa8b0a9acb199c2654c778826343231cc63918ee1082333c64d0ccd358e480804302e53586141856e9a9b0a0c1408782989f132c323860708410f7e1ef839895b70cfc5b0491d88223532487c59f1aa524060b781730186021a475c03d0445236e25c8ada9083210422f881691a3208c2318810919b01b403980930142313a2ffc05300aa04da22cc8d10bfe233422c48d191a2236c47548d19202243c22e88d091b7115c23188da920f0154029813491d723ac22a891c88b3241c22c88d69a67128407e84731a6610aa6afc3e10735357660c8130857b0bac17680710579356e037807105d90afe04d84c4857b0af415f80269ab301bc036817299b7336c6a94d5785f20c726aac2e90a6a164a6a9c2f90b7d35462c8858906020b4a6a7c3ef07d623926a6c51b1a970f941b1466d857219b26a4c2b906020baa6a3c2b906020ba21d6c3ef00ee0eb26a2c12b063934ce2c48b8c873b0cac1ce4bd797ae34ca0b0c161029d350e22d846511b9350603181368cdb19b417444ed8b4a13b42c94d3f85de0bac139823a9a7b128407e842e964f2c9c2d54d3b8a822efa1a9c47106a534e62d185929a6f124c2058049008a10ba635cc6b0cb134d624e814f05dd0f561ea83f7073534ce17c8cdc9a63004c5b24d2f8b1216fa696c2a1063534ae2d282d4890b12142c94d298822349e2d38119089134961fb84e29a470a441904d218b36346a336c66d19b1347e2918cb69a3b010404543398b1616ba19bc3370671346e29185ae9a3301040424d1788c20d1467585aa9a2b10640a584889a270c042d085be9a23115c23188dc9a1f0d1420f43dd86620f741cc4cdd99ba16fa686c59f0b25342e1ea84de9a131334203c4070b55341e58784e09a0b00845c84d038826009a680c1a1015d33fe31e865899fb118423188e899f70b4c0c780e7029d33e6068840497af0be45eb4cf788d6111267ac65f0ad933ce1f8856c99e3034c15648cd88b611944664cef882a164a676c34319d7303c3354ce980920d42669ccd3026d2e765ce831a99cf0d0c5b04ce588a216c2671c45511e132fe22f845311b9043e026810e82bf06740af4cb188b22412644c29b063517be0ce84cf0bde057a5ebc5bf0b3a334246fc5950b7d17fe22f846108a6237a0cbc19717ad15fe05f85fe84cf318c2bf417f84ce05fa117c0b7045d001e131800697f70fa465849778a7e32fa4bac97512ed2f1624a8c8896c702e45e243a387960e8a241c19309052b6e24b8bfa8bcb02cc2f2465d806e1972240c193090105ae01f816a8a6b14d45b14ad995b62b641b889d099c30e6c1cc840b065610ba66fc3ef099533762c582e899b7162c5ad4cd985720b425b4c52116d1335e0e081f499ab0acc1754637841a18da669c0df027133461f082750a6e15a2667c4b9183d333624c842a99630dd46584ccb81960ab2346c2ef049a2d7a1abc60913fa0d5c4ff46098c121a323c6c34506861e320f3c1bb04ce079a5efc0c117bd33260e181e4998f) (ReplayFast.packedGroup 6 0x6c45c444ed85622b5c2764d4f81c2053a558c0c3007e021247bc33306cd231e4638d4f11ed0eae1f583ab1b1d26f6558820303fa26f2715c0251c5309d411c4011804200440f24e278a7e08cc12e4e2587de15b260acc150b6d388e2a08b22975f150c14d85848a9f153c5d74e218b1e0b1a1a4c3491971373e6e78bca9c3f0ac407f82c69c3b07b45c34e1b808a00ec09a4e19804e03cc5c04b8785622e1a70bc54504bd38561588bcb17020c6c16880450f4936f629f8dbc9b0b064c5c849f393da0dec4f94c3f80ae3852518c0d3167117ae14983208baf361409843cf8a7e08cc29c43a5871e2f0a0c3c0c7010505860c38a3116ee03840b0416584f630fa09fc0e102c900161e780b9074a04fc2f685eb0c32175c1c2800500f533be0c88cee96b301442a28b59092a0f1a70ac1c1185922b622d84611159384e23e814e9c0709a47014e11839607ca5e6c3291799383e201849b080904461e9811087b30f6426a84c49c1b0e7c1cc84950911146628985190b25382e0e1824d047538262be84049c0f073c11f4e058156025c20241838bbe060a701c24d055138060ca811a9773033c5dc4d318c16184416d4c2d865e30b223fc1c1041e07ca1cdc27507c214dc66883990736009423f86e7047531761098d3100c514162828c5c93f31684180854b0cd927b64fc89ed06ea2bea4fcc36d06e227e26ffc543052e36f26fec43d086e164a0fbc1f7198208a26cfc4971b3d312e0598c4a82ff06ec0bf4dfb807a018a6fcc12705a937de195835095632ac410489ce9b230bbc0c882e889cb069427243b9818e0ee46c84df581d605326f9c37506da27ba37bc2a104511b9607d8d58845b01b4037822c8dbf1b7c22b84610ded1b7e36f845b0dc937c61f784ce9bdf115c2104c5980da01c462c4a0398221a5a345c68b140530862d9812d184216ba086c17d01ba04326f6cd5b0d2d3046038806f182137ae208848e9bd3077c4204de78046105c2f98dd5090d25de11989771bcb09746f1c0c5010936f60ef8258895b12b42714dbb8cba04c25d9cbb30bc918ce0da8476875f0ebc31984fa9ae706bc27040bf83f2087a004c0bf001135c60d48138846f08cc11b81e49aab0be46b88d7311bd0b9e17384811aa935ce6de8d56992f0a5412f4a5f84ee325a071c0e3004d19d617c831a8bef004c33a4261807e022a124c31d0636090e1f38dba840f08241058d7309f507662cf84c30b7d06f60c9824882ef05f40bb818114bd024605e8261037a00b41218207050e17dc0ec404b809602f41308090982b124424e814e818316d412d4037806e0302242c0411829120e24282ee85db14fc11982ed05d2163c07584830a713786250842e9bbf15a41f385be958709d411f4ab787ae0da253aca7503fa08145614a75956e07fc5584a3f9b7216fa50bc4df01a21382504ca0902b6055c50b4a099412057453a4a03947e280a6eeca3d02b2290a51fca4502b228fa53ec15d02b629f26edc1cf04710b960c882e501d9294e52a837514a50176014805c9bb3025c05584029baf05346e9c0111ba537560c9814c859b0b3418c4a0780d2019c5034dd380460d3a138c0cb064107260e4827103e137465db8dcf8562011416243df86560f7a6e6c54304b1372e24884af0911370e13c81f69a1712b46858486973b0bd45ce8be69b6f124c66747c1836a12c43e084e49b27046409b433986720b0a603cd95004e03cc1624b938b422e4a5c2c2b1170a301a5c9c2b117020bec5c982d29acf041c5c04ccd83aa2f2a663c5910b161122628c107182518c631884f49893040c1644b27964e13ea5e2c395090d0af625c8d9281cf015415e80e7004d2d560c3814c82cb05940a74b53839607d254cc0db02ee04fa52cca99152a10cc52c4ab58926331a2e2c5c50ca103f602a805301f9189e30386268e0b14dc1cc40fd835203f4098470180ae015416746fb8336355a37ac37115f917862f086f50df61b4e2cf805900aa104436946458b4e1912369c4b9089d1aa62d086448bc31aa42f087051796075438084f70cae19c4369845d0b552346098810308ed1b8e62485aa8bfb125c04245e199561aa22ccc4310dc61bbc229870487ab0e6c2a083d516a915fe25388d0878314f45e243bf89222ad20a2c497028907a62cd859880a30f042da83be80130dec017805c800717f42e6805b000607a2000c57f06ea2d4c2f08009000201425bec03b16f90a3614c828d015d2c562488db69093011c5e7483384f6237a402c1df05851f065e382ff05fa0f6c05786b581a60c82314c6b50c52355c3fc4629900a31cc4268ccd07d20b643b38c5108a211c42358827102a20cc3e085ab109619c42a883f70c52212440e833f16293146639884d199a1ad46b38dc318a1359e40a83e9106611743e0884b0aa215e44248c3b1acd1f0622e85ab0cd619c430385c3163a1f040ef82c901de040c2108826869b011c1a64dc782360adc1624ccd999a31cc4264ccd8d6a33346e184e6999b11442388827102a314c35a8607199a371c2714ccd8936107c19f881c8d6b33346e385bf031609ec0da830b1b861ad435981b3015e0f6c26f8dc982562dda6e3c4af107136ce0db8db8999b16242cf8595109a333433586530b160b0c0ea84f7108533362d584511b66040c6664dc585060c525f7c55717dd))) (q (q (ReplayFast.packedGroup 6 0x119c08186f50262164469e81b88d97075459346b98a421ace35486b88d632d3c5bb8b7303aa03bc377870d0d330d0c6b584228cc31a146f7868288c71aa4330445d8d32118c22e86dc8d331b3c22b86cc8cc3198402a8053026a040c34c84b118651a6607785210d721a6c351869f08ba1b8a330c05500a62cfa290ccab196e2cec33085230a421ac4344c69b0d5a029c04a805900360034236847308ea1a8c1a8869f080a1a2465140a5814e029404a801b001a1b54236847308ea1b3c1a886cd0bc2101468786d10d9619242b44661967611cc00d800d196e19841a880a5012a1474156855b1676029c23a84050d321a3a330c6610a961aca36cc6db0db21b3234cc05900a61a6c344869915c923460298ca103fa20de0ff89b08ef325f41b88a5c8deb028c04a805500a6308c0dc88d1026d1b0e17c8d5b11e517562da8274884f0a7c21345a5840e27f437a8b088aab01241d44511842e3694098442783620c821d7c58f0b1616446b4851a86a714bc28d42758a7209d46ed413384e6349203ac10317022dcc34b807506a611c4099407596e216440818075085e124c21684511972162c5c682c903aa2e045b987fb10ca224c4398341164d081e5fd8df313e903c6078885f07de21b2078c3eb07e221e203ac5a516e6040c5c0869716e2162c5c682c903aa0adc2c88511067a012421382410e0a1b0c00d8b7d106e22943bc886f10f60fac1d784fb00ea194c32f8a470aaa22ac297820714aa15cc4fe81ff0baa03c45118a828aab0a6c2a18baf04b615542954a4787fe2fa40688c88906f2dcc0818b810fda16945b9810305922e0419e81d508ca2c9c3fb46c38d2a009a213c103059201242d28b7317021a5c5b882b70a2220dc21386c3004d109e08182c900922dc42c58b8d056e16445b98b7d065621d452387c710d222943958c8508ca01dc49d8893084e040241bc1030592012419e85a516e62e0434b8b710b162e340ea82b70b22144441b87cb0d8e009c4378b7d148e21ec39783eb00ee0eba41bcb7302060b245c088370fd9291e0818b8109422dd448081a902ea30646cd4837867a07542328b268b4b2dcc0818b810fe9144615a8b7088ff11ac272415782ae056c0ac8a4682af24e40ab8a1a841f070401d820f01e2018c04c847f0b4a14441588593106e35446fa40c9842e03241904df58076018c0298093056216944238de78ab62252506caff16160db45884837841e00ec0e080f1023e2e02035c4330ffd0196032806b14191fa613f82850fd1044603381108fff1d7441b82d90ffd29ee15882d2908f164c401c419082e009a0bbc8470ec60b644014109821205e40bb818514f51eb622b84610f591ef63de875305061e2a6e6c209198533c667880ad1b1910962128b469b6f16fc27080d109bd32762cd8b8c879f0f841e74a998c02087a415ca9910563272574cae9140136ce26a83fe8e0b077c16442e393e6138a152c3e10e0909160c882e31be9013e17c82e8809b01340278a6481e3018c04c81f081c7014c01c80e2816f00ec1d44031806202dc12280f0831306540c4831d0549090e12185be9b4b062c18b826d06160ac42d082d482ab05540b64d9782da05d424b8da881d737d407580a3092a01a46ca4c9d8056330a511cb7705920b140ef865d16ae025c5cd8b91092e288a0aacc9d02a936360698404997b0c6c6d9832096c3126c1fb8585078603141de46278b2210342078d7b17d90ef61e18cbd07790e0622a8b610c4e0e02667c5a1095e16fa064c0c916ad31860c583d0816702cc6304bdb882212e4667859f17b611226bfcdd30201325664a8486983f323c21dc43b17b6307a69ac411097236dc2cf8a0717b6113c647855b07b934962c585911c0d03a60748e009a17162c2c8878d839e2b0a080c78d091903ae075815281eb03d4080802681a3034471b41bf84c606fa034c38b1bcd012e034804a98bb1244685491d8b1a24725f9c0d31c112dee2a28b6e84a309445bd44d3819631721dcc4d307712df624f8d7e80bb02cc02e4b198536373254cc1571531079e0fe81e69563150c6d24a0789262fca0b4c1691561063e0328a0682ab063c0aa4af780a62df257ac53b1b2d247620b891c93e7124469a49ed892e36324f4c49b09cd059e0c980e102ce384a29bc2750a6e2f921bbc9e913da0ddc1b9836f13d527a64f989e906fa0de44f849e995ea0dfc4f449f393e62bda315c62b1631343e6878cff18d9192e32584ce99f700541cf464b982e192a612cd2519cd300624e8c2518010ae62d08d4905720c0467d4d73893a35ca71bc3db02c9349667f84f4960f126c69249f393e62c1a69bc40b1a6e19ba50bca170806137a704c3db1c1138d66e78c069c6715840574e318ac202bc25f8a3e897712ec6cf4e2f843e38b613b81f8985f30bc1614d9b806e04c26c7c2fb1c29092612485be9a5314f459448f385f209246a948d5897234a2464c4b908222ffa3cdcb8517950f3646488d5068223ca000c3cd000107666dc81d917dd1e462848dc28f1f01646cd478d829a054c0c98486878f0f1c3c6879a86c70ccc1b1478d8f1e0f1c19f879087a7011c5a843c78f1a1e3a1cfc3c7092a0e7c028435987a610cc1ac4d038b3a16fa1e8c5f50b7d0e161e883849713062c0dc809906150276049809d037103960728d0295af) (ReplayFast.packedGroup 6 0x2ca420c814c85af0ffc0788944854b06fc639886e840f0034053886500ae213c43581bf10de16542b086bd095e12fc43382071b1a0b5c1218563128a02bc07880c505490b5e0068db9062e03144a280f1054b0e3c29e89a884bb02145c78860840f003443284bf00ae213c43585610d7a158c2de80af0362015c18c884e837f21ac2a5820700ae213c432886b01fa097443181bf19221fb212ec59f09722f6c21d855b191d081e00685a900ae213c43588650d7a124424a849310ce0ffc0788d9912b2251423b81b10b3e15846df41bf90ca129c257886708b6342207ec86500ae213c07e85ab08a231446cc84af1ae503f64358865092e16dc434853d10be19ac3298c4509ea31b40ea833d1542218207bc4af09c1015e02b886102062e043f6405780ae16843f64057801a21ac43286bd00ae219c257849118e621bc2a58db705b221b4228876b0fda16ac5fb86710f86028e2e18d6080af015c22884610b6221ba02bc05710de0b643b587ed17062fdc05187c2814f152c435405790d6219459d805701461f0c5bd854b010902963238db4814721ac432854b010a125429e8725033a1074435886510da02141c78069012a0fa432483c300860d4204ac4cf0cce2c72042c869098e107442f80f107fe0d2c0424057883a0c3443588651846125c5c18591183616dc02b853d10be36cc078834b10d202161a2894e80b3125431740578b2a367c1e8405589721122029c56d10d9006e16b81be802f003408280f6801b00344fa80fc801b03f42f0801708c632ac617801b064200345118b69189202943448052803703f400b8c2f02560b22006c05701fa005c161858b0b5e02545e080fd086a129c231827d053600345c780fd002e0b0c21a84a714160b2407785e10de61bfc37083f10ca2305c31d400d96f6005c161858b0b22025400d800d00aa23ca02bc0fd002e0b0c2c585af086a129c2c880950036003434088d10da22f044798b7b00ab2a0c15285b70bfa0972029c70f0dd233d4384401781fa2db465580170d4500661b88ac6802f03f44fa86ad040e11cc21a84a708c6029c02c805700a6006c006801911be2c9c65b8c79195e1aec22e8433010a005c5b4868f0ab6079402a8bab04aa0e7c36c863480ab016402b805500a6327c530820b138902162dc846301fa025400680191a36152c5d3857b0aea079412d808516f61bf200bc0fd13ea10d4103847308c632dc6578c790d5a178459386bb08ba10cc0518017029a12a465585a9061a025402c800d0a5207ec365821905be1adc04183210c1e0fc409585e71472294464c8a86840f2cec07ec6b3080e178435380fd040e1a1422d85ab0cd6181c20080ef02061982200c4070d4e0154029843108ee04d2103c2070802086420482c902062d3c35f44098802081c10c84070d66178464184610dc5101e35386b3040e1004051801713621894238845101de101c10c85ab0cd6181c35682c3169e05342c88dcb0d7e37bc379440781fa1acc31280ef1362114423886e30d05081e103840708a21b5c35886c6880f118c07e82070d26014c20082a1014e01644d886d71b1a0d5a103c46300b2014c00d800d040e01d44d885e108ca0d446d380fd00ae014c340822503aa311c36a42078d4e114423186ad080209f407e80a300b2014c00d8017080e189423880ef164e053433f82a10c0616ac33586710c0e170c20486cd0dda081c2b94409814e025402c8053081216941038cb309b6135420183b30ae6122c37f44099bde1b3a203c43108ed100623181cd0812101c6548bbf0801101e2f085c508c610241f480a7012a101c38686ef080a1b5c22f8bf91916066c65a44078bc2118c1f480a7012a10145fc819b08ca101c267446588ca118436645c5881203f42ff8ca908022dbc343445d80b201540298ae7130a29545384409881210c603a8462881301640298431081203bc32285ff0bc211dc34f845d0d9a171436746458d52191434d46a980b2014c34f84630b32102602980550c4a04d423b8b8108111a7e65783768c4b118c02a8053036a04c22ffc1cd08c510c602c80530dae32bc1bb846308621666095832088632ddc36340fd8d6610c407e846b136103f607e843108c606d40298055026203bc22e86a90dc61a7a218c0fd0bfe10c42cc84770bc2241c07785c508c6189434f45ff81fa118c02b805500a61a9c23b845d026e17fc351820b04061c0418b8ac08d4f1aa4204c6d30d4d03f607e840902062e04351440988ce102207ec4710bc2116c23180a300aa014c00b80fd16e6040c0a681311702066c68484a70d712cfe33885c31c492c9e5bb812b1aad1b6e36d82c69543041c5f685911bc117fe02980571396118c2ff81ff13ba1a8c18b87009417016402a8a0a9507029c00d853f0a8a0e62468c8d10406328252ec37115411ab6231805500a606a435646cb88c6015c02982930d9529561bd89868d1f2da42ad868e948f0d0c6124a2397f2118a4fac475136111c623889b188c6015402981b5026d25f6159804e91e7118c0518017091e36246a9814c8deb12942db46dd8926303236dc591085d1b2e0ef821e8d732ad435346ad81f604c234ac2b3028d14860838c751bc1118e23184510d521ae435685210d2a1b2c5a745218d521a6c356833d06861a7c29084630146025402a805308e2)) (q (ReplayFast.packedGroup 6 0x104425d469b8dba375c55a46958816124c246c10101c21232349c40b0b251a3e09282d48d131e8422d87a28d0f145c2234685809223aa0a9c0e102a51a0e25884da837f12440df42bb8576361a340c5670aca02ba307c5a10602183c15c467f882e2ff233ac1e11c3d19b61588b810cc30f7416146558ffa0b643ac464796ee0acc16181db03c2191607280f30915157e209848a836f06dc14f83208abb0fdc4f444c78206321a0d7c293039905c60d78171098e35ca11ec55d0abe02ba0e7c1cf047918d619986548c4f13141e840958b3a0252312c4270a09186624c840b1826372c2578d068c1f03c433645ff8b3a12a42c945fd82062e022f6c5950b7a377c0548d788bcf10bc36d840f081a078c0ee8026868b12e41a2428b85160a5405745e189c637641e845d781322cd22e2c4c1015d118e18b824285f70bec34b84628b8336a45c885bb896a16fa04ac565012909362ca8833049a0f42021c04302e515a61e88cef0b7d133e0ca844e84d3086c2eb424d815615a20ecc55703b1070e17c8d5b056625f416186751aae09340e18269034606c4267823a8a9f031404445319ade0142006c00d166d14160068dbe89eb003442344ed801a200a26dc00d1b6d135600686268487003412140f5801a03d2267c00d1c65034600680d08993003471a44c7801a3002124c00d049112ce0068e1881cb003407244a9801a3312245c00d1b0111ee00684ec88e300342a741d9801a0762232c00d185905960068164851b00341464463801a36e222ec00d0f8111360068d9c889300345ce443b801a301a21ac00d17dd10c60068d008833003451542f5801a0bd2204c00d1b290fce00683f287eb00341fa4407801a348a200c00d1af50fe600685c08523003414843dd801a1132057c00d015d009e0068026879f003458f40a5894e02921e1c2b3060a06f446f43b989de31da1d2c4570c710e8e2578bfe873712bc6e58d1109150e1e1ee848e868b167c60f8bda81db03b424542ed892212bc0df8a170b123172173c20b13850b961a28c0f0cbe3892152c5a11b1d08d60778c04828f03bc0ea8c04828306541e84095801a36fc14f8cbc80af14c42db4053833a0252027c05300ae05042ca8147009e237c5bc8be719aa11f437382e6828f050402b8053009e051c46f82b30d2a33542408505196d051e0a38141009e16540298c091bbd051e0a38234810b02146b041478282165402b80530566013c0a382eb05d20bb4173425d892a0e3c1d282e5091508d60a0804f11bd050612e8057028223c411a845119fa23fc248859f037d08d60a0825d11a623c402988ed188e1b8c0ea80ef1815050612e805700a60a9411a839b097212fc23b84590786125423e847b069635244a1895712a2037c192893f01ba05f40a085ed0c320e8c1c38959074e0ee449d43c384ba0a9402b839b097211641e1439f91ae0fe4477439b854a09741cf839b08b10e7e152855b0a960e7a1e1cc1b04ba0a9423b855b0a4a257a1cfc25d0a4a257c23b839b8b3e013c2df431f801a200c5e2802685af1244257858d0a66121a152c0570922014c2db804f0a622f9a12ec103046b2ddc0294207801a27620dfc00d095e31946db414981e60582053c1b31629013e0298301102a013c0298301014e014c2dc85af0a96156c02b8529056630440a44161801a232a027c0530602013c3fe414985860b140f080f301e103f66b68c4481e300340ed8d7b09de211a053c00d00a60acc16181d5058a304440a881705b21d645b980f3101635ec40984ef18ee311c22b880c810b311432f405780a6203c1598c230571013e0298057009e12bc25980a711c5013e006805700a6021447186c31aae029c2c58587015a0f3c027816116b5021602b8053097a0214053c00d05f2356c36186751aae162c61e8235009d021602b84b9094e014c474808511e2350c37d8d08810b003402982f91ab6355202bc05305f2015c63780531a260be46818cdd121e336c60c8c3b11be029c04288e111c6152c2988bbf118d021602982f91a26243c46f8d031876336c60c80a70292281c0428bd6814f116423b895d12aa24fc219880c810b003402982f91ab603c202bc00d00a60be466d890f1ab6015c0428149014e03c65f782a303620c7a053cd530b120be446f890f17ae121c503849508b211dc1ff8958810b237c47088e311b2239c2a5845b014d015e02982f911be243c042805711c6239c2a588cf014f239453b85aa80af354c2c482f91a06337466d814b0292124424380571829021602982f91a06337466d84990b6e14c44718a0700af2f5c2a0839a80a721940428867092212bc053819b09c2114402b886f0b5619c42e18b1507d2014c4354057801a015c4278865010a219c25780a703362c5443586bd0b2a20cc35a8e3080a7152c029408590d6152c43580850a7a2dbc432408590da131c432885f010a03c443780fd037e366422d84931a6a218a078c59511be129c67283c319bd021626383ff01e2081c43284b904ba16ec042425d90c6131c02b884f10de116c4ac807508ed081e07884c707fe217c43680a712b6132412e886f037f2cfc2d54085971a021443040a7801a015c427886b10ca1af40df886f0b2a1584053820711be28fc17f82a510ce0e7c0d882d68787199c712439f892a0e3c29e8bff0916) (q (ReplayFast.packedGroup 6 0x95400485b706a20d2c1da832907420d5c625407d99660fcc2a3400988b228ec4ff800915fe17242e9807d0bca2c441d083fe904f0d9c40e481f80ba013a40ec5a5009d1e8e2d4852502d214ba1aec28f015e0d745f983568a371e8c28d481793fe02cc51d405d98761692004c45908ee2bfc51d89ff001201745888975102b0f5c6c64095843a14945e58a03012a11dc409c6d5063920462838376876f0ed41db480f859200e409487c184e2018a3d1c333169a0d8a285c50b0665062609b818919a51dae1018acf06ea2b42392c0c90f811376105820904062aa2214c42909ba0c82311c20904062a2c50e8aaf155629fc0ac8b62805b1fe43b58029005a1e8a0cfc725139104460fe8111132226fc4b4819f13390d664bf898f136a26dc08689ba811b0234407820305be1dac30680290c46281451083591449203e5568375155d0236016820901191c964e1836d1389000e56c872500321fe413282df0c26000a392c9c91312265c4f8872513f5203616280e90261202e1dd80c09007028423f47fd8b2e1a5c23f47f98406006600c837b06ea2b1200cc019159500ae015802912711fc64b6897106da25ba088c969139202e4088468f96fe0ac42cd868e8fdf27541b689d6822326044c889c5022227323f6c2271c5a0c6a3edc1e90eb1023616f860d0c2617e42e68cc300b602cc0468a1317a228523ecc37b06e229c23b5c2df0c26173466180b30ed51f4e717831a864f317c19347d1808e012416447c993b6265c4e8803112f11f0e10d87c1985e1eb609682c8805f00bc51a47a3805e287a3d0c963173225923b5ca1b06ea28622b9c3f10ae50c9e19380b3173e24e22e2c97512c110a60698b04868f10a41a385c48ed3163c19d41e9839a07a423a8c2f042e1b5a3acc3db0e5b363467c83208e4b099408845739aca15ca387c1c31151115622a88dd11a6114c47444558e1e32fc22a891a8e1f32c4486470d82523152314c47516da03bc095832104fa08645e5884b093e246c4868a471259159e1f8891b121a24b42b2c3431ad6339a24fc3f10ae6197c303849f0ca2070c442449f920a322c48f438186aa0e021cdc5a1037d0e662dd8491093e12bc07683e107320e6c011814c893f0c0466740a78b7615942b383f3014e02ba07ec6290e1a20f4421849f104e11842d5866b01fa1fe224fc843093e040c2d588390dba0cf4675470d9086207441e8d17104e2dcc3fc44bb91b612ea24fc49f162d1c263f887f50fee345c3f747018fa61f643ed8adb0fa11bfe1f78b1c8dfb0ab412d40f7892203da02ac4110b3e0152270c49509c104165cd8104893f127c5f544bb8b3e12ea37dc59d081e164a177c2ef1b22353a2e2c2f9058913565bc8880898701146644449972a07245f3442597c6041c2aa85208693130c2e242fb84d607e2034c0691a790be62c8834882930acc0a440bb85f20bea000c0bb0001103e2c5840e85c30cb421242cb805a3732034cc6709a9019e24a806880cb019c032413385c204ca074c2cb01d106066088448800b060400246e98a7e25da22ec46b08b9039e6ad80e68d6716f412441bd940602520b4c1bd17ee077c62481690a8a2c8c6e086b282d306f4402858b0e0a37043748c8105260924190813302d231fa374c1bd100a37040ef8c4917ee1ba4359846b178e12c42fa8195198d1ba60de8dc103be312437d85a9009e116437446fb837a37a4402858b1b82103c44a46f38a8a01fc64b46b596022c341b88a00881f164435a8dca815702ac34d41bd8aa206f2206c591081e103420082c68dc313545be8016855f0d0c1a0887083db130415741bd8b3a06f40f686e10bfa0ac4168830111fe3334377cc4711411b8670e81bc88ff159428241bd8b3a11fc60882b3037a05246118b4f004a00542758b5f0b2613d4590447f8c5211fc0278b170dc11bb62c88b7d06911b8662986530dd2040c450889517ea1b7223fc64708fe280c341c565055d191e608864688ff16743708565096211ac1e886970d06025c707847e8dc31b84359c04f0d661ba645085ab19da2212370cbeb0926225236dc0f508020b221a4c2b501ea0d24204430595ba19a456941bd860a06f468146d998c216fa010c409004118963e4893d0e5a01dc43b4021887600840b042af8b3e1892129c253055d05260a48b768daf06d463786d599a6065409b46d38ed2201a368c1c3114d1b3e0f08c408d8f1b3c36388228d9f118422d881e8d9b06746f846cb832a16fa363c457105d1b0e5ef82228cc30acc3308b7683ef07dc11344078aae076404b81ad080d12ee25d84b907a11afe1228191020b30741624017820a07840ed8016820b0b0c16481050811005e204801705891af61598b4f17ca0ba235dc1a3026d0c2624883088d4f1a9c12c46b98186096a35bc545177d1ad625782450b7d170620480f50589050e2e08143095e0f42359c5a9102105c623581708d6302a417b8a6a85eb0bdc17a81b1080d16360228b7683e707040f944e7895e12442768be1090d0c262c684af192904561848114872f15841cb44e3886205d2270c4b917b9137e271812b09bd0fe618e84e107f2139a344c7ad0d111ab643e845b11011aa645688b508ae22c2353cd1904b503465d780d119111a8e04d80ab037116ee2d083090b7510565b384148d3f009400a81e48977) (ReplayFast.packedGroup 6 0x26b44b9898b15d2099405a810e826709542d24029800600a40bf802f859200e40948bf90f8100a6001802f18e22fe4150851f0a4611dc0d1808d00522f2c02dc2c3056a1f4a014c04f000600bc696805b000600bc5fc811d05821b3c21381df010634b45ae82110a4631c423b84590a3e0a840148c3b06ee16e45a840bd840207c2014c30d0cf200a41da834a805f000c05e802f17960b0c16485910b1603bc07f821d039a0c8418d845908ee06c452f813303ae2c6404182470ea61b8c3a6402f817a08740e6832108ee068c017808d97020232017c21d063600bc02dc1c30d7d00be00180bd043a073423b845906360a240e481d705822d7c3ba402983ae15ac0148ab70a162caa014c1cf03e22b8c131805b005200ba0e4c32103620c6c0e485530a550a260e085091b450a1e5c9808e8487011433741f5863a04dc0fa8476843b15ec0014201840619a416d86130b9a02cc513837b145107d60c88c14817b000c05e82c9185e04ac065c57b064102f600180cb064206045c08b770d2e02f20dbc697036d06060958b3a8197000c28e829b0f2e00440658b77058a2e0429886970b160602065c0030536147402281e504aa00941b3804f0b060a8c1bb80cb1a89075e0eb81ff040627720ebc9cb04162b020e7c2871395072662d8164836f0c8405ec1a3036210d202dc0bd04020a242e5805a835f2af41b88abe8303090c18e40cb8aae02ea04acc3b0675000e001830d00fa02540e481cd18de085c065826d17960b0c5a782c91a4a134c01c812d00c607ec10e8304812b000c22a807d08ee02544af41118192203a04ac003012a086c10e8c7c812b000c40780c9000501f639287c31841000e04a8003022207a4637807d17960b0c11282b51c5a05a4387407d8222000c63781b5101a03cc0e6828f036e06bc5ae8b9314061b5c0c082ff00fa2c5444a418185821ac45af89f3030201f42568d4e839323fc4908ce3122d044604a8003022207245e582c3169e08a411282b5051e07e40b488a883931154088847700061b3c04a89ff033e280c010804f05960d2c19483b70c11067e0ef86cf03f60c345c082db0c26173440b8083172e2eac56b82cd044d044604a8cb6803300640cf4095800604440e481e9039a06d404a41c9800604441648b4f039230bc3d188a8839311dc314804e82231e8c0ea82fd1676000c0fd830d0f460b7c30685df043207340ef81e103aa11dc3ed842706420c6c041812b024a2d745bb83270d7e1e843e48567009d02366e381348007000c046811117960b0c1648b4f0dae0ad4297809104d62d940f3411180060234297800901a72e4c409408d966616ca001c00317960b0c1648b4f056a03fc0eb86970f1e034c046804e81a70ebc0fa82e2811b14bc0eb800305860b2407f8b4f1796072434b878f056a0adc20c812b024216a423a831d064209b413e82a901a6031416182450b222f2c2c58a5f056a0b2407f8b4f0d2e10ec19181cf01de0c34294835909fa16f4046811083af000c164812b169e0bdc435852f0392000c164812b0586162c2c88bcb08ea0c74190826d14be091413e82a901a6031416480ef06b2188c2b2849f126624540eb87e68acb243449687e103af0d0c0eb89b286b31ec424f87ba8393000c16482c306b20724027435980060b2409582f785860ad42c58bcb0b5e09ac5b282e3937a1d9a0e4c12b0b1614a4297847506420a6440185c90a09000e00187d1039209566be835083930724001834b196e2c9423b41c980061f44294852f06960d442cb8025003e07942e38ac3185211fa001c451000607242d48477039a31bc0da826d101a03bc16082550552026c06982e30dc6234a171c5a506d216741b14255839216a423b8c6f036a203407982c1039a09b470582550b6e32cc2688491112a0bdc17141c983aa072417ec8f11242245c2b28934839332dc001c7a3009e0724294852f0b2e11d42e981c30eb217246d5824905fa1afc001880d03621ff2001c0110b2e174c700835908ea13f418681d5058204ac19082a9013602c41b185bd0006159e2b386d08ba72e041588dd102420b520e4c5290a5e165c23a87590b920724124880d05fa0bfc0d88803015d07260f181dd058203cc0958321175609542db84a903911726381870b0dd633d438845c78b2e078c5bb8c11056603cc0958d450cc212a42c9832105ee105c590868c8a63380428843598c6e2e5418d42f395fe27fc6d3837b156e2c42165c9ff15fe0dec3ac8b10850f2b241b88acc839313d429884a482ff086c064417d8452089414781f881230c340da812b161e047422c8a8914e627fc55c817d041205fc5758091000e2b740e48ad282ff0c5c5b28af302fe2b4a135c1cd063211dc36a41e788b211dc4ff8aa715722b4c36a82cb15e6171c2fc81e683e30b6c334860d130619944c9411182220d620c4cc11056613d2047c6d503120c62004c1b508ee11644ff81a3061a0024575820b011e0044135811b1c362edc0f8426b861a373c6e881f199920c12047caeb017a082c186824103ba023c0f88ad304c634c414341f184f207c2047c0bd04160c345c082db023a184430a8a730c16173c0478286801306d423b845913fe06c40d1830d17560c5c7018be715e62b740828a8900120aa41358ad304060bca004c45908ee28ec4ff824103c6))))) (q (q (q (ReplayFast.packedGroup 6 0x13c190812b039908766ba8320842b0484222421383b614943f6420d8a5e0eba100c69f06c9036e00080db05420a6c10085a71c2a0c5c2d38bcb0ba6364a100c0db03eb0a8c0f8c001140607620f4c1e9058a16442c58bac83d304740958446817b02f400c41b78fa21e3a06dcb93036e0c8418d800118220bd45bb812b023a0f941f38446800b25ec4fe8973133219f44fb80db0009079e056809b0551075e0248254839f2a941ba8aa2839b0d5c33b80e2839317146d340cb8392032c1b8837b15e1072657789e306ea2bb20e1c4e903790606345867d06e2282449c818102b228f20decab30abe009a0cfca4b149a0dc4528418f86f60dd456f418194860dc4522417f8a560ffc40e40e381c605fc1be837913f905fe4f7837f15f905962a085b7076a2f342c240bb81760fac1f8879c81771ecc1f687988003059405d80010592085c5d0416581f60002099cc67068e1482088c0fb1ae1043e1eb872c81c72bfc588837b13fd034e25084a3069502ee00081a901f602ea068cd3b069d032e4f2836d13cd000603a8000816b1f44039832b0b81023e05a8be880fb297c18d402d930a1f6454d8986805300640ff87f913ae2b941b689d4801331d4216400180020024016802917960b0c5a782c9140616442c5858f056a04a40718bf904e201f409680cb03860344047827481a307ec18685b506420fe429282131b5a116418240cb801200a4164802d025217aa014c02d0012077c5d480010052013a046c073071a0082014c217039a01f422c8477043600a42ad808d07fe0d2c5888aff06da30ec585408d843600a403e8217039a116423b806103be076c01d809101960d4401184ef011a0c6c13982390e1a2dda065cb1115fe01441b68b1b161502461ed840480bb0594190402d801201745e582c3056a00b415085510fa500b6004805d17960b0c15a8001005a08a4048855b0a4902465b487d2805b0024367805d1796280c16182b5056e163c5a78001053e0a4c1478dad011a00b4112833903f2013c04886d717e6145c1bb409188ee31ec63780cb1bb2145c2d2402d80020024367805d0586163c15b82b5169e0a4c6d6808d179600b4027852501221b5c5f988108123002402e802d0a4a2f2c0de8476805b0174617805d059204840958009042a0a4c367829f01062d3c16182b51b5a0adc2c781fb00020c342d487db16d20c741228c3b011a00b4027408d869610645e1402d803200b40f8405d8002152c00481db0002023402e81cd044e024423b8459033e09ac50181b103460c6c065c23d1c5902466538b690fd9017604680090d9e024402e80cb036a068c22c819f140600845f9804f053e0d5c1ae83fd05e5032e069805d80120244106829f011a076c367800108ee18cc63d80bb069603cc1608b931406013c06880cb00b90346103851b0b12032c5ea85a481970f6c2014091996e02360048001042208640e680910a4a11dc19081b103460234160811d1a56280c11e40919676000400486cf04320c84108868f1406008427781df084e0c6c5b481db0b5a04ac1628b770b2230ec5a58091069637dc5e14091800213bc501833b011f0e44282400982220022017c8f911fa24645de893080130024000853b061a024406880ff01962f2c0c782c3169e0ce4017808f06420c742c8858b0b1e0ad434b86bf08ee0a8c5b28275087631ec04189bd065604ca065c0090122034407f8001019606c40d180b508e200740f240cb8012024406880ff00022fa4190831d0a9a15f42a48369021e032c6fb881c821f01c417a8c38819719ec27881e48123000400480910a9214aa048c0cb0362068c0c08b8116ee1a5c238400980122f2c000830d05860b245a782b501fe05fc0e4809104d62d944de81e718f631bc1a58de3078e1afc08741c98a5e05fe00482c30b1605fc2d741c38ab60002067c0cf1b6100260e1817f196e00220e1c0d302fe32dc23b80bb008a000463d834b0ab6070c0f28429004a209a0e1c34b08ee14fc659881e82ff00040b5c55b0a5100be5d78ab102d61b9a001c04706a100060018001005e00a610b80c90e1a0c840308b810346280c21a40018052000c068800101fe2f2c161858b056a16bc0bf86f7031f0b0c15a80d117962d3c2c585af012105fe1868be917f20c8418e808f05462d941228477010626f4711834b02670f1c087ca9f150a28dc5a489ee8003000c01480d100020a840ed855117261fb2068c2c50b1616bc05d81a3036a11dc04640bb901a0c72000c0290006011400081a3036a04ac08e85b308b202d405d831b0f4a034412a82f3009d034618d82cf1bda154c14840bb800600a400080b5025616cc0da8459061a0c5c5ae85510cc6278418240b598b60342000c00317d20a1c001832117560a8c18e8be916ba03cc09080b503d235dc0998c3b0aee07d40c7817f00020f8405d40018006043c01485b709a200043c9417f80060c8418e8be9016a15dc1608133187600a408780450b4a37dc5b085b9179d04ce001802901e62fa4190831d016a35dc0f4812117562d74160810f0aa615dc0fa818f02fe04cc2db84d109221e4c1ea8001800215fc58183cb162505fe6a58515066504ce001832117d202d401480450266043e2c08cb2816b00a465b8476800302d41018ad1159e2b545488a650866000205ac9cf13a6) (ReplayFast.packedGroup 6 0x10ac00485b5016a09d2067cc6301421b6a064c4911a29031605480970101030e054808f0a4a07da05fc2b3081238ac02d40a18046124c1ca8100811f02a404b82aa81030aac05f4075872a1a52030c4b909da37ac1ca85330812343202ecc470dc6242202dc58f00561022022c6df0de21c1c22986f88073162c2c88199099d00ae1c68bc2800b095c12f853f1c0d0006002800117961c345c0401f95a607fc5754001800a007c0648005003e085c01d8a03000200ac16285910b161024030831b00720d6c02e40398642048c097844a80570014386801f800a0b2401c81290f82280c161800505920004096811f03da331a002c01f1706001200fc005000205c40028001003e00ac62d8406805700045b6801f000a00040d4807501f604446f48131010214bc21f83ff02fd007e00f8ba10009007e00f80011406101c002401f800a308c00f804f140601140e682c10aaa0ad40f280410c6e0adc159805b040200045b6852f005501fe1f8864a80b7001440e8bc1035a365c18e404585820acc15b800500020a3c14f81e1035204c408b8155015e094c1c484a31b41007e4208005800a06d400f8005000211ac6c9401f9406001422e8000800b00045b68001000a2f2c6e7804517ee077400f8c5b011e016c295401f800a2f2c02281dd003e15145fb80010b4e0ac46e7807516a2003402d8b84801b01b400688cc80b70ac431084b2808b0a94002400d80e6024c0508e0f00a1001600680450642007c002816500b62e8c0f883fb0186014202dc551001901160fa800d800a01d400f8001001a280c0628ba3021e011416482c50b1606dc028804108120d6c13183a900fe1412022c05b0a5a036c02285dd019e013a06dc05b0a5a280c00082c3056a06dc07f843b009e0d6c39680cf8b32038a02dc21300b5031600f8a03000a00041af80c505922ddc1628591056e06dc2048401008214bc027875906be0d8402880e3087e10e409881a316aa06c411e8e0c818b00040028361001a01d406780450bba1cb41608045018a0d7c1ee852f03ca071c0278dfd01c5033e000835f0439031606280450582076c0de85030a26089a062c2290a1a087a006c00500ea007c40a80cf001a0b24162863717560adc0db805106622e8c200852f009e00ae13580e2801b007c03a8005102a033c0068ba300562eac02280c4819f003c0368073018b1774028402b97460004161858b056a06dc07f843b06b6363402880c50a0900360028075003e00042d1836106be3634006821d17560114160802b03ba070c5a88b5880570b0402280110952122c6fe8441019e04da006c0050002168c03a804f001a0b0c1e981db03c2086413980e2801b0004002835f0d9e1022002c001000a0c8418d85bd03d10016501800500020a8c0ec40059406036c00081390a5a05ec002804903c6013c2d281cd064213640f4400580ea280c06d813902f605f400f8b77058a03ac00280010b16092419081b1001a07a2002c2c5056a079466b852d17560a645f9804f00020b142c5830d0b4a37dc2318505098232b40028a530ed600aa0bec0010b3e05f20e6c1e71b1905f603a817b0582280c06d81390a5a007c00083d302fa0f740e6804f0b3207220e6c1e71b1a20720bec3d3082612dc6ba821506422eac518805082f7280c00082c9058616442c586b3042904e609c859f000104e600f80751406036c09c82c3058a0114292800103b603941e982150fda28c440e4139856a14943f682b30b161b3c09c82c101d62fcc5d5804f0a4a1b3c0fd8001061a16946fb81ed08c632b40028a53005700ac0e7865b02f6284453e85d881b7154400085a3039a036c10682c5008a05f40e381c106a5083610681cd8d0600020bec2c10c8904e616182b50a4a05f206dc20d0585007e5c9801e80fb09941048203155d007e00f8b6d0001007e06d83ff000201f400f8a03051e0a7c09c825500ea091c0ed81e1043209c413981cd009d09ce6fe8335087509c600082c10812013c1ad81cd015e10fc0d18130848f1494123425581b60ffc03a817f0272036c2924215842a113a123c2c3044a0ad40fc421d858603fc2044139803e04e403e417f8696207209cc0010b460a7c501847e803f01f406d80750272007c0bf8b770d2e0b140db82c90a5a0ffc0008201009e078c0718409087e0d6c09881a30519007e03e813901b601d410e8045058205fc07982010002077464d801f06660d6c146843d08861aea0bfc34b02fd0876296821d04a904e603e80db048e0b245bb82c50c6e14bc1d7826f07ca09ac09a81390d2e2ee2135cb770592000421f84390a22340a132c9b903fa2722123c07500fa036c1ff852f0696095410e80450582091c027800101b60ffc0e6850f1bf9091e297881c843b0b0c4de82b516c908060f3820080fb036c03a807d043a091c131c2130591091e1ff834b0a4a07dc11382770632013c09580e2843b01f450181fb00ea036c1ff8001061a191c10e82c9058a1c140f0858f056e0d2c0278d1d08120d7c61585a506ee084429b83e104c62d5409280bc843b280c000821d008a0b040ed8644843b00042d182c30452087c2c8850d043901f612382c501b601d403e426386320354098827b179101f62c585910a5e095403e89e084ab0ffc1a5804f078e02ec57e424780ea036c1ff80ff0a5e)) (q (ReplayFast.packedGroup 6 0x15240b4408381ea020c4fc8022810703d45c180f5056204dc09a8083170e07ac0768894830f08445e5408381ea17f401181350a8203d42d4818708a2116424d855d035606cc33a80830439061e07a8137030d04d607a85fd026e03d409a84150b420ac45c0889518ae324c20884b902c206c619a8214826b03d45c181b1026a04dc68e8624836303d45c180f5026e04d401188950b420ac447b804f069616a41cc84770af206c20ccc1c9009d05ce1a78dd3083206f20a3c4ed033104de2a58022826b2f2c07ac023011f152c07e407580ea03d2011c0230bfa05cc04740ed80ce13cc649408f804616840a38451170619d407681d3011d039e0128020811f023c073889481db0ac40798135058d039e0118b83011e051c22885a901da235422c408f80460ac40a3808f18222d3c5bb81db03c216841808d4919b20b4c0708c3f01ce0ccc12a408f828e114401182b100022e0c33a8bcb03b62e04079808f170e04641dc820f026e05845a6809d0962349a047c023028e19d42d4808f1796076c5c080f305621b042d081e908a2091c23285b50a7a095416885bd09b6033a12ac451041e08442e2804e826b044c15d820f0269091e1038027066e14e411cc5630471023e33a8b8300ba023c22c4147804617f40118b83028d08d663284e6828f008c33a814704572ddc07981d3969e3044158860e828f051c0b9c55b02d1051e0b9802318a6194c303889309ee051c1234173804619d40b9805d80ba03b20b9c1730046061e6298653114213dc44281d5046a1b8a0b9c001004616ac33885c302e6061c42c88a31ac21f1a0b9c1d302e607b642b885110b2345c42941d38456228a0b9c66b0ce6193415881730dc603bc16381d5188a21d444d86cd0e5505ce44087270d9a21c2076cccf0b7612bc248830717c203b2047c67505620ee462b802080bb168415885bb095e319416b849101da13d466881db03a5008e0478b7300ba023c1598b4f03b603f40118c1103c203240a483b904a901760478b73011e2d3c0ed80fd004630440f080c916ee03bc0ea805c811f008c07e855b011e31ec0b941cf893a12bc6328145002e009400a831e82e7308c420817301f621040d581ed0d9e073a12ac82108ae20b20e1c23d05d9023e00080fd004616a40e187f3047a023a0e1c0fd0046156c07e85a90fe608f402785250696254c1578883067e21d20afc589161e372a011c0fd02be008c0e18709038f128c37281c6838703f40af80230386084e07e87f31192084c3fb81878b560e3c6238ceb03aa0cf432483c1030e004c01f8e2102a9084e356845708c222320e1c0fd02be008c38440cf912621fc4398d171121015625c859f00aa1b2c1e8402381fa057c01187f280a7225c3e288730e52222c42a889108b60fbc02940098206119c16481db0011008e00080fd02be318c249840b004614f41c78bff094e01a4370821318261bb419e8451058e07542d5866b0ce6194c32684f911361cac6da885880d3102c24981070919008e2498c6301fa033c083801718a201a43e8802500460e546b181c3063e0af460c84bd0262158c21840cf8816318c07e85a902be028406781030dba14942fb8dd3069e00f42008164819f102c2ce84e90d260ad415b80ce8497124c1a2408f893212bc16b840b0142122437d8525011e092660e8b0f1bb22c52047c6dd0d3617dc1a780a9011e07e43424247884221fa11ec4af05ae0e8c12e8d2e845721e444e8d17110d0326257849101920c7a0afc54b0566308c1598c11048e0bc41758b7701c2058400082b307722ddc0778b4f03aa0bc4174822b05d604ec5b9823d100e20fc41a87231052057c1d285f0847b0acc1dc823d04921b1c623424985661efc418882504960e943024247848e0acc608814907722dcc5a781d50d8e311c36382b310761efc3908845104a0a0c0ce86390c3a0c52123cb7701de2d3c0ea8001056630440a48b73077208f63548c470dc622ca0e8c2ef03a208a669f82251a9d089e4d1869106f62972112c0a904763642021c043017d00be017812315f502ae0558d7e843b0fdc5a08df70779084e1e28212842f0b1c15a81648427103421741f18d4633e2040c0cb06d20d9c056809b004a0202055c39d07be02ac67041e986662d341b5417383c2077c24e85910b160adc16081e9120207c40b9420d93422a541b88a9284031de452d41cf976a00de1298087006e073a0facdad043d06d60da808104f2087a05fc2b702e602fc48081f1810e025c5c841ed893a03ec42081ab04d107a624e8daf17b212ac00b833119ed079e27f864309ed07661f887d4839f02640fb41cd8b221da20e3c017005713bc715802a838700dc6ae41bd89de2bd20dac26f055506c61bb821b035b28340d68afd06e62be20d6c37906de2c220d1c1a3009e0d0c19f881a8347013c40c8341104906661ca833a812b14fc402858f0b2211b42db84a5072a02520becde504b104e622885db08b1048e0918139122505ee5ef8a9882e3181c2118882822f16442c582b7022d059611482fb0449036e16482c301fe16442c5858f01b500360f081db011a14f40aa858f0b0e13bc16283d3001a10ea0aace29178504e619f834311f5048e1a0834311e9045e0888073072a0082088c5d50201043e21c838681b7023429e827480130b142c7858b0b22) (q (ReplayFast.packedGroup 6 0x182009c023003a00145bb82b3100a2d3c68e81e103b6304400581fb0026302465b8d1f167616541e18c3b0432086c1a5804f03120c241ff814901e604ac09084ef03a6089c06a802d047605e4057884b107a0b741e483f10c26068c5708ad9009627aa009c023003a00141598805169e076c005803d16be08940a58055007211dc1a5801308b2254201ccb770566124425784df00720c0c1fa40558a8e3054017403d8a96001400e8b4f03c2076c60880c9004600f201cc5590d7900760028b4f03b630445bb81e1003a0394159880505de14d4686401d800a2ddc5a781db03c20acc4028229003a00e41778c73094a015a01cc2b3182203e41e782070b2a164a00ec01d004600145a781db056620145bb82291a3a002c00082b901e6152c252834b00f2053c0b380c31bb204b4272401d801600145a78023056620140ed8b770452013c60d801c80472dcc002401586aa079a009c123073d00262cd82b105aa04845bf400580160004009800917ee201415a80050496005402a8ac31bfe008a00ac4b90b22167c2b085bf07a2020c1b28038800b002440282b5000a00545618dfe802b004c5b680090102077c6244005801220142c781df17ee004c29f801518b21804118854b189202542928004812b11a437a40058012201415a85910e0a077c5fb80130b3e00140b28295023e04b41a48cc680130024005854b1a3e22a2004c01316da002202ac59f09720154044c14111bd02060058023803a013a004c00b1152004c005804f00122db400ec34b0a4a048c4a940138002004c081801d1a3e31cc59d8c3b07fe013c1a5812d025602f4113401d8156004c079810301fe0074402853f056a3164013854b004631cc59d834b0129008e01180ed0025008e009801d100a103c0a982b503be2fdc081800b0696149403c8bdf02c900760098023196e2cec2ca8121017200040098103004631cc61d8b3b1a3e0ffc027834b025a04ac11380890242165413080f301fe007404082c101e21a84357869d0d4a343c35540bd81220abc49b894f06ea2532048c85911360674395408183f603140488065183a087c05e83111862020200ec01d01cd02260118b3b196e004c0908595011202e6158818705a9022600981530046013c59d8d1f18e60ffc61d8103069604b40958227024200b40bc859504c2002c00081fb017e158c1558089186e330405e82dd0626037430a81a313aa28b405c85ce811306d410f8025168e072a011c01301fe022406780230a9603b6081803c819f152c06740e3911e21ec452889f1a1e2222067c0890026040c0058001005e0286257849105da0924244858901d901e6027812300f1024630081f48113002c009810302a60984027834b0246152c03cc525146e02845428159153e04ac094807901c5004e00980010e0a022404880cf196e347c027834b0592075410c88a1055e13ec32c863d10b61c0445382831291035e0ce83aa819f004c055c00b11510246205849301561b72044c013112900f6005802e8047152c02e40139702045c65b80cf0026045c68f8b3b0b2a30ec65b83ff007a0d2c02780230112000438281fb0262089c1648c191a3a08640c080d501221ccc39a87310e6e0b9439c40918696037418981370fde1d141e6819f10562502044c705001600040fd809d025e04945c482c9005a032c0f0809101e20b7406b81830c19008e08b804f007a0d2c68f8013196e0ffc61d85950e0a002c00081fb004602fc04482c903b6086410d8239026a06041138743026e2b9456c80dd064e08bc3f8413787e20fb439d41358d46022a08bc013007a002c2a5802e812307842c78116805f0d2c027845908ee0ffc0174013807a1c14005800118e6152c00981c30922103c25782c701220d2c02785251a3a162409180a11876121c5278a3702ba0e4c54f85fb025e05fa009c03d18e6152c382800b009e048c1a585250026293c51b80a102ba056c54f8a85034a0542050c7410e7e291c3a3403d971e04d420580a118c61b746e9834f080200f42a58525042d04d65c7810f8016226207ac12f0bae2cbc0fb40ed892212bc04840dd86260c4457285e30195033e10d82c8817f025c04d86268123016c2f040558b3e12e4208805507a216fc2278191021d023e5048ddd1271013625781450b22162c026408b968a1b6203ccab70391019613c81f8800b1b0c002405b89ae1b62009cd1d0a9e2ea4044808b0446026400981f8809b050c6e540339ab202fa011c1510322064c2df400b80462fdc07e855b00462fdc07e853f18b2077c12085a9019e1bcc591808f169e0b0c38285910b160ad46f480ff02060084046805b01d60c8c2b08601046202bc076824f00ca14940b28129023e04b4048804d00a206dc09c8ab9154e2b4c5448a3b14e62c440dd80330172056403c80dd001503b604785a90a4a03b2047c02317ee023a067c02303be210406740ed80462fdc07e81df044218046de40cf804603b414b802317ee03f429f81df0e0a03b4161858b0b222d3c62c80f501fe040c01085610516033c041c395010503d601180ed052a077c16182b50e0a2fdc07e853f18b216a42b0828b096a14940b2812d08061392076c02317ee03f429f81df04be05ec6de403f8dd200fc71340158a7e05f429c8015072d020e25f85bf0d7e123a011c0230106) (ReplayFast.packedGroup 6 0x2a012c0050a5d002e3fd80fd001614fc0168bf1004a00ac5bd80e2805b2264015c001000a1fac16c8754804b00045b88591056e0ad400580250926318c03a8101016a179a012c899000a1d7c16c880080170004019800b005a0ad42c7802b02aa01cc1c782f9004a084c44c402598f6002e019803d000a00b42c8858b16a60adc2c7854b008604441c18073004a001429382a7056a162c69b8075182629d436e8451067a002a021c03d0a96014c44c403d805a103c3f94037924224bc2298916805b2dc401b802c807303f4426403780020b1400287f3095e124401e80370a9603f426384df024204b41fb804f0a562adc1a581230d6a29bc0358af8806f0b143f9803d000a00dc01c403d81ee057c0df40398a4e0a9c2578121025604b402780a1162a08f40338ab701fa000c3ff86b515d229a410587bc806f1fcc25782c500d22ad430c8b0f162a02841d98cb2806703f43fd402d804a084c3fd40258e12038a010c7ab0f3e1ed43dc8d0f0f5d002e002800b0f6a1e7c38f878b01ae1e52005c0050b5619ac338862d0b860084005865501761d2458e86d280471a243da87af08a61eaa010c7190e3a1c6c38986ff0e2d002e3be87890f060eb43a54005800a167400582b3182237040a48c230d9e2ddc01284eb0ab606241144017978e0efc0c885f4801700145b4800a802b3194053855b0731004e09082c48017002c002800d8ab622a2002c00516da004a004c02f0626089a002c009000a2e0c0114005802600245bb80ef169e07840ed81d50566201460880050002302468f8b3b0b2a0f0c0278451001a2d7c5f280e102c2119419b801716f20bbc24a8417090e129c5b98021118a005445e88b307e2313a010c84b169e0acc5af813b16ee03bc0ea802109ee19643268b8b1079008649683f1189e17bc39e401589ee19643268b8b0029005e1f98235027e0142006c01300122ddc1e180df167611445a78cb70432013c61d8d1f01de07541598805000a00046948c7b00b231a46bc812b0b7a003445c8699115d003600684210c76195c2e18017068613ea00bc7dd1ac22492006c00d1052311432f8d6103b215b2006c73d1216240c48887d7033a0a0c52c400980122e0c00480fb0002004c68f80050012128c317824d094e2cec0998451196e30ec2ca8d5905920b1400b81d504360adc006803313da0e2c08d81cd02620cf40cd88a109f6196431e864d083e133426a400d80b6050c0b74009802600340108ca7030e00240094021970200360068013000a000465b8d1f0b2a00b4019806704ce00dc16480ff004100de0ed81e109da13cc2048592806717b4126402d98e6004a006c033006e00140168bf7002634840064033820600ca01bcc7b000900ce5c0802c802b22d400a88be805f2b940c787ee805b001429e80130002347c59d8c3b009e00b40ef880518b21adc5bd8705164a0ad415b80ef01fe04b4032808d004e087c0e6827d067a00bc44b86310add00be01788c3116622f445b88c107e20e02017cb3b08a200bc17881710c36024418a402f9676114446f84a7107615cc422402d8026347c0028c7b18d2003600680da80472f2c0f08bf70455004e00982b3100a001400980230a8216dc24a8bb1056630440168b77045200940a4402d8a96008e0118b790025008e0098dc10046167c00982b3182200140a482c5077231dc25b84e103a1008e00982b31846004c15988050046004c159800b005a00bc16282c301de075449a8917124224bc27b8cff0ca100be011801305663044002849b02920b140128229095e19fa016cb730025008e0098dc1000a016400982b3058607540058001125622ec3ef8085124d004e00588a9002600146f481c6803b168408a4013802600142a08b6f021d004e002800b0026151462c86cf0042019c44c40138026001401180ff003a043a011c0050026002c16481e11132007624a8067189a0082009c01d0cea0ac42d08001000a002c087806700ba008c07780f302061b24397885d0f9622ac44f8013004e067431f81eb0c3e0b441788dc480472e0400ec023000a043c033800b003a03cc3648400803b008c0f081db03aa001408784950016000400e802d11521b24397885d114a2224447889f071e13b46228453014a121a016c01d021e002c0008c130a4a03d44a3872f10ba067444f401d803a043a011c2c901de3124087800b0002007442e87cb1156004c051863a803b0014005823d1151004e444888f0ca2227a002c00516f200146f48005170600745b6801d000a004c68f85470b6e034c6528d5f1b06165465b8001187602fc611884101f61b3c04382b5056e073410d8d05169a022a00ec0ab0027001407d801316da001400982c5056a0adc16481e1021e125c11684b9063d004e2a580051bd200145c180051846163c2c585910d9e03ec420801d0026002c000834b005e30ec65b821b004616d424b8275017e01cc1f080870ac610c46824023856a163c07d86e50066051c226401d800a12740e78d830a7e03ec16282c903c200ca009c00517c6041c2908c670942076c0ef81e1058a02d46e981730086281c25e85631a6600145f181e103be12840838c671ace149401b84e2800b00145a781e11822076c00e84ed16ee0acc0098d0d0b3e12e401181b109e5008e2cf81e103b60acc60880f10296)))) (q (q (ReplayFast.packedGroup 6 0x17cc03e875e8063005c008800b167611cc236834b17762ec402c8031024a04840cb403180162cec008847308da0d2c5d88059000a2dac00b8dc30b2a000401880050016013c5b58b3b08a2129c00b846d00bf1d843ae86410ec901661a58005025a37ec02f8b77003e019c1a840318696001403e81d719d22dec5a1801f00b204c2016c017001632dc59d85950002237c2bd8ae106262a740c58dc907a1009e01380308047001400586e70ab2150c2a88595012e026c26284791c2211f424b8cb7009e0a7400085bd0af233543c680c1005a2f7c01480090f021e1c3be80230f0501b63ab819d0e2901ae02181b8803b00443d9804f0eee2dcc5a787a903aa117c00e87b680d3128c0b78cbb0cba058c6dd846d183101660c6805880cb005c3fa40618b7e03a42c9405d805e002402dc0170215016626b81b880af16f4175405581a233a2029c017104501360ac804c80a310f421b86348047008c3c2404d864a0e9c1c285d100f500de01b88c30f0a0a043e7404b8132025c18540498a0e30ea022c3b114d9010e0c5818d11bd00fe054803e808330c4136803f812e0ab201ec0ad0bd1009e0138784807338141ec83d0806f00dc13f87e4806f1d4414187b68067023c345836d02ae29e40ab8a0f148100c63c3877f07021e02016c6b90d4d00ae01581fd0412267200bc00b0b3600142d88b811796166c09080170562166c16a8509196d005e158801714f5009e3bf83430ef500761a1801c804b0094013402b9516080c4cd402789ba20dc4d74025840a07f410489c080470d043158c8c80430fc426586670ad9007663584f8802f198c16a400f8566003a00acb8f0015004e1e1800a802331cc005400f80de03aa006cbb30165002e0058b8300161684002800d18220c046a48b4f16ee0ae46a38cd90296070407f80131885003600685510016003c002879a801f00342a8800b001a156415885a1000a00445c0810301e603fc16181f303ba0b540f48121023e152c0078b7b0029003e00585a1056200142ac81f305aa047c090800f05c20cbc00b40159092003a008c02d001616841588005003a2e4c00680110ab207cc16a80151a6e07540108023006600da010c6ef115100762a5800c802b1684257854b037e0e640928b068023003400585a10562001401680110d3e00542fe800a802b106c2a58016801f14ac0cc400d80160ac4006800f1a7200543368c570d810056006800f00162e1c08c801503de2e4c15880050042083c0f280ff0092386c09886a319f2013c297801c8043002c158800d001e2e1c0028b93023200540f78d39180a387c0138093013a350400582b11a722e1c0f78c05004e024c0798e1f169a046400a8005025a180c027852f080a00762d284370a310056258846b0d0d003e006800b005a00ac0078b8103ba078c07980130ab61b12007c02d001a002c002801503de1a7c5db800f09910056012800b001a00145c982a7056234ac2ad8015023e27843ba4015800a00b434f800b056200742d082bb029a0034012855b05a22d74015803117260a9c00a803900421dd44f0891d15ed00e6006800b0b4200b40158031002a11da018c0051a6d00ae6f3800c802713b423d400d801600143cd800b0b420ac4002800d0a4e00b433181c1041e07cc53d809f015a044c232836b00260662006c00b17261684158800505a20aec16a8307001a040c07f8121023e149c016802b03ba07a40cc832f174a11942a280308057002c2d082b105aa047408f812101fe040c168830717260014153869f186e00ac4f08b470736008c1828aeb06262a9a010c06d008a0082019c2d90d5100c6038806d01261bf2016cbcb001500ae002866e80432bac52b8add151200c451d401f812e0afa006cb810017002c1598c23001a167c00582b31822007c01e841109722ddc10a83330cc1007e006859f0016001400f84110056090c5a7400d8002002c5bc80390082002c159800d180614fc0a580590042078c0214021807e302a006c04100b2156c002800b005a012c29d80210d3e0acc026800d00650086002804b0a760a9c0168d1d0ab6149c028802110121fa44a540518016012c02080050a76156c293804d005a112415381d516ee01444f08129025a03da028c1770ffe1d6c22b8c46809b2dcc005404b80160104002802d00221634021c00b056630440028237040e0ba429c85b9090500ce29380328083002c5bc803c804f03cc07f8026807b002c159802b05de007c11980fd125100ce027836708ee00cc59681ac8067013c22c847705e500b65a7800a80572ddc0054021854e1d4c38f879f0f7a01dc519401f801600145a78b770566130c177400b801600e200bc1c517a5002e00580590059002e005802d005612ec005802d0056005c6c58032802f00cc020802d0016125c60d8017007a156c22c80050a4e0a9c010884119ae007a01ec017008211da010c03d0041010600580fb005a06ac0268b15176a1214161403d8ede1dcc3b88d170ed900ae61180fb03520b2415b8321063a365c0208252802f002c002842480170004005400d869a2e94163400b8016003401e800b8ff603f4005802b002e232442a40178056005c00581ed04962152015c2d90055005e0058005002e1d7c16c8854805700143aa400b801600f401588a8807b156c07e402b8ab6) (ReplayFast.packedGroup 6 0x20f200ec029004a0b041b1401580162cec007800907ce000c00c804f08da007c2628b3900162cec000805f08da32dc0048005007e012401440038032004c004800500162cec007800100be00342368595171a0f4c1a5800305660b041f38067004a00fc00a4019800a0004006802b000d004e0078007033601ba007c00b1676000402f800d000e01c465b846d0b2a2e3400480050092006407f80230566004c6088529009e01cc5a885010d0202c40158b4f03aa0acc07980ff01de1144002800f0312077400e83e9005a33cc32f860708423114412400f9ade053c177868d04a200c400781ff0416271c4b489cd005e2642007c031001e080c30b896b132a277c017c035009900b602984210c76170c2b8828100aa1f32011c00b000e0034000805f0032001400488df0082008c000800505820094015c06d0ec1008e0058b3b001200042ca83d11c0a001446f804108da32dc024805f000e066c161801b005a013a00dc00b0b2a2e3403b834a8033002c46f8007033600042ca8b77028204c2006c0070336002c59d846d0b2a2e0c61180fb008e0182003c00b0b2a2e34002800717062de407d8047009e0034034806f069600ba006c009000a002c65b8b3b0a52001c5c1800101f62de423685950342069c1e883e7168a08b43404007809e01c40058b3b000232dc23684510b2a2e340048005002e017c015803d000e2d3c164812b005e129c02483e7044e10141ff8cf1018e385c0114007807a00ac0058b3b0002005c02f8071196e11b42288595171a0024002852900e613f400c812101fe04ac07982c1006e004c60885ff0072237c0248681044e08041ff8cf1018e01141d0820d001a353c6138b7b004206140038967133a267c0ff801a800f001c0218a8c801b2d7c084824100ae082c00680071429015e4c689a5135604344d3404386e2001c54740398902015a01bc00b1676000402f8071196e11b42288595171a0024002802f094e012411383ff19e200e45bd8023841a008601b802100a6018c011402f80162cec000846d196e00242ca83d1009238141134019801200140058cb70a52005c000859516ee0064098806f011100660058001002e017c65b8009000a2e24283864f03e200bc00c80cb061e016a01ec02b00162cec000801700be01c42368cb70b2a2e34002812f0cba04b4093805d16ee0b2459880cd0132025c04d8015009201cc05b81dd047e2dec0828033026e009c54e8a9703fe0f1a015c01700162cec000846d0b2a2e34002802b025a37ec5bb809700b20f42015c04300162cec000801700be11b42ca8b8d0012001403282a7007a00fc035802b069630d45bd82b3002901ae0058b3b00ca09f4038845100fe00040028009054e0904678804300ea02ec4a24065801601c42ca8b8d00d60fc41a58077169e019203bc00b0b2a2e3400281d7186a01cc2a28b3d0566342c1dd825a80eb00143a78b7b00e6248a035c009008625141db83fe8087002c59d8001002e1654021812b00d62ddc1e8800b167611b42ca8b8d000a007c1a58b7b03ae0b22038c01700e101ce0048005001605ac65b4071801600240028cb70a52156c0384061826201bc2c8858f00c101c6004884a80df0b1409882b7032d011e0058c23056e03ec5bc8b3b00020014097865d008d018e1a1803080bf017c005401d854e00bc0148019003a016c141874880bf00143c88cb6808f002c2ca804680bb0024002826f19950156142827f0fc5011e0ba816d0ad2125c6c240239a9a1d3a00ac5950c4d002600585950002001459d8b6b00120054025805516ae11cc0968097008e2ddc01183d080ab002c59d87ad001101466ea824511bd012e1588df8802b002c59d80051b86083c0968c048013002c5b58595000a00240258dc30029012e64e8054802b002c65b857b002a152c004804b000a011c01287a68013012c0058cb700a215ec00483e90016013c0028b6b002e370c0148b3b08e61d6a028c00b16d6014459d404b80162cec5b5804b00a311b461d404b883a002c65b8b6b0b2a001402580550af6011c6e1802500a1011e0058595196e011c2bd854b069600140eb8c350dce342c405405585620f4c61a8c0480a3002c59d804f08da005c028404b80162cec027801708da0144005800516d600241f4804f002e370c0258cb680a300143b18a470eb900260058cb70af20022018c03113aa080c55e403183fe0b9a007c1af13810026018801100162cec236800516d6013c007800907c6005c6e184a708a232dc02f804b8af600a2018c00f0012008e0058b3b025a00442368b6b07c600141648b5700760ea400f854b16f6008a013cabb14c604f45404009802e002c65b857b0aae003c5b58b3b009e00040028dc300120acc5bb8027025a04ac016c05d0031009e0288c3a8013005400585950002013c5b5800f196e15ec0028dc311be012c1e88043167611b461d8009005204b45ab82c88013002c5b58c3b196e15ec2ba854b0aae003c0278001000a009c0168009078e197467d8062801f002c2ca80010062237c023801707a2010c0ca800f08de2c1c1a5404785662d3c3e8832f00a9003e002800b16d6005c6e1803111be2cec2ca800108e60d2c5d8800f025a37ec5bb804a801f005c0078b77171204c2007c34b002e0014301804707a60cb41958b43001e)) (q (ReplayFast.packedGroup 2 0x1240198137004e004c18981ff0e2d004e5338a4901b228ba007c00b1676000c09682c900162cec0028003025a02da004c04b041e3012001c017001e129c0058b3b0002017c038846d08a216545c68009000a013c039801301de006400183e7002a00741f483ff19e22dec01085730059007600e827d0ae6) (q (ReplayFast.packedGroup 1 0x1c0cd800d00061974096812716ee002402f800f00ba090416482c5009e01cc59880cd0076006c0ee82b700a22b0c0498097013610241e884c500ce) (ReplayFast.packedGroup 0 0x22002c2ca8005167632dc236800100e2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18844 : (runProg 6 (evenMask 217) (s18844,get4 s18844 0) p18844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 33] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 33] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h27 h28 h46 h52 h54 h61 h64 h76 h90 h94 h100 h114 h119 h127 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u30 := (R u62 (R u61 Z3183 61) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3131 57) 61) 62)
  have good : Claims4 f s18844 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5435 u27 27) u45 45),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R Z6881 u52 52),Z976,Z976⟩,(R Z2078 u100 100),Z3517⟩,⟨⟨Z293,(R Z5544 u29 29),Z293,Z293⟩,⟨Z1195,Z7327,Z1195,Z1195⟩,Z2334,(R Z4142 u100 100)⟩,⟨⟨(R u76 Z481 76),Z5754,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u127 Z1592 127),(R Z7815 u52 52),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u119 Z2640 119),(R Z4650 u114 114)⟩,⟨⟨(R u7 Z720 7),Z6751,(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1839 u52 52),Z2920,Z5118⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5465 u27 27) u45 45),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1018 u92 92),Z6952,(R Z1018 u92 92),(R Z1018 u92 92)⟩,(R (R (R Z2159 u41 41) u46 46) u58 58),Z3620⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5573 u29 29) u53 53) u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1226,Z7469,Z1226,Z1226⟩,(R u126 Z2393 126),(R Z4332 u27 27)⟩,⟨⟨(R u76 Z576 76),(R Z5812 u53 53),(R u76 Z576 76),(R u76 Z576 76)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2701,(R (R Z4960 u27 27) u114 114)⟩,⟨⟨(R u76 Z785 76),Z6782,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1924,(R u127 (R u121 Z3057 121) 127),Z5148⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5492 u27 27),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z7063,Z1076,Z1076⟩,Z2230,Z3716⟩,⟨⟨(R u71 Z361 71),(R Z5638 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1322 90),Z7584,(R u90 Z1322 90),(R u90 Z1322 90)⟩,(R u127 Z2444 127),(R (R Z4392 u29 29) u45 45)⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R u61 Z6263 61),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,Z1724,(R u126 Z2812 126),Z5027⟩,⟨⟨(R u65 Z840 65),Z6807,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1973,Z3321,(R (R Z5218 u27 27) u53 53)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z5522 u29 29) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u7 Z1132 7),Z7216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2254,Z3828⟩,⟨⟨(R u65 Z418 65),(R (R Z5680 u45 45) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1484,Z7707,Z1484,Z1484⟩,(R Z2503 u128 128),(R Z4558 u45 45)⟩,⟨⟨Z679,Z6713,Z679,Z679⟩,Z1808,(R u127 (R u119 Z2865 119) 127),(R Z5095 u27 27)⟩,⟨⟨(R u90 Z904 90),(R Z6837 u52 52),(R u90 Z904 90),(R u90 Z904 90)⟩,(R u119 (R u71 Z2019 71) 119),Z3425,(R Z5294 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5441 u27 27),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z984 28),Z6924,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2112 121),Z3546⟩,⟨⟨Z297,(R Z5549 u29 29),Z297,Z297⟩,⟨Z1207,(R Z7393 u52 52),Z1207,Z1207⟩,(R Z2344 u125 125),Z4162⟩,⟨⟨Z493,(R (R Z5762 u45 45) u114 114),Z493,Z493⟩,⟨(R u127 Z1598 127),(R Z7825 u52 52),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u119 Z2646 119),(R Z4674 u114 114)⟩,⟨⟨(R u71 Z736 71),Z6759,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1899,(R u121 Z2956 121),Z5124⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5470 u27 27),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1022 u92 92),Z6977,(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z2177,Z3656⟩,⟨⟨(R u71 Z330 71),(R (R Z5582 u29 29) u53 53),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1231,Z7490,Z1231,Z1231⟩,Z2408,(R Z4342 u27 27)⟩,⟨⟨(R u76 Z583 76),(R (R Z5833 u45 45) u53 53),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u65 Z1689 65),(R (R Z2715 u100 100) u114 114),(R (R Z4971 u29 29) u45 45)⟩,⟨⟨(R u76 Z796 76),Z6788,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1937,Z3071,Z5154⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5499 u27 27) u53 53),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1088,Z7123,Z1088,Z1088⟩,Z2238,Z3760⟩,⟨⟨(R u71 Z365 71),(R Z5660 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),Z7608,(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1340 90) u92 92) u94 94) u122 122)⟩,Z2461,(R Z4416 u29 29)⟩,⟨⟨Z641,(R u61 Z6503 61),Z641,Z641⟩,Z1756,(R u119 Z2852 119),(R Z5058 u27 27)⟩,⟨⟨(R u65 Z849 65),Z6813,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1977,Z3352,(R (R Z5231 u29 29) u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5526 u29 29) u100 100) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7246 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2274,Z3854⟩,⟨⟨(R u65 Z427 65),(R (R Z5689 u53 53) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7716 u52 52),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u121 Z2544 121),Z4570⟩,⟨⟨Z689,Z6718,Z689,Z689⟩,(R Z1816 u100 100),(R u119 Z2874 119),(R Z5099 u27 27)⟩,⟨⟨Z940,Z6856,Z940,Z940⟩,Z2030,Z3445,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5447 u27 27) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1000,(R Z6930 u52 52),Z1000,Z1000⟩,(R u121 Z2121 121),Z3583⟩,⟨⟨(R u7 Z317 7),(R (R Z5559 u29 29) u45 45),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,(R Z7421 u52 52),Z1217,Z1217⟩,(R u126 Z2377 126),Z4178⟩,⟨⟨(R Z519 u27 27),(R Z5776 u114 114),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u28 Z1612 28),(R Z7844 u52 52),(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u119 Z2652 119),(R Z4712 u53 53)⟩,⟨⟨(R u71 Z745 71),Z6766,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1909,(R u121 Z2963 121),(R (R Z5132 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5475 u27 27) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,Z6988,Z1053,Z1053⟩,Z2189,Z3672⟩,⟨⟨Z334,Z5610,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z7499 u52 52),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R u127 Z2433 127),(R Z4350 u27 27)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5850,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u65 Z1698 65),(R u119 Z2749 119),Z4980⟩,⟨⟨(R u76 Z801 76),Z6795,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1952,(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z5174 u53 53)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5510 u29 29),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1108,Z7153,Z1108,Z1108⟩,Z2242,Z3775⟩,⟨⟨(R u71 Z369 71),(R Z5665 u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1389 u92 92),(R Z7625 u52 52),(R Z1389 u92 92),(R Z1389 u92 92)⟩,Z2481,(R (R Z4482 u45 45) u100 100)⟩,⟨⟨Z649,(R u61 Z6615 61),Z649,Z649⟩,(R (R Z1762 u100 100) u114 114),(R u127 (R u119 Z2856 119) 127),(R Z5067 u114 114)⟩,⟨⟨(R u65 Z856 65),Z6824,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1992 7),Z3372,(R (R Z5254 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5532 u29 29),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1167 71),Z7273,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u76 Z2281 76),Z3862⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5703 u53 53) u100 100),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1553,Z7777,Z1553,Z1553⟩,(R u121 Z2551 121),Z4584⟩,⟨⟨(R Z702 u94 94),Z6726,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1822,(R (R (R Z2903 u52 52) u55 55) u64 64),(R Z5108 u29 29)⟩,⟨⟨Z964,Z6864,Z964,Z964⟩,Z2047,Z3454,(R (R Z5421 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5454 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z6939,Z1009,Z1009⟩,(R u121 Z2128 121),Z3613⟩,⟨⟨(R u71 Z321 71),(R (R Z5564 u29 29) u45 45),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,Z7441,Z1222,Z1222⟩,(R u126 Z2386 126),(R Z4318 u27 27)⟩,⟨⟨(R u76 Z529 76),Z5786,(R u76 Z529 76),(R u76 Z529 76)⟩,(R (R Z1653 u92 92) u94 94),Z2659,Z4910⟩,⟨⟨(R u71 Z751 71),(R Z6777 u52 52),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1920,(R u121 Z3047 121),Z5141⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5484 u27 27) u45 45) u53 53),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z7017,Z1070,Z1070⟩,Z2220,Z3710⟩,⟨⟨(R u7 Z338 7),(R (R Z5626 u45 45) u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R Z7562 u52 52),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u127 Z2439 127),(R Z4362 u27 27)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R u61 Z6031 61),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u65 Z1704 65),(R Z2770 u125 125),Z4988⟩,⟨⟨Z808,Z6801,Z808,Z808⟩,Z1965,(R u127 (R u119 Z3255 119) 127),(R Z5181 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5515 u29 29) u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1124 u94 94),Z7191,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2247,Z3782⟩,⟨⟨(R u1 Z389 1),(R (R Z5672 u45 45) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1412 28),Z7662,(R u28 Z1412 28),(R u28 Z1412 28)⟩,Z2489,Z4514⟩,⟨⟨Z654,(R u61 Z6675 61),Z654,Z654⟩,Z1791,(R u127 (R u119 Z2860 119) 127),(R (R Z5090 u27 27) u100 100)⟩,⟨⟨(R Z885 u26 26),Z6833,(R Z885 u26 26),(R Z885 u26 26)⟩,(R u71 Z2012 71),Z3385,(R Z5273 u53 53)⟩⟩,⟨⟨⟨Z268,(R Z5539 u29 29),Z268,Z268⟩,⟨(R u119 (R u71 Z1174 71) 119),Z7302,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,Z2322,Z3875⟩,⟨⟨(R u90 Z476 90),Z5736,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u127 Z1583 127),(R Z7801 u52 52),(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R (R Z2585 u49 49) u54 54) u58 58),Z4616⟩,⟨⟨(R u7 Z710 7),Z6743,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1829,(R u119 Z2910 119),(R Z5113 u29 29)⟩,⟨⟨Z969,Z6874,Z969,Z969⟩,Z2071,Z3498,(R (R (R Z5427 u27 27) u29 29) u53 53)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5437 u27 27) u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u28 Z978 28),Z6894,(R u28 Z978 28),(R u28 Z978 28)⟩,(R Z2079 u100 100),Z3521⟩,⟨⟨Z294,(R (R Z5545 u29 29) u114 114),Z294,Z294⟩,⟨Z1197,(R Z7330 u52 52),Z1197,Z1197⟩,Z2336,Z4150⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5755 u114 114),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u127 Z1594 127),Z7818,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2642,(R Z4660 u53 53)⟩,⟨⟨(R u7 Z722 7),Z6752,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1871,Z2923,Z5120⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5466 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,Z6955,Z1019,Z1019⟩,(R (R Z2162 u46 46) u58 58),Z3642⟩,⟨⟨(R u71 Z327 71),(R (R Z5574 u29 29) u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R Z7472 u52 52),Z1228,Z1228⟩,(R u126 Z2394 126),(R Z4334 u27 27)⟩,⟨⟨(R u76 Z577 76),(R (R Z5819 u45 45) u53 53),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1659,Z2710,(R Z4963 u27 27)⟩,⟨⟨(R u76 Z790 76),Z6785,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1925,(R u121 Z3058 121),Z5150⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5495 u27 27) u53 53) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z7074,Z1077,Z1077⟩,Z2235,Z3756⟩,⟨⟨(R u71 Z362 71),(R Z5640 u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R Z7586 u52 52),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,(R u127 Z2446 127),(R (R Z4398 u29 29) u114 114)⟩,⟨⟨Z629,(R u61 Z6279 61),Z629,Z629⟩,Z1726,(R u126 Z2813 126),(R Z5033 u45 45)⟩,⟨⟨(R u65 Z843 65),Z6810,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1974,Z3335,(R (R Z5223 u29 29) u100 100)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5523 u29 29) u100 100),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u7 Z1135 7),Z7222,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2256,Z3829⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5683 u45 45) u53 53) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1485,Z7708,Z1485,Z1485⟩,(R Z2504 u128 128),Z4562⟩,⟨⟨Z680,Z6714,Z680,Z680⟩,(R Z1813 u100 100),(R u127 (R u119 Z2866 119) 127),(R (R Z5096 u27 27) u114 114)⟩,⟨⟨(R u90 Z907 90),Z6848,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u71 Z2021 71),Z3427,Z5295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5444 u27 27) u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z987 28),Z6925,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2115 121),Z3547⟩,⟨⟨Z298,(R (R Z5551 u29 29) u45 45),Z298,Z298⟩,⟨Z1209,Z7398,Z1209,Z1209⟩,(R Z2345 u125 125),(R Z4166 u114 114)⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R Z5768 u114 114),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨Z1600,(R Z7828 u52 52),Z1600,Z1600⟩,Z2647,(R (R Z4680 u53 53) u114 114)⟩,⟨⟨(R u71 Z739 71),(R Z6762 u52 52),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1902,(R u121 Z2957 121),Z5125⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5471 u27 27),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z6978,Z1023,Z1023⟩,(R Z2185 u122 122),Z3658⟩,⟨⟨(R u71 Z331 71),(R Z5584 u29 29),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1232,Z7493,Z1232,Z1232⟩,Z2428,(R Z4344 u27 27)⟩,⟨⟨(R u76 Z585 76),(R Z5835 u45 45),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u65 Z1692 65),(R (R Z2716 u100 100) u114 114),(R (R Z4973 u29 29) u114 114)⟩,⟨⟨(R u76 Z797 76),Z6790,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R Z1945 u46 46) u54 54),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),Z5155⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5503 u27 27) u53 53),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7145,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2239,Z3761⟩,⟨⟨(R u71 Z366 71),(R Z5661 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1379,Z7613,Z1379,Z1379⟩,(R (R Z2475 u46 46) u64 64),(R Z4470 u100 100)⟩,⟨⟨Z644,(R u61 (R Z6527 u52 52) 61),Z644,Z644⟩,(R (R Z1759 u100 100) u114 114),(R u127 (R u119 Z2853 119) 127),Z5060⟩,⟨⟨(R u65 Z851 65),Z6814,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1981 7),Z3353,(R Z5233 u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5528 u29 29) u53 53) u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1161 71),Z7265,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u76 Z2275 76),Z3859⟩,⟨⟨(R u65 Z430 65),(R Z5691 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7728 u52 52),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u121 Z2547 121),(R Z4576 u53 53)⟩,⟨⟨Z696,Z6720,Z696,Z696⟩,Z1817,Z2878,(R (R Z5103 u29 29) u100 100)⟩,⟨⟨Z945,Z6858,Z945,Z945⟩,Z2041,Z3446,(R (R Z5418 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5448 u27 27) u100 100) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1002,Z6932,Z1002,Z1002⟩,(R u121 Z2123 121),Z3585⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5560 u29 29) u45 45) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1219,Z7436,Z1219,Z1219⟩,(R u126 Z2380 126),Z4182⟩,⟨⟨(R u76 Z522 76),(R Z5777 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1623 28),(R Z7846 u52 52),(R u28 Z1623 28),(R u28 Z1623 28)⟩,Z2655,Z4904⟩,⟨⟨(R u71 Z746 71),Z6767,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1911,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5134 u53 53) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5477 u27 27) u53 53),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1058,(R Z6990 u52 52),Z1058,Z1058⟩,Z2207,Z3677⟩,⟨⟨(R u7 Z335 7),(R Z5611 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z7508,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R u127 Z2435 127),(R (R Z4354 u27 27) u53 53)⟩,⟨⟨(R u76 Z594 76),(R (R Z5857 u53 53) u114 114),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u65 Z1700 65),(R u119 Z2757 119),Z4981⟩,⟨⟨(R u76 Z802 76),Z6798,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1953,(R (R (R Z3123 u92 92) u122 122) u128 128),Z5175⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5511 u29 29),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1114,(R Z7156 u52 52),Z1114,Z1114⟩,Z2243,Z3776⟩,⟨⟨(R u71 Z370 71),(R (R Z5668 u53 53) u100 100),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1390 u92 92),(R Z7628 u52 52),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2482,(R Z4486 u100 100)⟩,⟨⟨Z650,(R u61 (R Z6623 u52 52) 61),Z650,Z650⟩,(R (R Z1764 u100 100) u114 114),(R u119 Z2857 119),Z5071⟩,⟨⟨Z859,(R Z6827 u52 52),Z859,Z859⟩,(R u7 Z1995 7),Z3373,(R Z5264 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5534 u29 29) u45 45),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1169 71),(R Z7288 u52 52),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u76 Z2284 76),Z3863⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z5714,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R (R Z1574 u27 27) u29 29),(R Z7792 u52 52),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,(R Z2556 u114 114),(R Z4590 u45 45)⟩,⟨⟨(R Z703 u94 94),(R Z6729 u52 52),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1823,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5109 u29 29) u114 114)⟩,⟨⟨Z966,Z6865,Z966,Z966⟩,Z2058,Z3470,(R (R (R Z5423 u27 27) u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5458 u27 27) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1012,Z6941,Z1012,Z1012⟩,Z2131,Z3615⟩,⟨⟨(R u71 Z322 71),(R (R Z5566 u29 29) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1223,Z7461,Z1223,Z1223⟩,(R u126 Z2388 126),(R (R Z4322 u27 27) u100 100)⟩,⟨⟨Z545,(R Z5798 u53 53),Z545,Z545⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2663,Z4914⟩,⟨⟨Z758,Z6779,Z758,Z758⟩,Z1921,(R u121 Z3048 121),(R Z5142 u114 114)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5488 u27 27) u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R Z7032 u52 52),Z1072,Z1072⟩,Z2222,Z3712⟩,⟨⟨(R u7 Z339 7),(R Z5630 u45 45),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z7573,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2440,(R (R Z4374 u29 29) u100 100)⟩,⟨⟨Z599,(R u61 Z6087 61),Z599,Z599⟩,Z1706,(R u126 Z2800 126),Z5005⟩,⟨⟨(R u1 Z814 1),Z6803,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1968,(R u127 Z3256 127),(R Z5187 u53 53)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5517 u29 29) u53 53),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1126 u94 94),Z7194,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2248,Z3784⟩,⟨⟨(R u1 Z392 1),(R Z5673 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),Z7668,(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1415 u12 12) u26 26) u27 27) 28)⟩,Z2491,(R Z4530 u114 114)⟩,⟨⟨Z657,(R u61 Z6679 61),Z657,Z657⟩,Z1802,(R u127 (R u119 Z2862 119) 127),(R Z5092 u27 27)⟩,⟨⟨(R u90 Z892 90),Z6834,(R u90 Z892 90),(R u90 Z892 90)⟩,(R u119 (R u71 Z2013 71) 119),Z3386,(R Z5281 u53 53)⟩⟩,⟨⟨⟨Z269,(R Z5540 u29 29),Z269,Z269⟩,⟨(R u119 (R u71 Z1175 71) 119),Z7304,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,Z2323,Z3881⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5741 u114 114),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u127 Z1586 127),Z7808,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4622 u45 45)⟩,⟨⟨(R u7 Z714 7),(R Z6746 u52 52),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1831,(R u119 Z2911 119),(R Z5115 u100 100)⟩,⟨⟨Z970,Z6875,Z970,Z970⟩,Z2072,Z3501,(R (R Z5429 u27 27) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5439 u27 27) u53 53),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z981 28),Z6903,(R u28 Z981 28),(R u28 Z981 28)⟩,(R Z2081 u100 100),Z3530⟩,⟨⟨Z295,(R (R Z5547 u29 29) u53 53),Z295,Z295⟩,⟨Z1200,(R Z7375 u52 52),Z1200,Z1200⟩,Z2339,Z4154⟩,⟨⟨(R u90 Z483 90),(R Z5757 u53 53),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u127 Z1595 127),Z7820,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u119 Z2644 119),Z4666⟩,⟨⟨(R u7 Z723 7),Z6756,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1893 u45 45),(R Z2930 u128 128),(R Z5121 u114 114)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5467 u27 27) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1020 u92 92),Z6956,(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z2171,Z3647⟩,⟨⟨(R u71 Z328 71),(R (R Z5575 u29 29) u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1229,(R Z7481 u52 52),Z1229,Z1229⟩,Z2396,(R Z4336 u27 27)⟩,⟨⟨(R u76 Z579 76),(R (R Z5825 u45 45) u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u1 Z1666 1),(R (R Z2713 u100 100) u114 114),(R (R Z4967 u29 29) u100 100)⟩,⟨⟨(R u76 Z791 76),Z6786,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1928,(R u121 Z3059 121),(R Z5151 u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5496 u27 27) u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,Z7075,Z1079,Z1079⟩,Z2236,Z3758⟩,⟨⟨(R u71 Z363 71),(R Z5647 u53 53),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),Z7605,(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1337 90) u92 92) u94 94) u122 122)⟩,Z2449,(R (R Z4408 u29 29) u53 53)⟩,⟨⟨Z632,(R u61 Z6331 61),Z632,Z632⟩,Z1729,(R u126 Z2818 126),(R Z5044 u114 114)⟩,⟨⟨(R u65 Z845 65),Z6811,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1975,Z3337,(R (R Z5227 u29 29) u45 45)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5524 u29 29) u45 45) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7225 u52 52),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2259,Z3830⟩,⟨⟨(R u65 Z422 65),(R (R Z5684 u45 45) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z7713,Z1487,Z1487⟩,(R Z2505 u128 128),Z4564⟩,⟨⟨Z683,Z6715,Z683,Z683⟩,(R Z1814 u100 100),(R u127 (R u119 Z2868 119) 127),(R Z5097 u27 27)⟩,⟨⟨(R Z913 u114 114),Z6849,(R Z913 u114 114),(R Z913 u114 114)⟩,(R u119 (R u71 Z2022 71) 119),Z3428,(R Z5300 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5445 u27 27) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,Z6926,Z997,Z997⟩,(R u121 Z2117 121),Z3581⟩,⟨⟨(R u7 Z305 7),(R Z5552 u29 29),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1210,Z7415,Z1210,Z1210⟩,(R Z2346 u125 125),Z4170⟩,⟨⟨(R Z515 u12 12),(R Z5770 u53 53),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1606,(R Z7830 u52 52),Z1606,Z1606⟩,Z2649,(R Z4686 u114 114)⟩,⟨⟨(R u71 Z740 71),Z6764,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1903,(R u121 Z2961 121),(R Z5127 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5473 u27 27) u45 45),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1044 u29 29),Z6984,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R Z2186 u122 122),Z3661⟩,⟨⟨(R u71 Z332 71),Z5608,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1233,Z7494,Z1233,Z1233⟩,Z2429,(R (R Z4346 u27 27) u114 114)⟩,⟨⟨(R u76 Z587 76),(R (R Z5839 u53 53) u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,(R u65 Z1694 65),(R Z2717 u100 100),(R (R Z4975 u29 29) u53 53)⟩,⟨⟨Z798,(R Z6791 u52 52),Z798,Z798⟩,(R (R Z1948 u46 46) u54 54),Z3105,Z5158⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5504 u27 27) u53 53),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z7147,Z1103,Z1103⟩,Z2240,Z3762⟩,⟨⟨(R u71 Z367 71),(R Z5663 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1384,Z7614,Z1384,Z1384⟩,(R (R Z2477 u46 46) u64 64),(R Z4474 u100 100)⟩,⟨⟨Z646,(R u61 Z6603 61),Z646,Z646⟩,(R Z1760 u100 100),(R u119 Z2854 119),Z5063⟩,⟨⟨(R u65 Z853 65),Z6815,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1984 7),Z3355,Z5240⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5529 u29 29) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1163 71),Z7267,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u76 Z2278 76),Z3860⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5694 u53 53) u100 100) u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7769,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u121 Z2548 121),Z4578⟩,⟨⟨(R Z699 u94 94),Z6723,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1819,(R (R (R (R Z2899 u52 52) u54 54) u55 55) u64 64),(R Z5104 u29 29)⟩,⟨⟨Z952,Z6859,Z952,Z952⟩,Z2042,Z3449,(R (R (R Z5419 u27 27) u29 29) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5450 u27 27) u53 53) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1003,Z6933,Z1003,Z1003⟩,(R u121 Z2125 121),Z3586⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5562 u29 29) u45 45) u53 53),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1220,Z7437,Z1220,Z1220⟩,(R u126 Z2382 126),(R (R Z4314 u27 27) u29 29)⟩,⟨⟨(R u76 Z525 76),(R Z5783 u53 53),(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1630 u30 30) u64 64),(R u119 Z2656 119),(R Z4906 u27 27)⟩,⟨⟨(R u71 Z748 71),Z6768,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1914,(R u127 (R u121 Z3045 121) 127),(R Z5136 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5478 u27 27),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1064,Z7012,Z1064,Z1064⟩,(R (R Z2210 u41 41) u59 59),Z3707⟩,⟨⟨(R u7 Z336 7),Z5618,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z7518,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R u127 Z2437 127),(R (R Z4356 u27 27) u53 53)⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5858 u53 53) u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u65 Z1701 65),(R u119 Z2758 119),Z4984⟩,⟨⟨(R u76 Z803 76),Z6799,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1961,(R u126 Z3207 126),Z5176⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5513 u29 29) u45 45),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1115,(R Z7165 u52 52),Z1115,Z1115⟩,Z2244,Z3778⟩,⟨⟨Z386,(R Z5669 u100 100),Z386,Z386⟩,⟨(R Z1391 u92 92),(R Z7630 u52 52),(R Z1391 u92 92),(R Z1391 u92 92)⟩,Z2485,(R (R Z4490 u100 100) u114 114)⟩,⟨⟨Z651,(R u61 Z6639 61),Z651,Z651⟩,Z1773,(R u119 Z2858 119),(R (R Z5088 u27 27) u29 29)⟩,⟨⟨Z864,Z6831,Z864,Z864⟩,(R u71 Z2007 71),Z3375,Z5270⟩⟩,⟨⟨⟨Z247,(R (R Z5536 u29 29) u114 114),Z247,Z247⟩,⟨(R u119 (R u71 Z1171 71) 119),Z7299,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,(R u76 Z2287 76),Z3866⟩,⟨⟨(R u76 Z470 76),Z5715,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1581,Z7798,Z1581,Z1581⟩,(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),Z4594⟩,⟨⟨(R Z704 u94 94),Z6732,(R Z704 u94 94),(R Z704 u94 94)⟩,Z1825,(R u119 Z2905 119),(R (R Z5111 u29 29) u53 53)⟩,⟨⟨Z967,(R Z6867 u52 52),Z967,Z967⟩,Z2064,Z3471,(R (R Z5424 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5460 u27 27) u53 53),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1015,Z6946,Z1015,Z1015⟩,Z2136,Z3616⟩,⟨⟨(R u71 Z324 71),(R Z5569 u29 29),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1224,Z7463,Z1224,Z1224⟩,(R u126 Z2390 126),(R Z4328 u27 27)⟩,⟨⟨(R u76 Z573 76),Z5800,(R u76 Z573 76),(R u76 Z573 76)⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2697,Z4918⟩,⟨⟨Z774,Z6780,Z774,Z774⟩,Z1922,(R u127 (R u121 Z3055 121) 127),Z5145⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5490 u27 27) u53 53),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1074,Z7060,Z1074,Z1074⟩,Z2223,Z3713⟩,⟨⟨(R u7 Z340 7),(R Z5632 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),Z7580,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 Z2441 127),(R (R Z4376 u29 29) u100 100)⟩,⟨⟨(R Z620 u29 29),(R u61 (R Z6095 u52 52) 61),(R Z620 u29 29),(R Z620 u29 29)⟩,Z1712,(R u126 Z2806 126),(R Z5015 u114 114)⟩,⟨⟨(R u1 Z817 1),(R Z6804 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1971,(R u127 (R u119 Z3257 119) 127),Z5190⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5519 u29 29),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1127 u94 94),Z7195,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2250,Z3823⟩,⟨⟨(R u1 Z398 1),(R (R Z5676 u53 53) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),(R Z7683 u52 52),(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28),(R u28 (R (R (R Z1418 u12 12) u26 26) u27 27) 28)⟩,Z2498,Z4554⟩,⟨⟨Z663,(R u61 Z6691 61),Z663,Z663⟩,Z1803,(R u119 Z2863 119),(R Z5093 u27 27)⟩,⟨⟨(R u90 Z895 90),Z6835,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u71 Z2016 71),Z3415,(R (R Z5286 u45 45) u114 114)⟩⟩,⟨⟨⟨Z270,(R Z5542 u29 29),Z270,Z270⟩,⟨Z1182,(R Z7305 u52 52),Z1182,Z1182⟩,Z2325,(R Z4130 u27 27)⟩,⟨⟨(R u76 Z479 76),Z5750,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u127 Z1588 127),(R Z7810 u52 52),(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2613,(R (R Z4634 u45 45) u53 53)⟩,⟨⟨(R u7 Z716 7),Z6749,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1833,(R u119 Z2914 119),Z5116⟩,⟨⟨(R u28 Z972 28),(R Z6876 u52 52),(R u28 Z972 28),(R u28 Z972 28)⟩,Z2076,Z3503,(R (R Z5431 u27 27) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5440 u27 27),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z6920,Z982,Z982⟩,(R Z2082 u100 100),Z3545⟩,⟨⟨Z296,(R Z5548 u29 29),Z296,Z296⟩,⟨Z1203,Z7378,Z1203,Z1203⟩,(R Z2342 u125 125),(R Z4158 u45 45)⟩,⟨⟨(R u90 Z485 90),Z5759,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u127 Z1597 127),Z7823,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u119 Z2645 119),Z4668⟩,⟨⟨(R u71 Z733 71),Z6757,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1896 u45 45) u53 53),(R u121 Z2955 121),Z5122⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5469 u27 27) u53 53),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1021 u92 92),Z6974,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z2173,Z3653⟩,⟨⟨(R u71 Z329 71),(R (R Z5581 u29 29) u53 53),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1230,(R Z7484 u52 52),Z1230,Z1230⟩,Z2401,(R (R Z4338 u27 27) u45 45)⟩,⟨⟨(R u76 Z581 76),(R (R Z5826 u45 45) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u1 Z1672 1),(R Z2714 u114 114),(R Z4969 u29 29)⟩,⟨⟨(R u76 Z795 76),Z6787,(R u76 Z795 76),(R u76 Z795 76)⟩,Z1931,(R u121 Z3060 121),(R Z5153 u53 53)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5497 u27 27) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1082,Z7077,Z1082,Z1082⟩,Z2237,Z3759⟩,⟨⟨(R u71 Z364 71),(R (R Z5655 u45 45) u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z7607,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2454,(R Z4414 u29 29)⟩,⟨⟨Z635,(R u61 (R Z6343 u52 52) 61),Z635,Z635⟩,Z1743,(R Z2821 u114 114),(R Z5045 u114 114)⟩,⟨⟨(R u65 Z847 65),Z6812,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1976,Z3351,(R (R Z5229 u29 29) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5525 u29 29) u100 100),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),Z7243,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u76 Z2272 76),Z3831⟩,⟨⟨(R u65 Z424 65),(R (R Z5685 u45 45) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1490,Z7714,Z1490,Z1490⟩,(R Z2506 u128 128),(R Z4566 u114 114)⟩,⟨⟨Z685,Z6716,Z685,Z685⟩,(R Z1815 u100 100),(R u127 (R u119 Z2869 119) 127),(R (R Z5098 u27 27) u53 53)⟩,⟨⟨(R Z938 u27 27),Z6851,(R Z938 u27 27),(R Z938 u27 27)⟩,(R u119 (R u71 Z2023 71) 119),Z3443,(R Z5307 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5446 u27 27) u45 45) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z999,Z6927,Z999,Z999⟩,(R u121 Z2119 121),Z3582⟩,⟨⟨(R u7 Z314 7),(R Z5557 u29 29),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1213,Z7416,Z1213,Z1213⟩,(R Z2347 u125 125),(R Z4174 u53 53)⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5772,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨(R u28 Z1611 28),Z7834,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u119 Z2651 119),Z4698⟩,⟨⟨(R u71 Z742 71),Z6765,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1905,(R u121 Z2962 121),(R Z5128 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5474 u27 27),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u53 53),Z6987,(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R Z2187 u122 122),Z3670⟩,⟨⟨(R u71 Z333 71),(R Z5609 u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1234,Z7496,Z1234,Z1234⟩,(R u127 Z2430 127),(R (R Z4348 u27 27) u114 114)⟩,⟨⟨(R u76 Z590 76),(R Z5848 u53 53),(R u76 Z590 76),(R u76 Z590 76)⟩,(R u65 Z1695 65),(R (R Z2718 u100 100) u114 114),(R Z4977 u29 29)⟩,⟨⟨Z800,Z6793,Z800,Z800⟩,(R (R Z1950 u46 46) u54 54),(R (R (R Z3119 u92 92) u122 122) u128 128),Z5163⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5509 u29 29) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R Z7150 u52 52),Z1105,Z1105⟩,Z2241,Z3763⟩,⟨⟨(R u71 Z368 71),(R (R Z5664 u45 45) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1388 u92 92),(R Z7616 u52 52),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R (R Z2480 u46 46) u64 64),(R Z4478 u100 100)⟩,⟨⟨Z647,(R u61 Z6611 61),Z647,Z647⟩,(R (R Z1761 u100 100) u114 114),(R u119 Z2855 119),Z5066⟩,⟨⟨(R u65 Z854 65),(R Z6816 u52 52),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),Z3357,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5530 u29 29) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z7270 u52 52),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,Z2280,Z3861⟩,⟨⟨Z440,(R (R Z5696 u100 100) u114 114),Z440,Z440⟩,⟨(R (R Z1498 u94 94) u125 125),Z7771,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2550 121),Z4582⟩,⟨⟨(R Z701 u94 94),Z6724,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1820,(R (R (R (R Z2900 u52 52) u54 54) u55 55) u64 64),(R Z5105 u29 29)⟩,⟨⟨Z958,(R Z6861 u52 52),Z958,Z958⟩,Z2044,Z3452,(R (R Z5420 u27 27) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5452 u27 27) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,Z6938,Z1008,Z1008⟩,(R u121 Z2126 121),Z3609⟩,⟨⟨(R u71 Z320 71),(R (R Z5563 u29 29) u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1221,Z7439,Z1221,Z1221⟩,(R u126 Z2384 126),(R (R Z4316 u27 27) u29 29)⟩,⟨⟨(R u76 Z526 76),(R Z5784 u53 53),(R u76 Z526 76),(R u76 Z526 76)⟩,Z1640,(R u119 Z2658 119),Z4908⟩,⟨⟨(R u71 Z749 71),Z6774,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1919,(R u121 Z3046 121),Z5138⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5479 u27 27),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,(R Z7014 u52 52),Z1067,Z1067⟩,Z2217,Z3708⟩,⟨⟨(R u7 Z337 7),(R Z5619 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z7520 u52 52),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,Z2438,(R Z4358 u27 27)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R u61 Z5999 61),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u65 Z1703 65),(R u119 Z2761 119),(R Z4985 u114 114)⟩,⟨⟨Z804,Z6800,Z804,Z804⟩,Z1962,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z5180 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5514 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1123 u94 94),(R Z7168 u52 52),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2245,Z3780⟩,⟨⟨Z387,(R Z5670 u100 100),Z387,Z387⟩,⟨(R Z1392 u92 92),Z7639,(R Z1392 u92 92),(R Z1392 u92 92)⟩,Z2487,(R Z4506 u100 100)⟩,⟨⟨Z653,(R u61 Z6659 61),Z653,Z653⟩,Z1787,(R u127 (R u119 Z2859 119) 127),(R Z5089 u27 27)⟩,⟨⟨Z877,Z6832,Z877,Z877⟩,(R u71 Z2010 71),Z3376,(R Z5271 u114 114)⟩⟩,⟨⟨⟨Z267,(R (R Z5538 u29 29) u53 53),Z267,Z267⟩,⟨(R u71 Z1172 71),Z7300,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2289 u100 100),Z3868⟩,⟨⟨(R u90 Z472 90),(R Z5729 u45 45),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1582,Z7799,Z1582,Z1582⟩,(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),Z4596⟩,⟨⟨(R u7 Z707 7),Z6733,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1827,(R u119 Z2908 119),(R Z5112 u29 29)⟩,⟨⟨Z968,(R Z6872 u52 52),Z968,Z968⟩,Z2070,Z3489,(R (R (R Z5425 u27 27) u29 29) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5464 u27 27),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1017 u92 92),Z6951,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2157 u41 41) u46 46) u58 58),Z3619⟩,⟨⟨(R u71 Z325 71),(R Z5570 u29 29),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1225,(R Z7466 u52 52),Z1225,Z1225⟩,(R u126 Z2391 126),(R Z4330 u27 27)⟩,⟨⟨(R u76 Z574 76),(R (R Z5803 u53 53) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,(R (R Z1656 u94 94) u128 128),Z2699,Z4919⟩,⟨⟨(R Z779 u12 12),Z6781,(R Z779 u12 12),(R Z779 u12 12)⟩,Z1923,(R u127 (R u121 Z3056 121) 127),Z5146⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5491 u27 27),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,Z7061,Z1075,Z1075⟩,Z2224,Z3715⟩,⟨⟨(R u7 Z341 7),Z5633,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1280 121),Z7581,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 Z2443 127),(R Z4382 u29 29)⟩,⟨⟨(R Z621 u45 45),(R u61 Z6219 61),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1723,(R u126 Z2807 126),Z5019⟩,⟨⟨(R u1 Z823 1),Z6806,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1972,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z5216 u27 27) u114 114)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z5521 u29 29) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1128 u94 94),Z7199,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2253,Z3827⟩,⟨⟨(R u65 Z415 65),(R Z5678 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R (R Z1420 u12 12) u26 26) 28),Z7705,(R u28 (R (R Z1420 u12 12) u26 26) 28),(R u28 (R (R Z1420 u12 12) u26 26) 28)⟩,(R Z2501 u128 128),Z4556⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R u61 (R Z6695 u52 52) 61),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1805,(R u119 Z2864 119),(R (R Z5094 u27 27) u45 45)⟩,⟨⟨(R u90 Z901 90),Z6836,(R u90 Z901 90),(R u90 Z901 90)⟩,(R u71 Z2018 71),Z3422,(R Z5290 u45 45)⟩⟩,⟨⟨⟨Z289,(R (R Z5543 u29 29) u45 45),Z289,Z289⟩,⟨Z1193,Z7307,Z1193,Z1193⟩,Z2330,(R Z4134 u29 29)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5753 u45 45),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u127 Z1589 127),(R Z7813 u52 52),(R u127 Z1589 127),(R u127 Z1589 127)⟩,(R (R (R (R Z2634 u49 49) u52 52) u55 55) u59 59),(R Z4638 u45 45)⟩,⟨⟨(R u7 Z719 7),Z6750,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1836,Z2916,Z5117⟩,⟨⟨(R u28 Z975 28),(R Z6879 u52 52),(R u28 Z975 28),(R u28 Z975 28)⟩,(R Z2077 u100 100),Z3505,(R Z5434 u27 27)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18844 ok18844)
