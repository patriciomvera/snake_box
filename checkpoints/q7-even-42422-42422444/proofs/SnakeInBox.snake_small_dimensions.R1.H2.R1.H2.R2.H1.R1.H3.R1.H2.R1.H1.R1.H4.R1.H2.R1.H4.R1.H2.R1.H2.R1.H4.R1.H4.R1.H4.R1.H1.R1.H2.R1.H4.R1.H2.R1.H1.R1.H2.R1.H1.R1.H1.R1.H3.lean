import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s31558 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008905281637974068) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 12080037940) (lf 15369412773) (lf 15369412773)) (node (lf 8781650092566125297862) (lf 1130494776001740822) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 811059) (lf 8781587015776552484896) (lf 811059) (lf 811059))) (node (node (lf 112710479093893) (lf 1053925882802307096) (lf 112710479093893) (lf 112710479093893)) (node (lf 134152566751396) (lf 963886874261880886) (lf 134152566751396) (lf 134152566751396)) (node (lf 9076798002144061472918) (lf 1130525565012131902) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1941725)) (node (node (lf 7822230220957683957892) (lf 126454038577176) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 14161584323) (lf 119860458373196) (lf 14161584323) (lf 14161584323)) (node (lf 6510338135) (lf 747672311913824264) (lf 6510338135) (lf 6510338135)) (lf 3260711)) (node (node (lf 10478020867438799962132) (lf 12080021548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 113813212455107) (lf 125359358771296) (lf 113813212455107) (lf 113813212455107)) (node (lf 1099008066820014244) (lf 5903633724897170210836) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3539297))) (node (node (node (lf 1597575) (lf 1053944576446644282) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8412670159695316156468) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 1130512368456482842) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 972870984980430890) (lf 1859763) (lf 1859763))) (node (node (lf 2214731785) (lf 918817891968008216) (lf 2214731785) (lf 2214731785)) (node (lf 171531867422744) (lf 1026940568519524406) (lf 171531867422744) (lf 171531867422744)) (node (lf 136903762043093) (lf 1130522267282505802) (lf 136903762043093) (lf 136903762043093)) (lf 3252619)) (node (node (lf 1677910037) (lf 98966515908636) (lf 1677910037) (lf 1677910037)) (node (lf 125907840311491) (lf 8265123246295321624660) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332287299617) (lf 7969903241739952013320) (lf 53332287299617) (lf 53332287299617)) (lf 3359035)) (node (node (lf 2214846487) (lf 1116994970222805036) (lf 2214846487) (lf 2214846487)) (node (lf 1679437) (lf 137999045009434) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 720658410730946582) (lf 135805189808295) (lf 135805189808295)) (lf 3342703))) (node (node (node (lf 10000375941) (lf 14630469639) (lf 10000375941) (lf 10000375941)) (node (lf 1351112876580225060) (lf 9150566944242804670516) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 12544308436063486623812) (lf 1130534359092019232) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147447)) (node (node (lf 12013756563) (lf 7822338305145354944536) (lf 12013756563) (lf 12013756563)) (node (lf 1126004372998078618) (lf 15704342582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16711884953) (lf 138004682096744) (lf 16711884953) (lf 16711884953)) (lf 3162383)) (node (node (lf 119307280507029) (lf 112160655638556) (lf 119307280507029) (lf 119307280507029)) (node (lf 12027736550504854511622) (lf 8265123247394833252438) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746396616225063072) (lf 7231790286609372577804) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3162443)) (node (node (lf 10625756950164884619280) (lf 1026938369496236076) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 121510062301381) (lf 1130507969201946632) (lf 121510062301381) (lf 121510062301381)) (node (lf 1630363545429098538) (lf 7453376400973216923670) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 702645108377616408) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3691405347) (lf 954865381221548086) (lf 3691405347) (lf 3691405347)) (node (lf 52232641470535) (lf 1130525563401519142) (lf 52232641470535) (lf 52232641470535)) (lf 140754200477940)) (node (node (lf 117108525670547) (lf 8486466127796380549144) (lf 117108525670547) (lf 117108525670547)) (node (lf 11732412989545260630046) (lf 123157785346106) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224362949183415074970) (lf 8191029983444245594120) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 8412724189696705167388) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14564335813) (lf 9150639020528540401750) (lf 14564335813) (lf 14564335813)) (node (lf 15772442787) (lf 7010483400919983849484) (lf 15772442787) (lf 15772442787)) (lf 3408215)) (node (node (lf 12013838499) (lf 15301640236) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 1130507969470382092) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 8781370839695903424538) (lf 7449960551) (lf 7449960551)) (lf 981868290710913048)))) (node (node (node (node (lf 286731) (lf 12080701492) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 8264979113515059462196) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396644407632502292496) (lf 1130514567211335702) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056437) (lf 972867686445547556) (lf 2056437) (lf 2056437))) (node (node (lf 13691486349) (lf 6862999526919656341528) (lf 13691486349) (lf 13691486349)) (node (lf 4228309043) (lf 1035944469373550646) (lf 4228309043) (lf 4228309043)) (node (lf 66526426882133) (lf 1130512371275055172) (lf 66526426882133) (lf 66526426882133)) (lf 7986733119)) (node (node (lf 84022336846697872777953286) (lf 85765531205660) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 9150593979034708475980) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195735) (lf 8781415865796572561416) (lf 123710025195735) (lf 123710025195735)) (lf 3260715)) (node (node (lf 88521223397525) (lf 116553870131244) (lf 88521223397525) (lf 88521223397525)) (node (lf 129206375243971) (lf 128657893703776) (lf 129206375243971) (lf 129206375243971)) (node (lf 61029942616103) (lf 8191327227616722354196) (lf 61029942616103) (lf 61029942616103)) (lf 3457381))) (node (node (node (lf 873787397950718084) (lf 1035944471588290644) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 58827831894059) (lf 9150539922645040398388) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916739) (lf 137999044902938) (lf 14295916739) (lf 14295916739)) (node (lf 991349) (lf 8191327255104513048646) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1008889885857595416) (lf 1543675923) (lf 1543675923)) (node (lf 33539064487979) (lf 1117012562409111606) (lf 33539064487979) (lf 33539064487979)) (node (lf 123709622509721) (lf 1130534361910591562) (lf 123709622509721) (lf 123709622509721)) (lf 3326211)) (node (node (lf 1677910025) (lf 963856087936057372) (lf 1677910025) (lf 1677910025)) (node (lf 13758931077) (lf 119860995244116) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738332016672) (lf 8781587002582412951560) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3277117)) (node (node (lf 4228112411) (lf 1053954470104891436) (lf 4228112411) (lf 4228112411)) (node (lf 44535388872717) (lf 138001997799494) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108012517094375590) (lf 7453232285785140805654) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 15033491552) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 123157382692916) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130514568150859812) (lf 117112149942421) (lf 117112149942421)) (lf 7986798679)) (node (node (lf 46731190509587) (lf 9150503878454858579992) (lf 46731190509587) (lf 46731190509587)) (node (lf 4094124085) (lf 9150503897146556252218) (lf 4094124085) (lf 4094124085)) (node (lf 52232909840411) (lf 7453115184498247565320) (lf 52232909840411) (lf 52232909840411)) (lf 3293455)) (node (node (lf 119307817394325) (lf 8412670146501176623132) (lf 119307817394325) (lf 119307817394325)) (node (lf 15503777987) (lf 119861129461846) (lf 15503777987) (lf 15503777987)) (node (lf 7181492323) (lf 7969660049559096819724) (lf 7181492323) (lf 7181492323)) (lf 3457357)) (node (node (lf 15100813465) (lf 1008926169741606956) (lf 15100813465) (lf 15100813465)) (node (lf 130305886822541) (lf 1130517864806744072) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407411765419) (lf 909809595080851478) (lf 131407411765419) (lf 131407411765419)) (lf 3539325))) (node (node (node (lf 1188963496839159814) (lf 8633778871607937433624) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12148170899) (lf 1026922976333217846) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 1130511270018580522) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056411)) (node (node (lf 117108525703317) (lf 8265123213309972791320) (lf 117108525703317) (lf 117108525703317)) (node (lf 17248542881) (lf 126456320278586) (lf 17248542881) (lf 17248542881)) (node (lf 14832853197) (lf 7305604282303086018568) (lf 14832853197) (lf 14832853197)) (lf 3490077)) (node (node (lf 120409073885339) (lf 9150611967044938924060) (lf 120409073885339) (lf 120409073885339)) (node (lf 972891882010476680) (lf 8634085152666482901082) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 57731139264549) (lf 720652913172807692) (lf 57731139264549) (lf 57731139264549)) (lf 3359067)) (node (node (lf 15235113123) (lf 1117019159478976556) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 7449927759) (lf 7674611234566125731872) (lf 7449927759) (lf 7449927759)) (lf 10201653272)))) (node (node (node (node (lf 548899) (lf 117656804573238) (lf 548899) (lf 548899)) (node (lf 88859811120685952352403462) (lf 7896125296833490157620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 123709085573325) (lf 1130525562327777302) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056439) (lf 8191210143922015158310) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 8043591147639215128600) (lf 647185) (lf 647185)) (node (lf 3691307031) (lf 981902372551442486) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 1130517868967493702) (lf 66526426882073) (lf 66526426882073)) (lf 210014640521278)) (node (node (lf 118207768879251) (lf 1053928081825562652) (lf 118207768879251) (lf 118207768879251)) (node (lf 46734412128323) (lf 9150639015030982262860) (lf 46734412128323) (lf 46734412128323)) (node (lf 123160269373654) (lf 7674728314962298044424) (lf 123160269373654) (lf 123160269373654)) (lf 3391797)) (node (node (lf 121506840682645) (lf 125351036895276) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 9150621013826612281444) (lf 129207314800843) (lf 129207314800843)) (node (lf 61029808136231) (lf 7305604289999667413014) (lf 61029808136231) (lf 61029808136231)) (lf 3342697))) (node (node (node (lf 2483101701) (lf 1117009264881107028) (lf 2483101701) (lf 2483101701)) (node (lf 129205167022243) (lf 8486466143189543338036) (lf 129205167022243) (lf 129205167022243)) (node (lf 14430134419) (lf 1130507970812559392) (lf 14430134419) (lf 14430134419)) (node (lf 2040053) (lf 8191327257303536304202) (lf 2040053) (lf 2040053))) (node (node (lf 5570256915) (lf 10200989720) (lf 5570256915) (lf 5570256915)) (node (lf 34638576050203) (lf 15033172022) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272277) (lf 138002668781648) (lf 15101272277) (lf 15101272277)) (lf 3211529)) (node (node (lf 1677893641) (lf 10469425180) (lf 1677893641) (lf 1677893641)) (node (lf 125908377247941) (lf 9150593983432754987092) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025113761) (lf 1071931485487693832) (lf 123710025113761) (lf 123710025113761)) (lf 3547567)) (node (node (lf 6375858207) (lf 981901273039798316) (lf 6375858207) (lf 6375858207)) (node (lf 1495239061920055308) (lf 1130480481410842632) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 197919140266084) (lf 8781397859094644441110) (lf 197919140266084) (lf 197919140266084)) (lf 3408249))) (node (node (node (lf 188423) (lf 15301640203) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 125356405981236) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1130534359360454692) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130775)) (node (node (lf 46732801155093) (lf 8412670144302153367576) (lf 46732801155093) (lf 46732801155093)) (node (lf 4094074909) (lf 117660227125306) (lf 4094074909) (lf 4094074909)) (node (lf 1558297154224209946) (lf 5903624711100845686792) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3162391)) (node (node (lf 972865490711134344) (lf 8265105201110486532124) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 127008023044291) (lf 8634085150467459645526) (lf 127008023044291) (lf 127008023044291)) (node (lf 15504023779) (lf 5903633720499123699724) (lf 15504023779) (lf 15504023779)) (lf 3244369)) (node (node (lf 2885984291) (lf 14630469676) (lf 2885984291) (lf 2885984291)) (node (lf 8707854109071898132620) (lf 134699302060040) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 8191327228716233981974) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3441023))) (node (node (node (lf 221195) (lf 83566507950104) (lf 221195) (lf 221195)) (node (lf 3557187621) (lf 1116994970222805046) (lf 3557187621) (lf 3557187621)) (node (lf 122610110881991) (lf 1130522265135022122) (lf 122610110881991) (lf 122610110881991)) (lf 2105595)) (node (node (lf 99516339626117) (lf 9150566928849641881624) (lf 99516339626117) (lf 99516339626117)) (node (lf 4765294659) (lf 7896161338824648720460) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 7674566185375712411656) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 119859250954395) (lf 136349911810076) (lf 119859250954395) (lf 119859250954395)) (node (lf 118761216049288) (lf 125358956118106) (lf 118761216049288) (lf 118761216049288)) (node (lf 107598678058756990325784612) (lf 882782499758440460) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3490139)) (node (node (lf 55528357404707) (lf 837768490630168628) (lf 55528357404707) (lf 55528357404707)) (node (lf 14966989007) (lf 1130507970007253012) (lf 14966989007) (lf 14966989007)) (node (lf 16040935630) (lf 855771897110446112) (lf 16040935630) (lf 16040935630)) (lf 963856091224653852)))) (node (node (node (node (lf 1335429) (lf 1105974) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 9150503893848021368884) (lf 11208532105) (lf 11208532105)) (node (lf 1728595) (lf 1130493676758532122) (lf 1728595) (lf 1728595)) (node (lf 2056419) (lf 999890383721447462) (lf 2056419) (lf 2056419))) (node (node (lf 1695879) (lf 8633886957998994522136) (lf 1695879) (lf 1695879)) (node (lf 8120623129) (lf 1053959967663112246) (lf 8120623129) (lf 8120623129)) (node (lf 66526963769369) (lf 138001997692998) (lf 66526963769369) (lf 66526963769369)) (lf 2105569)) (node (node (lf 117657878806662) (lf 7822230220953321111580) (lf 117657878806662) (lf 117657878806662)) (node (lf 13758931139) (lf 8412679184486756958292) (lf 13758931139) (lf 13758931139)) (node (lf 1843297) (lf 7969885227341442498568) (lf 1843297) (lf 1843297)) (lf 3178809)) (node (node (lf 990879889489084556) (lf 954865381221548076) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1053955576194228418) (lf 128658296356966) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 127008828350631) (lf 7453205264187376533526) (lf 127008828350631) (lf 127008828350631)) (lf 3457387))) (node (node (node (lf 4630683653) (lf 14362402902) (lf 4630683653) (lf 4630683653)) (node (lf 128655344099490) (lf 8265123228703135580212) (lf 128655344099490) (lf 128655344099490)) (node (lf 1744981) (lf 1130517866417356832) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 14161191059) (lf 8412553050711841521688) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455803985946) (lf 1117018059967332406) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14564368537) (lf 134705073422430) (lf 14564368537) (lf 14564368537)) (lf 3326217)) (node (node (lf 5972959257) (lf 8633913981795782049820) (lf 5972959257) (lf 5972959257)) (node (lf 8412670172895966150788) (lf 126458065109076) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8302034753247350751392) (lf 6051198665889813790732) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227975)) (node (node (lf 53328528777233) (lf 14227767340) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082829) (lf 1130491476527284232) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076801099) (lf 8191210135125922136086) (lf 61030076801099) (lf 61030076801099)) (lf 3187075))) (node (node (node (lf 1237127) (lf 1117021359509012586) (lf 1237127) (lf 1237127)) (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 1130514568285077542) (lf 1761367) (lf 1761367)) (lf 8121147497)) (node (node (lf 86321931657363) (lf 9150539907251877609496) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228341815) (lf 8486484160886587736122) (lf 4228341815) (lf 4228341815)) (node (lf 122610245001371) (lf 7305586267904576503816) (lf 122610245001371) (lf 122610245001371)) (lf 3293463)) (node (node (lf 50031738724379) (lf 9150548916650155622428) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277897) (lf 125358687682646) (lf 13356277897) (lf 13356277897)) (node (lf 15772475619) (lf 7453160222693544607756) (lf 15772475619) (lf 15772475619)) (lf 3424597)) (node (node (lf 3422904355) (lf 15033172012) (lf 3422904355) (lf 3422904355)) (node (lf 5436465227) (lf 1103463281961631756) (lf 5436465227) (lf 5436465227)) (node (lf 15906726093) (lf 7010483408616565243930) (lf 15906726093) (lf 15906726093)) (lf 810731504870522904))) (node (node (node (lf 24740152582149) (lf 963853888912719896) (lf 24740152582149) (lf 24740152582149)) (node (lf 3557072917) (lf 1035940071326974006) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 1130512370872401982) (lf 122609976533143) (lf 122609976533143)) (lf 2105581)) (node (node (lf 6641530511650192507012) (lf 9150593950447406153752) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 5570650179) (lf 8634040108973627719756) (lf 5570650179) (lf 5570650179)) (node (lf 8265136760400524181660) (lf 8781370829800298774536) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3195173)) (node (node (lf 18143888236565) (lf 981883680853491756) (lf 18143888236565) (lf 18143888236565)) (node (lf 58829979607107) (lf 9150621008329054142554) (lf 58829979607107) (lf 58829979607107)) (node (lf 1099008066820260036) (lf 8191327223218675843084) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408225)) (node (node (lf 12148056227) (lf 1008905279020384308) (lf 12148056227) (lf 12148056227)) (node (lf 16040714443) (lf 134700107366420) (lf 16040714443) (lf 16040714443)) (node (lf 974947) (lf 7674755349754201849888) (lf 974947) (lf 974947)) (lf 98965106638900))))) (node (node (node (node (node (lf 286725) (lf 1026919680147488820) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1116991671687888948) (lf 15369281669) (lf 15369281669)) (node (lf 1712209) (lf 1130496975025029142) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 8191327234213792120864) (lf 679987) (lf 679987))) (node (node (lf 10470137988) (lf 10200907800) (lf 10470137988) (lf 10470137988)) (node (lf 134152566751380) (lf 981901273039798326) (lf 134152566751380) (lf 134152566751380)) (node (lf 9076798001593970114710) (lf 134702925938750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058959936815324)) (node (node (lf 7822230220957885309060) (lf 128653061865496) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 15235326147) (lf 9150566957436944203852) (lf 15235326147) (lf 15235326147)) (node (lf 6510338079) (lf 8781397851398063046664) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 10478020867438799962124) (lf 1116991671687872556) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 120410416455883) (lf 9150612004428334268512) (lf 120410416455883) (lf 120410416455883)) (node (lf 1892455) (lf 7969669061156398088212) (lf 1892455) (lf 1892455)) (lf 3375461))) (node (node (node (lf 1335443) (lf 1117004866834595916) (lf 1335443) (lf 1335443)) (node (lf 32438747504683) (lf 8486457135990288580660) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839151171) (lf 1130514567479771162) (lf 5839151171) (lf 5839151171)) (node (lf 1728691) (lf 1071950177185366058) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 954846689523843096) (lf 5435957257) (lf 5435957257)) (node (lf 1531963) (lf 1035947767908483126) (lf 1531963) (lf 1531963)) (node (lf 119311441764505) (lf 1103503968053215306) (lf 119311441764505) (lf 119311441764505)) (lf 3260675)) (node (node (lf 18143619768329) (lf 9150395794262824747036) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377182403) (lf 8412697198885266473044) (lf 125908377182403) (lf 125908377182403)) (node (lf 1585320401457315920) (lf 909801898499457032) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391803)) (node (node (lf 4228128799) (lf 954875276826345516) (lf 4228128799) (lf 4228128799)) (node (lf 44535388921925) (lf 137999716098084) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108016365720846534) (lf 8781370837496880168982) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 14630469643) (lf 11074117765) (lf 11074117765)) (node (lf 1351112876580225036) (lf 8412724202890844700724) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 12544308436063486623764) (lf 1130496975964553252) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974951)) (node (node (lf 14161240211) (lf 8043699234030272217112) (lf 14161240211) (lf 14161240211)) (node (lf 1126004372998013082) (lf 1117021358502264886) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9150593986187843240088) (lf 5460866824533992112136) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3211535)) (node (node (lf 88520954929289) (lf 7896161312436369653788) (lf 88520954929289) (lf 88520954929289)) (node (lf 98531217821735768159698950) (lf 8412697199984778100822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 10625756950164750401552) (lf 1053959967663112236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 130306155323589) (lf 1130512367248523272) (lf 130306155323589) (lf 130306155323589)) (node (lf 1630361895557480490) (lf 7674737329858134196246) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441021))) (node (node (node (lf 9739988966106397196292) (lf 6862891440528599253016) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3959840787) (lf 963872580610506806) (lf 3959840787) (lf 3959840787)) (node (lf 47834326425623) (lf 134701315325990) (lf 47834326425623) (lf 47834326425623)) (lf 1153058410315284696)) (node (node (lf 117110136283283) (lf 8634040080386325397528) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564858) (lf 125356808634426) (lf 1564858) (lf 1564858)) (node (lf 9224371956382669815962) (lf 675614717875765256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293467)) (node (node (lf 85232590957989897410068490) (lf 8634085118581622439964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14027366537) (lf 136353804124246) (lf 14027366537) (lf 14027366537)) (node (lf 8634112179769926238370) (lf 7305631306099873546252) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3424599)) (node (node (lf 15235063971) (lf 1117018059967332396) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 1130512367516958732) (lf 6375989323) (lf 6375989323)) (node (lf 61030076833839) (lf 882790196339834906) (lf 61030076833839) (lf 61030076833839)) (lf 1008889888475185176)))) (node (node (node (node (lf 548875) (lf 12080021515) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 102266661453876) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1513254010252525584) (lf 1130517865746268182) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2007267) (lf 8781650068370359042084) (lf 2007267) (lf 2007267))) (node (node (lf 112160656171140) (lf 7527082313574408159256) (lf 112160656171140) (lf 112160656171140)) (node (lf 3691405335) (lf 1053958868151468086) (lf 3691405335) (lf 3691405335)) (node (lf 48934106603545) (lf 1130525565414785092) (lf 48934106603545) (lf 48934106603545)) (lf 7449862207)) (node (node (lf 84023517438318590189256710) (lf 954848888547016732) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 15235375299) (lf 125358016593996) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195727) (lf 7305766411889671651336) (lf 123710025195727) (lf 123710025195727)) (lf 3457325)) (node (node (lf 88521223397517) (lf 117653515976748) (lf 88521223397517) (lf 88521223397517)) (node (lf 129207314784459) (lf 9150639026026098540640) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273252903) (lf 1071938082557460500) (lf 57731273252903) (lf 57731273252903)) (lf 3506533))) (node (node (node (lf 1089541) (lf 14227767303) (lf 1089541) (lf 1089541)) (node (lf 90067113590792198824411146) (lf 8043744285419708792884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1130534358689366042) (lf 14295916691) (lf 14295916691)) (node (lf 958565) (lf 972886378143219782) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 1026904284635512856) (lf 1812111379) (lf 1812111379)) (node (lf 33539064422427) (lf 1026943867054456886) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885015) (lf 1130522267685158992) (lf 16711885015) (lf 16711885015)) (lf 3350935)) (node (node (lf 48929945346057) (lf 1008892084880850972) (lf 48929945346057) (lf 48929945346057)) (node (lf 15369674949) (lf 9150566961834990714964) (lf 15369674949) (lf 15369674949)) (node (lf 1585320401054597152) (lf 8191327221019652587528) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211583)) (node (node (lf 6375596059) (lf 13690830892) (lf 6375596059) (lf 6375596059)) (node (lf 1495239061920104516) (lf 138002668888144) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108016365720617126) (lf 7969741119849947774998) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506547))) (node (node (node (lf 13221798021) (lf 1117015861950873696) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 9150593965840568942644) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130517866685792292) (lf 121510599237781) (lf 121510599237781)) (lf 7986798647)) (node (node (lf 46732801122323) (lf 7896161310237346398232) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094124077) (lf 116560715481146) (lf 4094124077) (lf 4094124077)) (node (lf 50033349713947) (lf 7674476113383164837896) (lf 50033349713947) (lf 50033349713947)) (lf 3326223)) (node (node (lf 720660063086346376) (lf 8634031075386093895708) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14430101703) (lf 9150566962934502342742) (lf 14430101703) (lf 14430101703)) (node (lf 6913024035) (lf 8191020978444014092300) (lf 6913024035) (lf 6913024035)) (lf 3490125)) (node (node (lf 123156108116120) (lf 1026940568519524396) (lf 123156108116120) (lf 123156108116120)) (node (lf 8707854109071898132676) (lf 1130522262853320712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 129207851638955) (lf 8781559988681230073878) (lf 129207851638955) (lf 129207851638955)) (lf 3359103))) (node (node (node (lf 1122437) (lf 85772107743256) (lf 1122437) (lf 1122437)) (node (lf 12550824099) (lf 1035930175722176566) (lf 12550824099) (lf 12550824099)) (node (lf 103367511432038939215151126) (lf 1130512369530224682) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056379)) (node (node (lf 99516071190661) (lf 8412697165899917639704) (lf 99516071190661) (lf 99516071190661)) (node (lf 2105505) (lf 128655343566906) (lf 2105505) (lf 2105505)) (node (lf 14832853149) (lf 7674539163777948139528) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 120409073868947) (lf 126454307012636) (lf 120409073868947) (lf 120409073868947)) (node (lf 114362498449544) (lf 123159932829786) (lf 114362498449544) (lf 114362498449544)) (node (lf 57731139018789) (lf 8781370831999322030092) (lf 57731139018789) (lf 57731139018789)) (lf 3391835)) (node (node (lf 8338730055520019054755) (lf 15704342572) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (node (lf 13503516619794991923246) (lf 7305766425083811184672) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 10200743947)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125353386082358) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 8412634130898297126964) (lf 15503515811) (lf 15503515811)) (node (lf 15101206735) (lf 137998776467478) (lf 15101206735) (lf 15101206735)) (node (lf 2023651) (lf 8191246172719034187814) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 8264952076524132401176) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 1008923970718318646) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 1130522267014070342) (lf 66526963769429) (lf 66526963769429)) (lf 210014103650366)) (node (node (lf 83573018345606) (lf 10469343260) (lf 83573018345606) (lf 83573018345606)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269373646) (lf 882780300735184904) (lf 123160269373646) (lf 123160269373646)) (lf 3424565)) (node (node (lf 121506572181645) (lf 128649974431788) (lf 121506572181645) (lf 121506572181645)) (node (lf 129207314768067) (lf 128658162139236) (lf 129207314768067) (lf 129207314768067)) (node (lf 65427854647335) (lf 7453178242589612261398) (lf 65427854647335) (lf 65427854647335)) (lf 3359083))) (node (node (node (lf 4630585349) (lf 981902375571374166) (lf 4630585349) (lf 4630585349)) (node (lf 12483649698) (lf 8634040095779488186420) (lf 12483649698) (lf 12483649698)) (node (lf 14698569923) (lf 1103490771094913056) (lf 14698569923) (lf 14698569923)) (node (lf 2007269) (lf 8781650096957661364312) (lf 2007269) (lf 2007269))) (node (node (lf 10134659219) (lf 1116976278525100056) (lf 10134659219) (lf 10134659219)) (node (lf 32439015923739) (lf 1117015860944044086) (lf 32439015923739) (lf 32439015923739)) (node (lf 136904298930389) (lf 1130534362313244752) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 5972893717) (lf 1116978477548355612) (lf 5972893717) (lf 5972893717)) (node (lf 117111747289221) (lf 8634103163766457532500) (lf 117111747289221) (lf 117111747289221)) (node (lf 123709890961569) (lf 5534689831825006821388) (lf 123709890961569) (lf 123709890961569)) (lf 3178821)) (node (node (lf 1318945) (lf 1008922871206674476) (lf 1318945) (lf 1318945)) (node (lf 114912724082885) (lf 1130484879457419272) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361843598311524) (lf 7453340372176197894166) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3424633))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 9150611980239078457396) (lf 7449600047) (lf 7449600047)) (node (lf 9002984002601856041108) (lf 1130496976098770982) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 16577781975)) (node (node (lf 46731190509573) (lf 8486457120597125791768) (lf 46731190509573) (lf 46731190509573)) (node (lf 4094009373) (lf 9150548933142830039098) (lf 4094009373) (lf 4094009373)) (node (lf 1558295504352788506) (lf 7969660047360073564168) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211543)) (node (node (lf 972865490711117960) (lf 8412679153700431380508) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 8486466157489704943750) (lf 123159664394326) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15772459235) (lf 7010438364923710062604) (lf 15772459235) (lf 15772459235)) (lf 3342673)) (node (node (lf 2886000675) (lf 1117012562409111596) (lf 2886000675) (lf 2886000675)) (node (lf 8707854107422429315212) (lf 137997836943368) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9224435015574619766954) (lf 972859989864153110) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3506559))) (node (node (node (lf 352267) (lf 837753097467297816) (lf 352267) (lf 352267)) (node (lf 3557187605) (lf 954875276826345526) (lf 3557187605) (lf 3557187605)) (node (lf 135804653084887) (lf 1130525563669954602) (lf 135804653084887) (lf 135804653084887)) (lf 2056429)) (node (node (lf 117108525670533) (lf 8412724187497681911832) (lf 117108525670533) (lf 117108525670533)) (node (lf 5033730115) (lf 8634031101774372962380) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 7969714090555602108424) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 981886983818403986) (lf 98959670804524) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1663051) (lf 9150612001129799385178) (lf 1663051) (lf 1663051)) (node (lf 13134604253569890156580) (lf 7969903243938975268876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3277151)) (node (node (lf 55528894341157) (lf 918833285130797108) (lf 55528894341157) (lf 55528894341157)) (node (lf 16040730831) (lf 1130512368053829652) (lf 16040730831) (lf 16040730831)) (node (lf 16040902862) (lf 882793494874718240) (lf 16040902862) (lf 16040902862)) (lf 1116978478555529244)))) (node (node (node (node (lf 1597573) (lf 442379) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 7896161325630509187124) (lf 1368201) (lf 1368201)) (node (lf 5839167571) (lf 1130494776270176282) (lf 5839167571) (lf 5839167571)) (node (lf 2056403) (lf 8781650069469870669862) (lf 2056403) (lf 2056403))) (node (node (lf 1687686) (lf 98966247473176) (lf 1687686) (lf 1687686)) (node (lf 8120606745) (lf 14362001462) (lf 8120606745) (lf 8120606745)) (node (lf 12691900403601495457816) (lf 1130534361642156102) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3162371)) (node (node (lf 1253401) (lf 8043591149838238384156) (lf 1253401) (lf 1253401)) (node (lf 14295802051) (lf 8634040113371674230868) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 8191246156226359771144) (lf 53332690018385) (lf 53332690018385)) (lf 3227961)) (node (node (lf 990878240020267148) (lf 1026922976333217836) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1053962173398221003) (lf 136354877866086) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 135805726941383) (lf 7674566193072293806102) (lf 135805726941383) (lf 135805726941383)) (lf 3162479))) (node (node (node (lf 4630814725) (lf 1117010364392734806) (lf 4630814725) (lf 4630814725)) (node (lf 128655344099490) (lf 8412697181293080428596) (lf 128655344099490) (lf 128655344099490)) (node (lf 48933972369429) (lf 1130522264463933472) (lf 48933972369429) (lf 48933972369429)) (lf 991351)) (node (node (lf 10403111059) (lf 8633913979596758794264) (lf 10403111059) (lf 10403111059)) (node (lf 11584825526706189451290) (lf 1053968763756265526) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 136903762026649) (lf 138003608305758) (lf 136903762026649) (lf 136903762026649)) (lf 3195149)) (node (node (lf 5972893705) (lf 102265050841116) (lf 5972893705) (lf 5972893705)) (node (lf 1630279) (lf 128657088397396) (lf 1630279) (lf 1630279)) (node (lf 9445746397716005191840) (lf 6124985642184786214924) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260743)) (node (node (lf 10625473221738958618640) (lf 1117009263874179116) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 130305886871749) (lf 1130493675550572552) (lf 130305886871749) (lf 130305886871749)) (node (lf 61030076604459) (lf 8781505945485701529622) (lf 61030076604459) (lf 61030076604459)) (lf 3219847))) (node (node (node (lf 1368199) (lf 16644104312) (lf 1368199) (lf 1368199)) (node (lf 3959857203) (lf 9150639001836842729524) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 1130517866820010022) (lf 52232775721031) (lf 52232775721031)) (lf 8121032793)) (node (node (lf 99516071190675) (lf 8043744270026546003992) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228341807) (lf 8634058113476532584506) (lf 4228341807) (lf 4228341807)) (node (lf 9224371956933029675210) (lf 7453160220494521352200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3162395)) (node (node (lf 50031738740763) (lf 8486484144393913319452) (lf 50031738740763) (lf 50031738740763)) (node (lf 14564335815) (lf 9150611998930776129622) (lf 14564335815) (lf 14564335815)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363)) (lf 3473749)) (node (node (lf 6644129827) (lf 1117015860944044076) (lf 6644129827) (lf 6644129827)) (node (lf 5436465223) (lf 1130484879725854732) (lf 5436465223) (lf 5436465223)) (node (lf 15906676941) (lf 7453205266386399789082) (lf 15906676941) (lf 15906676941)) (lf 83571943850008))) (node (node (node (lf 42334217805837) (lf 981868287690637336) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538661720085) (lf 1053954470104891446) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076798002144061571270) (lf 1130514569895690302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2105565)) (node (node (lf 7822122132367603810436) (lf 8486529178191163850776) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 6644392003) (lf 117661435084876) (lf 6644392003) (lf 6644392003)) (node (lf 1826911) (lf 8781388844198808289288) (lf 1826911) (lf 1826911)) (lf 3260709)) (node (node (lf 18143888236557) (lf 1008905279020367916) (lf 18143888236557) (lf 18143888236557)) (node (lf 99739700883462732043010058) (lf 128657491050586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1099008066820260004) (lf 972854492306014220) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3440993)) (node (node (lf 15369281699) (lf 1026919677798301748) (lf 15369281699) (lf 15369281699)) (node (lf 14966972615) (lf 1130534358286712852) (lf 14966972615) (lf 14966972615)) (node (lf 974931) (lf 909815092638990368) (lf 974931) (lf 974931)) (lf 954862086109429812))))) (node (node (node (node (node (lf 548869) (lf 1035926879402246196) (lf 548869) (lf 548869)) (node (lf 125906229436549) (lf 7822257255745224917044) (lf 125906229436549) (lf 125906229436549)) (node (lf 53331750412365) (lf 1130507970141470742) (lf 53331750412365) (lf 53331750412365)) (node (lf 13651122103079349665842) (lf 972865487422292000) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 112160656171140) (lf 1116976278525018136) (lf 112160656171140) (lf 112160656171140)) (node (lf 1098977826827436180) (lf 1008922871206674486) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 138001460822078) (lf 1777753) (lf 1777753)) (lf 7986864223)) (node (node (lf 1237015) (lf 9150638986443679940632) (lf 1237015) (lf 1237015)) (node (lf 13624729795) (lf 8634085144969901506636) (lf 13624729795) (lf 13624729795)) (node (lf 6376087639) (lf 7674611221371986198536) (lf 6376087639) (lf 6376087639)) (lf 3326247)) (node (node (lf 10478020865789331144716) (lf 102258474139692) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 129206509478091) (lf 126458870415456) (lf 129206509478091) (lf 129206509478091)) (node (lf 57731273482311) (lf 8191029990041315360788) (lf 57731273482311) (lf 57731273482311)) (lf 3391845))) (node (node (node (lf 1597587) (lf 963886877550231636) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 8634031088580233429044) (lf 58826892337187) (lf 58826892337187)) (node (lf 14430150867) (lf 1130517866014703642) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 972881980096708670) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5436088337) (lf 963853888912801816) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399019) (lf 1053962166686400566) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101272279) (lf 1130525565817438282) (lf 15101272279) (lf 15101272279)) (lf 3293443)) (node (node (lf 2214797335) (lf 837755296490635292) (lf 2214797335) (lf 2214797335)) (node (lf 14295867589) (lf 8486484175180238897236) (lf 14295867589) (lf 14295867589)) (node (lf 1585320401457315872) (lf 8781559980984648679432) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3506491)) (node (node (lf 6375612447) (lf 963882476215304236) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921869) (lf 138000118751274) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108016365720846502) (lf 7453223278585886048278) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359091))) (node (node (node (lf 13221601413) (lf 1117012563415990362) (lf 13221601413) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 8486511179185817124916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 12544308434414017740820) (lf 1130507971080994852) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974935)) (node (node (lf 7748434236364146507923) (lf 8412634115505134338072) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126002723126591642) (lf 16643981366) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1794139) (lf 5534653800828964536328) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 119307817394327) (lf 8043735265026314502172) (lf 119307817394327) (lf 119307817394327)) (node (lf 13893165251) (lf 8486484176279750525014) (lf 13893165251) (lf 13893165251)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3244363)) (node (node (lf 10805813401) (lf 14362001452) (lf 10805813401) (lf 10805813401)) (node (lf 114912724033677) (lf 1130514566271811592) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407546245291) (lf 8191246163922941165590) (lf 131407546245291) (lf 131407546245291)) (lf 3473789))) (node (node (node (lf 1188959098322862084) (lf 8043483061248158040088) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12550840499) (lf 981886979388424246) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (lf 140754200461528)) (node (node (lf 86321931657349) (lf 117657945423896) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564833) (lf 9150611983537613340730) (lf 1564833) (lf 1564833)) (node (lf 15101305051) (lf 8781325793804024987656) (lf 15101305051) (lf 15101305051)) (lf 3391773)) (node (node (lf 102814874558611) (lf 123155772080156) (lf 102814874558611) (lf 102814874558611)) (node (lf 14564237449) (lf 8412724223781565628506) (lf 14564237449) (lf 14564237449)) (node (lf 1876069) (lf 7453205258689818394636) (lf 1876069) (lf 1876069)) (lf 3490135)) (node (node (lf 11476983971) (lf 1053968763756265516) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1130514566540247052) (lf 7449731147) (lf 7449731147)) (node (lf 7449960527) (lf 8191327230915257237530) (lf 7449960527) (lf 7449960527)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 1116991672695062580) (lf 286739) (lf 286739)) (node (lf 10847144912192639614982) (lf 9150422829054728552500) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1513262256791076880) (lf 1130522263792844822) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007251) (lf 1071946878650482724) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 7822230218754297856024) (lf 253969) (lf 253969)) (node (lf 4228309031) (lf 14227767350) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 1130534361507938372) (lf 66526963769431) (lf 66526963769431)) (lf 210014640652382)) (node (node (lf 84023517546404981246148614) (lf 981870486713892892) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8338874188302428700867) (lf 126457528238156) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162959) (lf 7674701293364533772296) (lf 123710025162959) (lf 123710025162959)) (lf 3522861)) (node (node (lf 86322065875085) (lf 119852807667756) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416439491) (lf 136354475212896) (lf 120410416439491) (lf 120410416439491)) (node (lf 56631493189671) (lf 5903651740395191353366) (lf 56631493189671) (lf 56631493189671)) (lf 3228009))) (node (node (node (lf 872488965) (lf 14228185172) (lf 872488965) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 8265105214304626065460) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14698602707) (lf 1130494776672829472) (lf 14698602707) (lf 14698602707)) (node (lf 958549) (lf 999907975907491910) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 1035911484024471576) (lf 1812127763) (lf 1812127763)) (node (lf 34638576115755) (lf 1035951066443415606) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384921) (lf 1103503968455868496) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 5972893719) (lf 1026906483658768412) (lf 5972893719) (lf 5972893719)) (node (lf 14295801989) (lf 8634085149367948017748) (lf 14295801989) (lf 14295801989)) (node (lf 123710025179345) (lf 972852293282758664) (lf 123710025179345) (lf 123710025179345)) (lf 3309887)) (node (node (lf 4228112407) (lf 1117004865827602476) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104460) (lf 138003608412254) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 9076870067985174806694) (lf 8191102048734865047574) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (node (lf 7449468971) (lf 8486529193584326639668) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1103503965503078436) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 29139004497941) (lf 8043735262827291246616) (lf 29139004497941) (lf 29139004497941)) (node (lf 4094124061) (lf 9150539925943575281722) (lf 4094124061) (lf 4094124061)) (node (lf 1558297154224275530) (lf 7969624018563054534664) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 972865490711134356) (lf 116558702215196) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15503843527) (lf 8412724221582542372950) (lf 15503843527) (lf 15503843527)) (node (lf 7181459523) (lf 666609717644263436) (lf 7181459523) (lf 7181459523)) (lf 3178833)) (node (node (lf 1335331) (lf 1035947767908483116) (lf 1335331) (lf 1335331)) (node (lf 8117504253868195217548) (lf 1103503963624030216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234498250) (lf 936831192845123606) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3383707))) (node (node (node (lf 1253513) (lf 9150287705672744402968) (lf 1253513) (lf 1253513)) (node (lf 12550824083) (lf 1053944574500094006) (lf 12550824083) (lf 12550824083)) (node (lf 103367511405016791359471638) (lf 1130514568553513002) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 958525)) (node (node (lf 117108257235077) (lf 8634058094784834912280) (lf 117108257235077) (lf 117108257235077)) (node (lf 17181425824) (lf 9150639005135377612858) (lf 17181425824) (lf 17181425824)) (node (lf 15101305045) (lf 7305631303900850290696) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 102265051635858) (lf 128653330300956) (lf 102265051635858) (lf 102265051635858)) (node (lf 118760544960648) (lf 9150593986731289870426) (lf 118760544960648) (lf 118760544960648)) (node (lf 13134604255219359170628) (lf 7969732107153134878732) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3440987)) (node (node (lf 1351717) (lf 1117021358502264876) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 1130494775867523092) (lf 14027448523) (lf 14027448523)) (node (lf 131407411994831) (lf 7453340377673756033056) (lf 131407411994831) (lf 131407411994831)) (lf 1116976279532273688)))) (node (node (node (node (lf 1106053) (lf 126452897726518) (lf 1106053) (lf 1106053)) (node (lf 126455045701766) (lf 8633995059783214399540) (lf 126455045701766) (lf 126455045701766)) (node (lf 15101206733) (lf 1130534358420930582) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 8191327237512327004198) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 8412526029114077249560) (lf 647215) (lf 647215)) (node (lf 3691421721) (lf 1026938369496236086) (lf 3691421721) (lf 3691421721)) (node (lf 53332287332377) (lf 1103503967784779846) (lf 53332287332377) (lf 53332287332377)) (lf 17249018081)) (node (node (lf 963853893275631750) (lf 1116978477548273692) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 46734412128261) (lf 8043744303011894837332) (lf 46734412128261) (lf 46734412128261)) (node (lf 123160269340878) (lf 7453376393276635529224) (lf 123160269340878) (lf 123160269340878)) (lf 3473717)) (node (node (lf 720662262378037388) (lf 442412) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058124478226456770) (lf 9150639028225121796196) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 131407143526599) (lf 8781343815899115896854) (lf 131407143526599) (lf 131407143526599)) (lf 3391851))) (node (node (node (lf 2483134469) (lf 1008923973335646294) (lf 2483134469) (lf 2483134469)) (node (lf 15704875170) (lf 117659824472116) (lf 15704875170) (lf 15704875170)) (node (lf 14698569875) (lf 1130512368859136032) (lf 14698569875) (lf 14698569875)) (node (lf 2007253) (lf 1071975465952804952) (lf 2007253) (lf 2007253))) (node (node (lf 10403094675) (lf 7822257240352062128152) (lf 10403094675) (lf 10403094675)) (node (lf 11584834534455804051498) (lf 1053967664244621366) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709622493337) (lf 1130525566756962392) (lf 123709622493337) (lf 123709622493337)) (lf 3260681)) (node (node (lf 2214797321) (lf 7822257242551085383708) (lf 2214797321) (lf 2214797321)) (node (lf 125907840311429) (lf 125358553464916) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709622460577) (lf 5682263784414951669772) (lf 123709622460577) (lf 123709622460577)) (lf 3162439)) (node (node (lf 53328528793629) (lf 1026937269984591916) (lf 53328528793629) (lf 53328528793629)) (node (lf 121510062301387) (lf 1130485978969063432) (lf 121510062301387) (lf 121510062301387)) (node (lf 197920146923622) (lf 7674701301061115166742) (lf 197920146923622) (lf 197920146923622)) (lf 3449251))) (node (node (node (lf 581639) (lf 15435874315) (lf 581639) (lf 581639)) (node (lf 11142328850567594852390) (lf 126455917625396) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9003002017000365523092) (lf 1130507971215212582) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136356019618006)) (node (node (lf 46732801187861) (lf 8634031073187070640152) (lf 46732801187861) (lf 46732801187861)) (node (lf 11658617006051033448476) (lf 8265123232001670463546) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 122610245066955) (lf 5682272789415183171592) (lf 122610245066955) (lf 122610245066955)) (lf 3227927)) (node (node (lf 1269787) (lf 8634040082585348653084) (lf 1269787) (lf 1269787)) (node (lf 14027382981) (lf 9150593984532266614870) (lf 14027382981) (lf 14027382981)) (node (lf 15369789635) (lf 7231799293808627335180) (lf 15369789635) (lf 15369789635)) (lf 3375445)) (node (node (lf 3422871587) (lf 1026943867054456876) (lf 3422871587) (lf 3422871587)) (node (lf 8707854109071898083468) (lf 1130534357481406472) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9224444022773874507946) (lf 999881587628425238) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3539327))) (node (node (node (lf 614411) (lf 918817891967926296) (lf 614411) (lf 614411)) (node (lf 4094074917) (lf 963882476215304246) (lf 4094074917) (lf 4094074917)) (node (lf 122610110881943) (lf 138000118644778) (lf 122610110881943) (lf 122610110881943)) (lf 2056413)) (node (node (lf 117110136348821) (lf 8634085116382599184408) (lf 117110136348821) (lf 117110136348821)) (node (lf 6644342851) (lf 116561923440716) (lf 6644342851) (lf 6644342851)) (node (lf 14832803997) (lf 8191075019440519381000) (lf 14832803997) (lf 14832803997)) (lf 3326241)) (node (node (lf 119859250946194) (lf 954862082686615596) (lf 119859250946194) (lf 119859250946194)) (node (lf 58829979623499) (lf 8634112174264247173210) (lf 58829979623499) (lf 58829979623499)) (node (lf 13134604255219358924836) (lf 909804097522712588) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3318163)) (node (node (lf 10773348927599370608674) (lf 954862082686631988) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 13893198023) (lf 1130514567077117972) (lf 13893198023) (lf 13893198023)) (node (lf 131407344877774) (lf 7453376406470775062560) (lf 131407344877774) (lf 131407344877774)) (lf 128651921014828)))) (node (node (node (node (lf 1204359) (lf 136348502523958) (lf 1204359) (lf 1204359)) (node (lf 1351817) (lf 8043735278220454035508) (lf 1351817) (lf 1351817)) (node (lf 6107603027) (lf 1130496975293464602) (lf 6107603027) (lf 6107603027)) (node (lf 2056371) (lf 1071947978162110502) (lf 2056371) (lf 2056371))) (node (node (lf 1140957193) (lf 9150395792063801491480) (lf 1140957193) (lf 1140957193)) (node (lf 171527438237720) (lf 1117010363385823286) (lf 171527438237720) (lf 171527438237720)) (node (lf 123709622509781) (lf 1130517869235929162) (lf 123709622509781) (lf 123709622509781)) (lf 3187075)) (node (node (lf 18143619768341) (lf 8264952078723155656732) (lf 18143619768341) (lf 18143619768341)) (node (lf 15369543875) (lf 117661971955796) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018337) (lf 8781541966586139164680) (lf 53332690018337) (lf 53332690018337)) (lf 3277113)) (node (node (lf 990879889489035404) (lf 1053944574500093996) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1053962173263995074) (lf 136355146301546) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 135805726941351) (lf 7969714098252183502870) (lf 135805726941351) (lf 135805726941351)) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1035947770123173978) (lf 9463472261) (lf 9463472261)) (node (lf 33538124898341) (lf 8634058110177997701172) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 1130525562998865952) (lf 46734814781461) (lf 46734814781461)) (lf 8121147495)) (node (node (lf 12013723795) (lf 102264782405656) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 15435874358) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 1103512765488545886) (lf 16711950553) (lf 16711950553)) (lf 3244301)) (node (node (lf 88520954929301) (lf 9150422815860589019164) (lf 88520954929301) (lf 88520954929301)) (node (lf 12027664488512300269574) (lf 9150639019429028773972) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005126304) (lf 6272559594774731063308) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3293511)) (node (node (lf 87046200935750735069642768) (lf 981902372551442476) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 1130494775062216712) (lf 112713566560397) (lf 112713566560397)) (node (lf 58830516477995) (lf 7453367393773962166294) (lf 58830516477995) (lf 58830516477995)) (lf 3375485))) (node (node (node (lf 1630343) (lf 702645107706527768) (lf 1630343) (lf 1630343)) (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 1130522264866586662) (lf 52232775720983) (lf 52232775720983)) (lf 13872496543863466164312)) (node (node (lf 117108257235091) (lf 8265105198911463276568) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228309039) (lf 119859250413626) (lf 4228309039) (lf 4228309039)) (node (lf 9224371956933029675162) (lf 7674521149379438624776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 8634058096983858167836) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14027382921) (lf 126458199326806) (lf 14027382921) (lf 14027382921)) (node (lf 15504007331) (lf 675616916899020812) (lf 15504007331) (lf 15504007331)) (lf 3490133)) (node (node (lf 87650737709102135901454371) (lf 1035953265466703916) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 6376005711) (lf 1130491476795719692) (lf 6376005711) (lf 6376005711)) (node (lf 130307833233612) (lf 7674566195271317061658) (lf 130307833233612) (lf 130307833233612)) (lf 837753102634795032))) (node (node (node (lf 80999653353768227677749252) (lf 1008889885857513496) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 93091568025196665124454420) (lf 13690830902) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8191327264458147414166) (lf 1130517868430622782) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2007277)) (node (node (lf 7822230220957885309074) (lf 125354526933016) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 13356277955) (lf 9150548943038434689100) (lf 13356277955) (lf 13356277955)) (node (lf 53332690034775) (lf 7305658325498614562824) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 33537051025421) (lf 1026919677798285356) (lf 33537051025421) (lf 33537051025421)) (node (lf 99740291179273090748661770) (lf 9150639022727563657306) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1099004218327990436) (lf 8781623033578455236620) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3490145)) (node (node (lf 125906229436579) (lf 1035926877187260468) (lf 125906229436579) (lf 125906229436579)) (node (lf 16040714439) (lf 1130488178931875862) (lf 16040714439) (lf 16040714439)) (node (lf 974899) (lf 8781559994178788212768) (lf 974899) (lf 974899)) (lf 963869285364187188))))) (node (node (node (node (node (lf 155659) (lf 12080021511) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 8043618184630142189620) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 53331750395921) (lf 1130512368188047382) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 8191102056431446442020) (lf 2023669) (lf 2023669))) (node (node (lf 13691363460) (lf 810731499434704920) (lf 13691363460) (lf 13691363460)) (node (lf 134152566636692) (lf 1026937269984591926) (lf 134152566636692) (lf 134152566636692)) (node (lf 53332287348821) (lf 1130534361105285182) (lf 53332287348821) (lf 53332287348821)) (lf 7986864191)) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235342531) (lf 123158993305676) (lf 15235342531) (lf 15235342531)) (node (lf 105784551419033653416149022) (lf 765686710423339016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195179)) (node (node (lf 10478020867438799912972) (lf 112155286749228) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 120410282221763) (lf 9150621011627589025888) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029942616135) (lf 8191246162823429537812) (lf 61029942616135) (lf 61029942616135)) (lf 3424613))) (node (node (node (lf 1597603) (lf 1008922873824018516) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 116560312827956) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698586323) (lf 1130525562596212762) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 1071961172301643838) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 981868287690719256) (lf 1204243) (lf 1204243)) (node (lf 34638710399003) (lf 14630469686) (lf 34638710399003) (lf 34638710399003)) (node (lf 136904298930391) (lf 138002266128458) (lf 136904298930391) (lf 136904298930391)) (lf 3318163)) (node (node (lf 48930482233367) (lf 954848888547098652) (lf 48930482233367) (lf 48930482233367)) (node (lf 15369609413) (lf 8634058127770183745620) (lf 15369609413) (lf 15369609413)) (node (lf 1585320401457250336) (lf 936823496263729160) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3522875)) (node (node (lf 2080595991) (lf 981896874993221676) (lf 2080595991) (lf 2080595991)) (node (lf 42336231399437) (lf 138001460928574) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071983720075411622) (lf 8191093041535610290198) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3391859))) (node (node (node (lf 11074183301) (lf 1035951068658057312) (lf 11074183301) (lf 11074183301)) (node (lf 1351112876580175884) (lf 8634085131775761973300) (lf 1351112876580175884) (lf 1351112876580175884)) (node (lf 12544308436063486509076) (lf 1130512369127571492) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 974903)) (node (node (lf 1220629) (lf 112160387203096) (lf 1220629) (lf 1220629)) (node (lf 9224227823600260169882) (lf 8043699252721969889338) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 52232909905995) (lf 7231754255613330292744) (lf 52232909905995) (lf 52232909905995)) (lf 3260687)) (node (node (lf 119307280507017) (lf 8265096193911231774748) (lf 119307280507017) (lf 119307280507017)) (node (lf 14430036163) (lf 8634058128869695373398) (lf 14430036163) (lf 14430036163)) (node (lf 7181475939) (lf 7674512144379207122956) (lf 7181475939) (lf 7181475939)) (lf 3342667)) (node (node (lf 15100813469) (lf 1117010363385823276) (lf 15100813469) (lf 15100813469)) (node (lf 130306155323533) (lf 1103496267042521096) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307900334251) (lf 7674755344256643710998) (lf 130307900334251) (lf 130307900334251)) (lf 3506557))) (node (node (node (lf 1188963496369373188) (lf 8412417942723020161048) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12148170915) (lf 1008908577555300406) (lf 12148170915) (lf 12148170915)) (node (lf 65426780905495) (lf 1130507971483648042) (lf 65426780905495) (lf 65426780905495)) (lf 2056427)) (node (node (lf 99516339658901) (lf 9150548914451132366872) (lf 99516339658901) (lf 99516339658901)) (node (lf 2105535) (lf 8634112156672061128762) (lf 2105535) (lf 2105535)) (node (lf 14832853205) (lf 5903651732698609958920) (lf 14832853205) (lf 14832853205)) (lf 3440925)) (node (node (lf 120407060603027) (lf 125354795368476) (lf 120407060603027) (lf 120407060603027)) (node (lf 118761216065732) (lf 8486511200076538052698) (lf 118761216065732) (lf 118761216065732)) (node (lf 57731139264581) (lf 7674566187574735667212) (lf 57731139264581) (lf 57731139264581)) (lf 3227993)) (node (node (lf 15235080355) (lf 15435874348) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 1130517865075179532) (lf 6375989319) (lf 6375989319)) (node (lf 7449960495) (lf 972862188887408666) (lf 7449960495) (lf 7449960495)) (lf 1053925884748972056)))) (node (node (node (node (lf 548883) (lf 102258474139655) (lf 548883) (lf 548883)) (node (lf 10847144912193109417990) (lf 7822338320538517733428) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 14027448525) (lf 1103503964563554326) (lf 14027448525) (lf 14027448525)) (node (lf 2007219) (lf 7969849215037097885734) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 7896017195049270280216) (lf 385041) (lf 385041)) (node (lf 4228309015) (lf 1117009263874179126) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 1130514570432561222) (lf 53332287348761) (lf 53332287348761)) (lf 210014640652350)) (node (node (lf 84023517546408279781031942) (lf 1026906483658686492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1613893) (lf 128656551526476) (lf 1613893) (lf 1613893)) (node (lf 122610245099727) (lf 7453367386077380771848) (lf 122610245099727) (lf 122610245099727)) (lf 3408175)) (node (node (lf 88521223348365) (lf 123151745204268) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509461699) (lf 126459138850916) (lf 129206509461699) (lf 129206509461699)) (node (lf 65428391780423) (lf 7010456384819777716246) (lf 65428391780423) (lf 65428391780423)) (lf 3309929))) (node (node (node (lf 1409359877) (lf 14227767307) (lf 1409359877) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 8412679166894570913844) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 1130496975696117792) (lf 14430134467) (lf 14430134467)) (node (lf 958517) (lf 8781650087062056714310) (lf 958517) (lf 958517))) (node (node (lf 3422773267) (lf 1053925882802389016) (lf 3422773267) (lf 3422773267)) (node (lf 34638576115739) (lf 1053965465221333046) (lf 34638576115739) (lf 34638576115739)) (node (lf 136903762043033) (lf 1130525566220091472) (lf 136903762043033) (lf 136903762043033)) (lf 3178761)) (node (node (lf 2214797333) (lf 1053928081825644572) (lf 2214797333) (lf 2214797333)) (node (lf 15369543813) (lf 123159530176596) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179297) (lf 999873891047030792) (lf 123710025179297) (lf 123710025179297)) (lf 3350935)) (node (node (lf 6375596055) (lf 963886874261880876) (lf 6375596055) (lf 6375596055)) (node (lf 1495237412451287052) (lf 138004682154094) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 66527500755045) (lf 747680008495218710) (lf 66527500755045) (lf 66527500755045)) (lf 3375481))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 8634103146174271488052) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1130525563267301412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130791)) (node (node (lf 46731190542357) (lf 8265096191712208519192) (lf 46731190542357) (lf 46731190542357)) (node (lf 4094074925) (lf 8043744288718243676218) (lf 4094074925) (lf 4094074925)) (node (lf 1558297154224275482) (lf 5534689829625983565832) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 972861642219094152) (lf 9150539909450900865052) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503909063) (lf 8486511197877514797142) (lf 15503909063) (lf 15503909063)) (node (lf 7181459491) (lf 8781316788803793485836) (lf 7181459491) (lf 7181459491)) (lf 3211601)) (node (node (lf 2617548835) (lf 1053962166686400556) (lf 2617548835) (lf 2617548835)) (node (lf 8707800064226900869260) (lf 1130525561388253192) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234498218) (lf 8781587010278994346006) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3408255))) (node (node (node (lf 106507) (lf 810731499300421656) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 12482723894) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215052822) (lf 1130517867088445482) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 25502318652)) (node (node (lf 117110136316053) (lf 119856968712216) (lf 117110136316053) (lf 117110136316053)) (node (lf 1597507) (lf 136351925076026) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7453205256490795139080) (lf 15101305037) (lf 15101305037)) (lf 3211553)) (node (node (lf 119857237680274) (lf 9150638988642703196188) (lf 119857237680274) (lf 119857237680274)) (node (lf 118761216065672) (lf 8634103167064992415834) (lf 118761216065672) (lf 118761216065672)) (node (lf 13134604255219359170596) (lf 738667311682322444) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3473755)) (node (node (lf 29140078338083) (lf 16643981356) (lf 29140078338083) (lf 29140078338083)) (node (lf 14027448519) (lf 1130496974890811412) (lf 14027448519) (lf 14027448519)) (node (lf 16040935654) (lf 7674701306558673305632) (lf 16040935654) (lf 16040935654)) (lf 85770967105564)))) (node (node (node (node (lf 1204357) (lf 442375) (lf 1204357) (lf 1204357)) (node (lf 1368229) (lf 112162266251316) (lf 1368229) (lf 1368229)) (node (lf 123159329751244) (lf 1130491477735243802) (lf 123159329751244) (lf 123159329751244)) (node (lf 2023603) (lf 972868785957175334) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 8486313005409049673752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8120623157) (lf 1035945568885194806) (lf 8120623157) (lf 8120623157)) (node (lf 66526426865689) (lf 1130525565549002822) (lf 66526426865689) (lf 66526426865689)) (lf 2105593)) (node (node (lf 117657945956486) (lf 810733698457960476) (lf 117657945956486) (lf 117657945956486)) (node (lf 11953940561512599404548) (lf 8265105231896812109908) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 122610177982670) (lf 7674737322161552801800) (lf 122610177982670) (lf 122610177982670)) (lf 3522869)) (node (node (lf 990879889489084564) (lf 136347495350316) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 981897982156300482) (lf 136354743648356) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 131407143526567) (lf 7010483406417541988374) (lf 131407143526567) (lf 131407143526567)) (lf 3441003))) (node (node (node (lf 2483200005) (lf 1035945571099918422) (lf 2483200005) (lf 2483200005)) (node (lf 15704998059) (lf 9150548929844295155764) (lf 15704998059) (lf 15704998059)) (node (lf 8043744303020015894674) (lf 1130514567882424352) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007221) (lf 1071978764487688286) (lf 2007221) (lf 2007221))) (node (node (lf 12013707411) (lf 8043618169236979400728) (lf 12013707411) (lf 12013707411)) (node (lf 11584834534455804051482) (lf 15301640246) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16711885013) (lf 1130534362850115672) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 48930482233353) (lf 8412553052910864777244) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377182341) (lf 9150611997831264501844) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005191888) (lf 5903624713299868942348) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3211591)) (node (node (lf 53328528777241) (lf 1053958868151468076) (lf 53328528777241) (lf 53328528777241)) (node (lf 130306155323595) (lf 1130488177992351752) (lf 130306155323595) (lf 130306155323595)) (node (lf 1925227) (lf 7969849206241004863510) (lf 1925227) (lf 1925227)) (lf 3506553))) (node (node (node (lf 1122439) (lf 15704342539) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 9150620987438333214772) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 1130512369261789222) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2039929)) (node (node (lf 83417800140907063963435012) (lf 116558433779736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1564735) (lf 8412697184591615311930) (lf 1564735) (lf 1564735)) (node (lf 122610245066907) (lf 5903633718300100444168) (lf 122610245066907) (lf 122610245066907)) (lf 3277079)) (node (node (lf 32437673631771) (lf 117658213859356) (lf 32437673631771) (lf 32437673631771)) (node (lf 14564253893) (lf 8634103164865969160278) (lf 14564253893) (lf 14564253893)) (node (lf 15369789603) (lf 7305586270103599759372) (lf 15369789603) (lf 15369789603)) (lf 3391829)) (node (node (lf 6644097059) (lf 1053965465221333036) (lf 6644097059) (lf 6644097059)) (node (lf 1695823) (lf 666609718516678668) (lf 1695823) (lf 1695823)) (node (lf 15906726117) (lf 8781650060673777647638) (lf 15906726117) (lf 15906726117)) (lf 136348502523915))) (node (node (node (lf 1155085) (lf 954846689523761176) (lf 1155085) (lf 1155085)) (node (lf 4094074901) (lf 1008918473160097846) (lf 4094074901) (lf 4094074901)) (node (lf 122609976631495) (lf 1130534359763107882) (lf 122609976631495) (lf 122609976631495)) (lf 2105589)) (node (node (lf 117110136283269) (lf 123155503644696) (lf 117110136283269) (lf 117110136283269)) (node (lf 5033746499) (lf 9150539935839179931724) (lf 5033746499) (lf 5033746499)) (node (lf 14832738461) (lf 720650714149552136) (lf 14832738461) (lf 14832738461)) (lf 3522851)) (node (node (lf 1286173) (lf 963869282075574316) (lf 1286173) (lf 1286173)) (node (lf 58829979639883) (lf 126458467762266) (lf 58829979639883) (lf 58829979639883)) (node (lf 130307497435301) (lf 936825695286984716) (lf 130307497435301) (lf 130307497435301)) (lf 3375457)) (node (node (lf 10773348927598900822020) (lf 963869282075590708) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14966972619) (lf 1130517865612050452) (lf 14966972619) (lf 14966972619)) (node (lf 974965) (lf 7674737335355692335136) (lf 974965) (lf 974965)) (lf 136348502523948)))) (node (node (node (node (lf 1335431) (lf 981886982408585274) (lf 1335431) (lf 1335431)) (node (lf 11141415048) (lf 8265096207105371308084) (lf 11141415048) (lf 11141415048)) (node (lf 5704933395) (lf 1130507970409906202) (lf 5704933395) (lf 5704933395)) (node (lf 1859795) (lf 8191327239711350259754) (lf 1859795) (lf 1859795))) (node (node (lf 2214731789) (lf 837753097467379736) (lf 2214731789) (lf 2214731789)) (node (lf 171531867439156) (lf 1008926169741606966) (lf 171531867439156) (lf 171531867439156)) (node (lf 14564384981) (lf 1103500669518282826) (lf 14564384981) (lf 14564384981)) (lf 3195139)) (node (node (lf 13745439023113) (lf 8412526031313100505116) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111747289283) (lf 9150548947436481200212) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 7674755336560062316552) (lf 53332689952801) (lf 53332689952801)) (lf 3309881)) (node (node (lf 2214846491) (lf 12482723884) (lf 2214846491) (lf 2214846491)) (node (lf 1053962173398212802) (lf 137998105485324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407143297191) (lf 8191075027137100775446) (lf 131407143297191) (lf 131407143297191)) (lf 3309935))) (node (node (node (lf 10000343173) (lf 1053962168632688730) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 119858847760436) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933972254741) (lf 1071944680097038368) (lf 48933972254741) (lf 48933972254741)) (lf 8121147479)) (node (node (lf 14161207443) (lf 9150422813661565763608) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998078634) (lf 1117019159478976566) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101272217) (lf 1130534363252768862) (lf 15101272217) (lf 15101272217)) (lf 3260685)) (node (node (lf 84122774184073) (lf 8633995046589074866204) (lf 84122774184073) (lf 84122774184073)) (node (lf 12027736546106338197510) (lf 136353669906516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397715736690848) (lf 7010429357724455305228) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3342663)) (node (node (lf 10625756950164884652056) (lf 1008923970718318636) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 130305886871693) (lf 1130496974085505032) (lf 130305886871693) (lf 130305886871693)) (node (lf 1630363545429098570) (lf 7674728322658879438870) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3391869))) (node (node (node (lf 1122313) (lf 6641530511643681980440) (lf 1122313) (lf 1122313)) (node (lf 3959873587) (lf 918836583665713206) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 1103503965637296166) (lf 48934106488855) (lf 48934106488855)) (lf 1153058410315284696)) (node (node (lf 99516339626131) (lf 8412679151501408124952) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309023) (lf 9150566947541339553850) (lf 4228309023) (lf 4228309023)) (node (lf 9224371956933029609626) (lf 7969669054559328321544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14564253833) (lf 128657222615126) (lf 14564253833) (lf 14564253833)) (node (lf 15772442819) (lf 8781325796003048243212) (lf 15772442819) (lf 15772442819)) (lf 3359063)) (node (node (lf 11476967587) (lf 1053967664244621356) (lf 11476967587) (lf 11476967587)) (node (lf 7449747535) (lf 1130496974353940492) (lf 7449747535) (lf 7449747535)) (node (lf 1957999) (lf 720660609754202138) (lf 1957999) (lf 1957999)) (lf 963853892201398296))) (node (node (node (lf 81000833945388945089052676) (lf 1026904284635430936) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 99517816152213) (lf 1117004865827602486) (lf 99517816152213) (lf 99517816152213)) (node (lf 9076770979996205891734) (lf 1130522266477199422) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2007261)) (node (node (lf 7822230218758660702340) (lf 9150611964845915668504) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 13624713411) (lf 8634058123372137234508) (lf 13624713411) (lf 13624713411)) (node (lf 6510338139) (lf 8191102041038283653128) (lf 6510338139) (lf 6510338139)) (lf 3227943)) (node (node (lf 33537319477261) (lf 1035926877187244076) (lf 33537319477261) (lf 33537319477261)) (node (lf 99740291233317385788735498) (lf 136354072559706) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9003074083391570215076) (lf 999876090070286348) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 12148056197) (lf 1053941275965177908) (lf 12148056197) (lf 12148056197)) (node (lf 16040845519) (lf 1130491477466808342) (lf 16040845519) (lf 16040845519)) (node (lf 811091) (lf 936836690403262496) (lf 811091) (lf 811091)) (lf 981883683873701940))))))
set_option maxRecDepth 524288 in
private def p31558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ac14882ed18aa085c7878237188a2f8411f8c6684c7047433582e3183d047616c811c831708e40118ecc823b047416b86690ce2199c335818b1dc20bb40ba8171046e02d40e28c031eb62fba01bc2cb006e047415d825f04b6062c30486690c3a199c33589ff050602d40ba418b8cce19ac11b8c1c823b0b6479240d78066019201bc2cb056e0ae4131825f04b6088c3678ecb183e2f047708c050dfa2f8478d8f8b03162fc4618811d1dc2301478d818b186206847c58bf100a2042436886d70f721e74366870101ae3b8c01b8c550432311237ec23f043a3112367c6690cd6305c60f8ee1180a1bf461881751e1e02d45f08bf1013a047c36746fd9dc2301405081230d9f3e3402780610d5e1ac43dc87bb0dfa1b3c7718c5501ae2f8411f82171889035e334866b1f162fc406b817702e13e2e334866b1f153e36334866b005a00bc5f08bf11f1702d40c68172982f3e2c02782e5182e028409a829d0e3e1c743ba879d0d6e1c040308ee30062306c10b8c189f173dec304861d0cce0a0c52c4f8984be0b6415b47cb8f9a1f2c75a4f87983a16ec6114bcf979e2eda7c2c6190c22199c7c1c5a90be93e061f9809a9eff000c0324f7d87fe144a7bdc0b51d993de6617819f034230747708c029e3b3c7402986c70e02025c2f482109e07025c78187069eef19a43338c6d1d1631aa7bac1d30b2208427b9c7ad0dfd3dc66018bef177e3dbe08f81089edb1bc47b5c7ad0d653da62dd8c589ecf048c0dd4f658cd2199c1f283e918b23a2c62b4f6380a2025c790810e8e431f343904f6185222aea7afc6690cce3a2c1cd8be3077232427aec1cf04153d6e09088ae9eb3199c5604f5798b216446474f558f761aea64cc5910b1232627a9c6690cce306c61185911d16308272cc6050cde39643d24f519e9a1a427a7c6291d6a3d363378e590f953d2e6488f2d195d3bce3028ef30f053d2602180829e8f1eec3834f2d87f63cb27a2c045010d3c6e01e80829de30fb477846ab87ca0fa464746a78e7e025c35586ca8d3b1bf4381869d0d4e1abc39e8f1a9e871b1404b46a1812e1b04362869d0d421abc39c8f1b9e3601927a0c097067e1b1479fc7ad0e713cf638187750e793cee029805518ad2e662dd8b989e73073411d4f3783a6082a79ac65b0b693cce17b833e9de319a43338ef09e630bdc23283429e5b19a47964f2f804608ea796c4790a2d3cae7458c969e53018400081089e4f0fb404d4f258cd6199c5378995044e2b0278fcf1f012d3c8e3d686d49e431b543d686c49e3f1b1c78ece8302113c6e002833e9e3301c40398c1c9e2f063c76d471980a209e4090829d02121c6478ac7b90da13c4e0308edf812e3b7c35746e18f3a1b8277acef50df93c460d381089e1f062c77f4f0d805e04c40304f0b8f721bf2784c7bb0db93c1e34e874d08153c163dc87349e071eec3614eef812e3bbc3644f018376025c76f86ec9dff19ac33481709dfb02cc0894efb8dae1e743804ef98212018477bc6d11deb1ee43574ef38f9a1e92778c3b907353bbe1048eed8d4e1c0a775c7cf0f2b1f043ca4ee9814a06ea773c703012e1a9c3644ee18cd619a47704ee58cd6199c11b4ee383a60822770c0bb02e93b7e3dc86c09dbb05dc0bc817b17f62fac76dc04101053b66334866707ce0f8c76bcc9b1d1632a276ac63b0d1e3926724865c9d9f19d430d86091d9d3b4e20183ca9da308047444ecf8656113a766c66b0cd205d2765c66b05c53b2631a832509e6113a331c6350942198a763c631096e197a356c6ad0f6d3b160db85249d870fec04d4ec182b2060275ac63b0d211c463e087108a4f19bc2938eb50f7d3afe0f080289d7b1494316841b0ef61d642214ebb8c8e1a4275cc0e70c6209941414eb78eae3ad63e087789d6703a40cb47138c6a109425184f501d211420f1c66f03c61c4a758c63504ca03bc1414eaf8ca212ac756c6971d4d1ea63d486048dcf1b9c3acc7b50eb13aae318864f0cc11c963b8877f0e493aa63aa87698f9a1da2753c6310cbd3a960e385409d4718143b687b50f513a863aa875f8f9a1d7a74fc66b05820b0c13582349d3b1ed43894563804600942b14e9b8c9a123c74cc10708d53a5e27985db06620f2a74ac5d909d20e2c1e54e938cba148c3d987b50ef53a4631985790d02113a747c2c51d1b077c11a447788f211dc0624481860a1202745c3f5060a0e7a744c63705013a1e5858b130b5e2c32332c6950cc90b1633582c49d0b1cec741c79d0dad3a0613282809cff02640144e7d8c5615d473dc66f0f0e078e3da87c283c307840f186249cf30fdc1cf4d898ca214426c3c3ff013536166c48d8508be361a73bc6970cc939d601283010606040413f86249ce7050c0e54e71827a39be05980fa9cdb13bc1ea4e6b897a1992240c3f5072d11f6240861508f92f3e5e284c9179d0d561aa847c9ccb0bfc7324e698a62399e1f885129ccb0ecc731c3ed072d07f610281fd0051398627b86829cbf0dd472ec4cd1cb719bc3b48e598f9a1ef272bc1e5046539563d887858f821e12729c2411ca319bc38587a30f89393e27786829c9b0dd42694e4b8826026a724c7af1c8f1f343e54e45818605ba721ce43165e12245a94e43891a124c58e4e41885210ac0144e3f8972226a71ec1e5042938ee27e8e398842133232ec6290cb9) (ReplayFast.packedGroup 6 0x186430886670cd6325c807c5ad200b16445734bad9f6a3294335900517d23ed465f83e500e2013c0d48253012e1b0c3dd86dd0e0e403c61d8c730b760ac45d6822f001a0572807cbe91f6a32fc1f280710352013c12980970d861eec3838c611dca31cc2dd82b103a608ba7fdc5b91cb13fae2c38cb09f6b3fec7f5900f014202740518fb5202740541728c38a01f2fa476c80710356403c7f58c87049a013c04b86c50f5a1ce436087b90e9a1bb47fd90152032199c3348e8b09fe404c63c82e5186a04d40e050158cd2199c80a50198cd6405e1718c7c9fd72fa47fd900f035601c43459017013a028c7f5501784963b6402780970d821b143dc87ad0e9a1ce433386691d16326c76c9013196640561f68fdd9fba0e7a809c04f0cd2199c28284ff067a102417783a10739404661d82e318cd403e772900e990f3b2c643500fa01e3b2c633500f97d21a2c7ff500b8b221a827ffc6670cd608dc63b4ffb97d213243358fc51ff93fde1468c5897d32fa47e0c3f91f492fa68038be89e670f640278f329eff013c19f4be99efe32946578be91f5b3b2c6404c8b8b0617ba5f4cf7f07b2028c038804f0352313c639824b012e1b043dc874d08160e841d183a519163d145f44c4f809e199c3358c3b047631840ef824f1f5a313a783c0971e0e1b027bfc6670be23dfc26483f91ffd3dfe803866720023fdc125900b099206ac7e08071009e3f9464e80ad01460f7404b86c10d861ee43dd86af0e9a1b74383815d193a028c7bf8ffb04553fde26481ab00e219a433390031fee0fe4010839ea017199c7fa80591f823fdc1258ff3099206ac038804f0cce327405183dd012e1b0436287b90f5a1d3439c86ff201617d42c1900d191e3e6c79b8c58a01b0f74051804f081a13f41a0500b80e2132464e80a30356013c1ee80970d8a1eb439c86c30f761c1c36e86c10f721d34357805907fa323c7bf822b1ff60574053800f00020cf4031900988b2046c08a4f7f809e3dfa7fdc1770cea19cc7fd8083011201141e54ffb993a0f745f2807b09fe10227fbc4c9035601c48018ffb1fee3dda801cc9d07ba31227e0cfc10cd6400a803c3f31f493f76010809a9f83199c8008fc109923ffa7e0c4c90cd2199c33582b11fba007c010809904763f02801d003200b0b8c64050038cce19ac158823718e540061fc85f09fff19ac7fec2e318f53fe6333866b046e31b27eec6670cd60ac47fc82371fb93fee33586670476009c33483f9073d3fe6158815b1f023fde1f384c900e23fcc624c04f0cce19ac6368c9d1876028c6244ff587e617c27c1c3f30c3218443338c3b1f053fce1fc809a989308ec62c81df049e31247d6c09700623eb27f8cc3b1fcd3fbe65f846518293fb65f48ef1195d3fae5f58ef119653f2e7e58ca89f6b320463e8be109923ed2342c6851cb13e663458f989fd33b746204fe79fb6319a365c6cb012d3f2e3458ca4975b0ac42dd84c9099608b41178bad0d0e0b4c7e54fe5982213246044fe399361a2c64b4fe1982a0f946044c0d9e52303276bc6690cce3b5a7efc6690cce31e46408e8b099231ea7eecf77099231ca606cc67049a321a39fcf190e7e058c0568c0c8e7f1cfc1588fc29fb73f0c63b4fd987420e6a7ebc04501053f56617817917dd3f4e08f80629fa3047c0854fcf809e048c08540d7809e035a7e6c04f005601927e5c1db03b239627e4c0371f0e30aa7e3c5bb06fd3f163458ca89f871a2c6394f2984963ca206bc0970d821ee4357804f01ad3f061cf8c6c9f7f0b4c72c4f9b8cce3e6a7dec24b0562003c008816306f208ba350c04f0d413eee7458ca49f7311947b14f5b82463d6a355c6ab19360f846544fb78d82025a7dacef118f53ece02780689f633a2c63c4faf9f5e09441298c549f5f31941278c869e573cac6524fad8d821ee4357806488c3118472c4fa985560acc3428fa89f5716ec56d4ee79dce082a7d4c2f905f639627d3c7750e06082a3d3c7c10f4e18127d2c6670be13e860278fa085c30ac41704edf9dbe01a27d1c4590a3214427d0c03100c13e7e63b8f9518a13e7602780629f37167c2fa4f998b763292794c25318ed3be60278f290eea1c0c104800d00063be2794c04f0d6e1b647944ed987d63b627cbcf230dbd1cfe39f8c2a9f2b077c7c7473f856231da371c1a900e21b8a396c72f0e7d1b8e170815d0e5a1dd43714f938f763e4636180969f1f199c33582388f673db40dd4127824e1eca08ec6190c22199c08e4f8b884213f42674c3b8cce19ac61d47238f821c8a7adc04f014206840dd81091e461bc2792c1c5032d30ee0f2823a982f06cc1764c0d98221a2c60a47d58cde1ec43e087be824f049c5ff81371769049e095812717711ece6068c3b02462f2a356c6ad0eb91dae3e787578f821daa367c7b50f651b2636480968573307c7708c0484c71d943bf87d284471f043ab418b8ce20bb201bc0370cce27aa08ec5a50b520ff42f840378cce19ac5758ecb006d043632285010d2100de08e8c1f1d9a04741318c1f1dc23014028818b18ce088c15c8c551dc61c0c3ba86d9006e1c9c39887d5014e02d45f88121021204340d786450d210ae6304861d0c3219cc3338217188a0a042bd89ff03e62ad2131c11d04c63b8476582b918091b3663d83e5190d062e333866b03150ae676586710cce)) (q (ReplayFast.packedGroup 6 0x3fe63348ff89ffb10541cd4ff998fa39a46184fcd8cd6067c1718c309ef312942a043958d7a403c1ca4f5f87b6199c2fa85831ebd0e5619d86bd045a2084038804f1f0a321c1f483951ef22f7439c87ad0d8a025c0cf8fcd1fd630dc8098c309fd719a473482e518f93f36116833b0d7a3e1464383e900e20e547bc804f10422f7439c87ad0d8a025c0ad819f06e63fac7e04bdd87d20cec334851708b2013c5ee82ef05ee3e8c7ab83409f4719a4333839e9ef33b2c7d74bdd87d240a21cac22d06761af47c28c8707d219a441085130a32145c22c8071009e2f741ca8f790b223e8c62a824d05ca025c0cf8c2c9ef3013c35e88210cd2145c22c85130a3208b419d8f851ef2321a7d1c33b0cd2199c3358f570b220e7c629802704753de61f48f5f95d20d021cac3e9067619a433386c10d8a1ee43d6874d0e72102419e834107420bbc1ca8f5697bb08b419d86bd1f0a321c1f486691042144c28c851708b2013c17b833d15d31cd43dc874d08191af6335822d10420fec35e82e318f11af6335822d10420fc480b822d10420fdc3358ffd15d208b441083ff190e1af4333866b15d716ec5754ae990420fdc116866b1ffa0f5c038822d10420ffc64386bd049a013c0ad80970d8a1eb439c86c10f721d3433482f7067a11647e685108e9f19ac57446bd845a19ac808822d10420ffc64383f707ae01c40278ff91dca319c62982e504a2408c7bc86a68d7700b417b83a500fe1af435d87ad0f761ce43a78fa2845b208433486670cd608b4050809d01463f041588bdd1f06403c7af902b1cd230dc61a8c2d00ba3cb47a58bff18820a4c2dd8a6ca0573e0c27d86670cd6324464e8ca718b601741498f4b14da16ec6594f8387e20fec6484bdd904208b4050809d01462f747e082b100be19a4333833b1f06144c8078feb1de20e6c61c83bd0a5e0da2807c05b01353e0e41083f71f052f763348be71cd22f727f5c33b0cd2186430886670cd63e142d68cb71cd230dc6208c2d0b76401265bcc9d196616ec65b4fc18cd23eb47348ee5185d3eb67728c6e9f0708b405180911042013c1f88fb5193a0bdc7728c6f03b21eec39b8feb067d076636e87070e86076265bc33b0c321844333866b201e316a650c39b082a32ca116c821045a0fdc368c6690cce3f72116cfad035220840278669045a0f5c28b851308b2146465b8fc1191e3cb42388c09194202b4095810b0da21ee43768f831f3632a41ef8c9d1cd2070461b4f839812092c7c18c589f8320841168cb70cd20f5c28985190a2e06a402f83e507b23e943558be919663cb42388f6d8da239a43dc8c41024e1bb40e04f4b8c32184433385f51d8616a265bc66907ae144c28c81a9009e0f841ed8c9d1cd214b461b8ca1026e01a47b681c0845b3eb412581a9104201c40278669012e1b0c36287bb0f5a1b7438387430daa08b465b81d9191e3cb41fd8c090a2e02b422c8471021604ac6504cb7845a3eb412580710352013c04b86c50f5a1b544108b9f1f4a2fa63348b9f0a2e11640278c9b17d211c4056810b025632da653cf4b18152fa664d8f2d18292e8e0d4807117d12e7e1fd83ff193508b67d6824b00e206a402780970d861eec36e87070e863f040ec80710352013c04b86c50f5a1ce436087b90d5e076c7bf8587194d076e027800500c90766158824b035201c42658fbd0b760df4117822d074200340e881db03b21a1c0ae817705a601ec72c8b9f17464096021808a9f833eb412580710352013c04b86c10f721d3441086691f8232a41ff90070a2632747e6c51908193f067d6824b00e206a402780970d8a1eb439c86c30f761c1c36e86c10f721d3435788210cd23ef47e08fa3067a0e841d284591f9a145c1ff808717d53f060278669204a3ed61f883ff19653e8e0278669067a3e8c2044fad8352208403886690cce19ac7d683f7073e009c7da823b0cd2199c1fb851307360dcc7bb83db082a31ba7dac66907ee199c1cf80270cd608ec33483f70cce0e7c1778373009e3ddc81487390f5a1b1404b8fc11e513eb64108fad1f6a1aac80dc05d1d853ed680d825303522084038804f0cd2025c36287ad0e721b547da8c3b18da31d46358f2d07f6300c28b80ad08b211c4085812b18e131d617b8c752053013c334902498eb30ec1f88c6f1e66161c63a4fb5a03620847728fb4a04f013c3348c571e5a0fec6008517015a1164238810b02563172812c51708b20cf280ec04f20393ed612980710352013c04b86c50f5a1ce43348c6d18a6408c6358f2d07f63ed46015023809e19a417b859106863ccc22c8c6f20430fc428b501b90423eb47ff4fb58a2e02b414984591ec53e7e36287ad0dfe1b043dc86af18ee30ec63282d71f5e013c333866b1f3e073c7d0823b0412046c00f80230526044c60a4f8385263be2624c33b18da3e0c6244fad87fe3e925f4c0ad05263d8a410cbe91f6a208480d8fed1f5940762c88ee69fdb3fb403881a920393fb604e80a31fd9407e2f08aeaa03b199c3348e8b197e325c1f4824d009e025c36087b90d8a1eb439c874d202a32bc80e8f7f0b0e32ea80ec6690cce0bbc1ce83a10815406e7da8bad9dca31ca410cbe91f6a32fc30c86110cce19ac6528bad0142028c61e8caf05ca32047728c730b760ac4410809b07de325c2d18cbb0b0e2b9a80ccc61197e) (ReplayFast.packedGroup 6 0x3f842968f6505261794552452d80be19a46598f6d17d10be633483d70a26199c3558ffd192106f633483d70a26199c19d83e919421aaa09bc6690cce04dc76c8cbf07d20f947dd8fe2826f0f5c7d24127835204ac038804f05f21a147d28faf012e1b143d687390daa1af45ee902705f204ac34281a900e2013c7d28faf012e1b143d687390daa1af45ee86c10f721bb435786690a26146428b845909f6017c5d18ca71cd214b409b8f2d17fe049c0e04137986a324c09b81bd1f4205dc0bd8c471e922f8a35ec6690a2e11640278bed17d11a1611686690c3218441f883fb07fe3ed47c18c5b0b5a1af217cc2f90d091af62c88b7685f304ac17c8faf0d7a3f8c1f78ae9995e1a2c65946bd8c32184419d85ad0d7a31843458c648d7b06a4038804f012e1b143d686ff045a19a4333866b0d7a164456c82b105b21a2c6398f3904211af60d48071009e025c36187bb0e0e1b7411686690cce19ac65f8baf19663e7c1f68fc50562074c56d816102c608ac2de8689016202bc7df42f9835204ac038804f07f20fcc1fe8c9d18b6324417b824f012e1b143d68739067e076e2c58cb082571af40ed8c5505f201c402786691f9e145c2898fa508b214647d7812b15d2304a7e7c22d00e20fec1ff83f718f2321c63d859105ee3ccc64487371f7b1eec3a141db83b61af61eb83db07be0f647d28ed683b70be435e8fa51f5e076c7d1c05d0135076e334851708b23e9403881a9009e025c36287ad0e72304c36187bb0e861b043dc874d0d5e144c28c8667193610241d081db0736323a0edc22d00e2076c7e38ee518d5304e0278bec8d7b06a417c822d00e2013c1fd83ff07ee3ebc04b86c30f761d0c35e8c5718b2319417b8fce8d7b01c40d4804f012e1b0c3dd87430d821ee4357861107fe18641fd85ad07ee026411686bd191e304c0ed837a8d7b01c40d4804f012e1b143d687390d861eec36e86c10f721abc11686690cd61af4158816315b2029c0078001015a164419e80632012305235ec0710352013c04b900b1f3d0be61168071009e19a433386bd05f23cac7d18c8118f206ac7458c7b1f4a3ebc64380970d821b0c3dc87bb0d5e1d0c0ed8c889e5719a433383dd07b23caa7d1c2f90d0b3e947d780710352013c3428096989f0a3410846858d861eec36e86c10f721abc0d4822d00e2013c3428bad8562058c00080648d0b3e7c3458bac85f7013c04b86c10f721abc03280031dcd0be635e822d00e2013c334866707ae313c6408ba718f206ac74583fd18f63ebc64380970d861eec36e87431912003c17c82fb02c6057c1668ee518ce0acc3424c899f8e1cfa627c3d70d7a08b4038804f035232247d78097189e3f8a042c6c30f761c1c36e81a900e23b5c7cf8fbd0109313e33386691d161b0c3dd87431f46021434581a907ae08b40388c4e810b1b0c3dd87430dba06a41eb822d00e23b5c7cf837b05620e841d183a502c232345f58177008a0212627cc4f194a3f1c6394fa38d821ee435781da991306a41eb80710cce19ac1fc83fd191e315c12780970d861eec36e87070e86304c1bd8fbd046e31aa609c3a107460e946448f4517c51af6038804f06760f6c35e8f851f5e304c64081ab012e1b0436287b90f5a1d3439c840d0a022fb2609c33b0d7a3e147d783db00e2013c33486670352025c7ee86c50f5a1ce436187bb0e860cec1ed822d00e2304c7bf8fa31eae16447e7cfc718913e8e36287ad0e720f6c6098f7f1977319462ec58b1981304e17b8fca97db0cec19e834105de0bdc7d18f5719511af61ed8071009e1af46408c5503562fb46438faf0b22025c36086c50f721eb43a68739081a14041a04bed87b601c402783f918f62fb4799858b19092fb639c87ad0d8a025c124873f9dca319a35ec3db0676100c038804f0352304c7d78401012e1b0436186c50f721eec3d686af0dba1ce462e84590e7e1af47e7811b027a018c002802f1efe2fec2c88bec8d7b026411686bc8e7f01c40d4804f012e1b0c3dd86dd045a0554333866b0e7e3fbc627823b08ca073480e8c0098bb1b143d687390d861eec36e86c10f721d3435781a907b608b4038804f0cd2199c19e834105de0014007839d00c6058c0af83a102360ac40bb84091f3e14640db8591039630b2609c1a901320f6c038804f0cce19ac6098cbb08b23f5404b824b049e3184629846508b608ec6008c5d0046051408a4fd59976116460983f907b60cec201805f0d861b143dd87ad0dba1ce41ca8f7f10423f3c0a2836e9f9f026408b4cbb87f206a41ed8071009e199c3358cbb012e092c127823718a532ee02786c30d8a1eec3d686dd0e720e5419e4c1383520f6c038804f1826025c125824f18933b946294c1387f202641ed822d009e1b0c36287bb0f5a1b7439c8395067a3dfc22c86bd104320842c58c6108ca3002410ccbb08ca304a35ec119035201c4333866b0046029c059823b02c6057c1588fd4872b06a41168071001e0bdc0b182b1189108b6410822d072a02840518ecb1ff10e561ca86bd201d3b7e0568fce872b3b2c80b85df072a08b4334866718f23b7c74586cca02f1af41168fa5190d404e252847e9dbf3ebc76f412b98f23cb42388c0518fe02b40d3812b2023025c790810a9dbf0e5441086690d7a145c1168071009e31e47968471180a31fc0d3812b1dbd))) (q (q (ReplayFast.packedGroup 6 0x3b840ba8c09014e076e1498fb8815f401c40f81db187631bc057900f006630747708c030cd219ac0ba80b517de047c0178037009e0fe41ff83fd0d4e31cc3a1883d86f2018e2328063067a1ace78286ae8d0b00cc33486670cd6307c3428c6683b7199c2f8881f00660fe41ff83fd0d661d0c35382f9049e076a40fc0a31f59076e03a83d70066013c04b86c50f5a1ce41168c250162076c7708f3118151d0e01986690cce19ac610868518d51ace01986690cce19ac60d868518a51a9e01986690cce19ac6118c6d0d0b3cbc0ba422d806600dc1ba822c85f306b40d88c111dc2309a116c075009e3c1a093c04f00ea1a9c79940339d96049c116803301461d0c35986690c32184433382f900b6405440f8c87013631ec1f786850b7632142d1858716e9207e116803301461d0c35982f9202a049c33486670cd60ac456d900f07e23e64116803301461d0c35982f90cd619a480783ef0c12186430886710ce6085c2bd8cc10b46198456b8ad90b5e2b7a17cc127045a00cc04e80a30e861acc334866705f22f846438ef118f616ec41f87350e7f0fbc04d473598aa321c33486190c22199c2d68c790b222dd217cc0330cd619a411681270562207c05187430d66026c33586690cce2b6c30c861107de16b456c85e10e6a3192093c03301461d0c0508fc10e7e3fc40198c490142028c7e087431ffe08b409382f91f463f8a093c22d0066028c3a186b30c3218441f785ad024d1ace33486670cd631f46598fad05621a2c56d8caf0b7632741fb86b28e87401c01980a3014208b430486690c3a1844338866b18fa30e47d682b10e86085c62582810cc232c45038adf04f20a6c32d8bf7116e0524655474398fa19a43358c5b0e6b0a3453246d19ed23192366c2b105262992093c6690cce2dec2f08b768067049c02d80330d7b0f5c04d46b38da23272057c3d707b60f7c1ec8ed71f361b446474033806602bc0d48fcd05ca3fac03440af8cd60b8c0578033024e30ec02d822d0136035e7c180d7072a1a1434586ba8d0b31f41f78c78872b035c65983ef193506f663783ef18d5035e1f983fd192102be33582e3024e403c0198127187601c402780af0162303404b80d718fa0fc464040d78d861eec3a180330162049c61d822d00e21a1435983f107ee3ed40ab8c9c81630ffc1f98cae815f00cc0938c3b045a01c402781bd181a025c36187bb0e8602bc6338c7d190e40540ab8c7a815f01c402780970d861eec38386dd006608b433486670cd60e541588adb01ae058c0b0868b0d12323400680b1015e2ebc6598e6504563f1416985bd1cb106f603886690cce19ac1fc83f3193a31f45d581bd18dd1aee33486670cd6325c6398cbf1d160ac47d58ca48d6708b40388cbf18e63fb40ab8ca48a5b013c33485170a26116428c8f5e8067049c807866b05c600ca0abc2f71f8d0216334866b15aa1404567403382ae00cc0d4806907f631e2019c157024e30ec0198c0d045a01c402786690cce19ac04b86c30f761d0c0428ba718ce31e46438e8b07f631ec64085bb0a5a3222042c127187600cc6068071009e025c0ab822d0cd219ac042868b08e20ac456e447198e60fec63541578066049c61d822d00e2013c33486670cd611c40d48fcd00d2319c64383f718f60bdc2dd8c8915b61d140ab87ad0d7625743598be1031e3c345f84471824e30ec0198c0d045a01c4027809708e21b0c3dd87430d7a320464383f718f60bdc64446bd824e30ec0198c0d00e2013c04b86c30f761b7436087b90d5e11c41168bad0d0b30ec63983f70d8a1eb439c8c3b1f3e31d46364471806601c42388c870d42161c642447180e2013c04b86c30f761b7436087b90d5e100c19d84fb080208b43348667072a0ac406b816102c61a2c6468177014e000405582ff00c62fec1ce811b00920c9407d43958d163e7a019c127187608b4038804f0cd2199c33583ff07f20ff4034803318f22ea46358c97191e06f6158824b15b6025c2de86890d861eec36e870702c2058c00680b1015e3efc1154069835206ac640403387fe049c61d8071009e06f404b847100e2013c0de809707f20ffc0938c3b00b608b41ca86850066092c63d82f700d21ee439a86db0e820cf41bf845908ca116c1148c0518fe058c0a280a7022901a602786af0e9a01a4032840d023604c4016851917e22f840c781ca8067049c61d8071009e06f404b83f90806199c6339003006617ba1cac4030cea19c40d9851f0a7a0e52019cc3b009e160c79987350f721abc0348065026a04a409d8131005600b40198685180631c45f78bdf18d2063c2268e70837b199c1fc8c8b03791a16618824b185d11c6640824b18e50e5633486670cd62b545b4822905b6319a0dec6c50f5a1ce436187bb0dba3ccc7bf839518f5049e33582e3024d04ae1248ee2824f08b43348667024e04ac1eb8fa50d9a11c47d8412b8256049c63e822d00e2013c33481bd19023fe41f8819f1f4a145c7d7847108b2025c63c86c51e5a1eb460286d51dbd06f6093822d035606f47d284711f4631e2296cfa915b511c66438c5505f319a430c8611067616442d6883d013506f6095812718fa3154038804f07da0fbc1f98c7b18f23ebc09bcc8705ee16447a04127825608b433486670352049c1eb81370a2e144c7d28519037a0be47458f2d08e2) (ReplayFast.packedGroup 6 0x6f406b8c8118c232fc61e8caf0d76014c0528f9303b1035e33486670992035c3688c31190e147c2dd8b688da319a433582b10d162b5428f8c408d57100420186ab0d833f2c63d46ab8d56320465f82b10b764062355c6110c3216b426480d70d561cd42dd8c868d5719a433582b10d1632ec56c46a7806619a430c86110cce19ac5de8bc1178a2f5415885bb15b62f3c79685ad200a2f0a342c143022f016408b452d993a029461b44c798fa0294618447180662ee40528bc8872b06f40198669177e31b4629805305b631dc1f283951fce3cb428b8c6b08b20bdc2fa83430e7a1dd410e87031eba310a1cacc5318ce18643088fe709f63cb423885ad0bea0a3455e42db80b2026c30c86110cce0ff42d485ee837b06f4125824918a906f63a68c66824f04742f7411f87fe3e12019cecb006502be3688c1480c7131c72c4033806600dc02786690cce19ac03180af183e0ae464381751f1a009405a8bf1023e049c039824d0b7631ec1cf83d707da0fdc56b8c81035e3c4a093c685015f02bc80780af006619a4333866b037a049c745839f184200940ba412780c602bc1ca8126837b018c7d780af0066013c33486670cd60b6c28b8459037a0dcc1cf8027004a0bbc7668c2b18363d4c1f483430e7a1dd4381823b0066013c79b8c1c837b02bc33482db0a2e1164289833b00c63ebc308861b037a3b8480941bd86761aac019804f1856306c61181bd0b220bdc7ca834318321cf40e78fa685b7018c05782db072b19a4335852c837b00cc7e440af806600dc3348667015e1a9c61d86c1072a06f42dd8739191e0fbc64e46c18132018c61d86c10cd219ac0ba8023042a1864308833b0b451b060198037184a30ac80a8f868d4f02bc36086a68e733a2c80a8c908d8300cc01b86690cce19ac1f88fb507ee309464e81750b76008c11d8c6e8d4f018c05786a7202a2ba2353c03305f2018c7d780370cd2199c33581271dc205d401180a7016a08ec35380a1013a3f6c39c85bb186e3c3c5f24127806600dc6158ee51f0d02be04c80630cd2186430886670cd602bc3a186c1024e05d40118215103e3a2c2d1481f88060d3420046c1806602bc3a182f900c63ebc3604743813200cc01b8b9f1d860fdc3a185bb191d1b0605183d7009e19a4333866b024e3b840ba8023014e02d411d86a706e63a2c7bb8c57180e2fcc0398293023e3c7a353c3d7006600dc02786a700e6025c36287ad0daa207c2dd8c5918121b045fa481f809e30545fd86c118c91a9e1eb804f00be1a9c6298c0300ea0a4c04b8f211ee1049e01980370cd2199c3358c2118563a2c11b8f86815f184403180af024e0264334866b02ea008c30c833b0b460852093c66b0cce19a40ba8023047602d40538ee1006600dc40f83f7024e06b460a8c090da316ec60141279e52028c1eb8033006e013c09385f500e6025c36287ad0daa1b440278591182a2fec360c2931edd049e05183d7009e049c6548c590d4e30243608bf4903f0cec33586670cd205d4011823b1e520094051840307ae00cc02782f908020e741d08fe700e63c1a39ccc411e1e2faa360c07303a60a4c08f8f1c8beb31dc2c88c52815f00cc61580371dca3e1c1fb80ae85b700cc61580af8d16309a031c0330cd219ac8038ad7015e307c0ba801d013600cc15c8c1f0cd219ac0ba80b517e2047c7c6804f07ae0fe41ff83fd18f6320463c82f700c502be33385f1015e401c56b80330cd21844335861b07ae0fe41ff83fd05f21b042fa8c2501623274770817500ea302c24180a708ca2b3c16d87388d8300cc1ff82f907fa0f5c8038ad7009e1d0c039824b012e1b043dc86af12b917d601983ff05f20ff41fc83d7015e401c56b86690c2219ac30d85f50d4e308c652807304963b840ba8c090906029c2328acf0e730b647b145f58bea30ec01983ff05f20f5c04c900715ae013c334866b0e723b840ba8023014e02d410a85831e66049c39d824b0f3a31cc6018bef0dae11947e847398bea30ec01983ff05f20f5c8038ad70cce30741258c8b024d17d601983ff05f20fe41eb900715ae19a433585f518b21a9c6118ca5049e01cc40f45f580660ffc17c83d70cd2199c33585f51dc205d4011823b0e72092c3a6c24f18a51ce617b8075200e2b5c0278127012e1b143d6873910420cf22fac03307fe0be41eb900715ae306c12781270b1630a2057d00715ae00cc334866b015e307c0ba801d013600cc15c8c1f0cd219ac0ba80b517e2047c7c68037009e0f5c1fc83ff07fa31ec640883d18f102be8038ad7006619a4335883f015e3094296c175045b007404d40afa00e2b5c41f900f0cce19a48038ad7107e3e14745805d045a17d42c180af049601cc019804f1e960be479580970d821ee43a6852d05f63162296d00715ae00cc01b8375081508b6333900715ae20fc2fa8583015e092c0398033009e19a41ed852d05f2025c11686c10d8a1ee43d6874d0e7240342058fd919492b5e01980a1013a028c61c8be71e1e309241fc03307fe0be41fe83f907ae02bc1258073200e013c334866b012e1b0436287b90f5a1abc36a895d107e30940588ee102ea302c05380b508ca3f445fb495d8066013c334866b18423b840ba8c07016a2fcc0178fd2907f00cc02786690cd608b46118ca51dc205d460480a7016a11947e88bf4903f)) (q (ReplayFast.packedGroup 6 0xafa265c66909c5131e1b9802a88e318dc740439580b638f21bcc03317a90d4e0198bca85f300cc5e442e180662f1216dc03317850ae60198bbc855b00cc5e940618f66018209ec059027a3bf2152c55f00510a0638a81db8f461c2a0dec4ab0ca2197a09bc07103520ac412781d3052608bc38387bb026d062e29781ca824f01741a9411f8a26145421684e0823b0a4477c408580662ed41488bbc80573b2c01540698e5e1d1a01bc7b90db500ae0158ee102aa00cc334866b00d200dc10b821b17822ed45dd8085035a0a3c77f81750312029c38c8bb2810b01a461d802b00662f145df80850b762f52055c025067102160198bb9034601d461d805b0cd219ac0ed9007054a160c10a8079804605d2034c02b02aa00cc30486690c3a19ac0c58f0f1dfe05d40c480231f1e06f403482b9178231545f08bf118ce087437e8283188a0a4414040698c1219c47708155006e3c3c334866b02ea008c7c786111dfe062415686610c320874339857b00f2187414180a7003a026c093811d010a047c734840f1fb602ac034822718a22fec140c27912e5047e33a867307a2047a042c079050230245fa81210109047e034811e855b00cc33a86690ce62ef45e28bb517662efc14985bb038a04845ea88a7200e0dd41e888a0810b06b430c86110b4a042436b879d0e0202146328ee318ed049e3338126850301440298c0080570a04015803304362eda140c281005600cc10d8bc0850300ac14082ad04360ac401986670cd62f145758bd4850300ac019828104362f12140c02b03160ab410d8280855f009c19c428185620abc30e8609042e0a040198bbb0cd219ac8078f1707fe2ecc5e78279140d0abe0199007179219d433486730cd62ec41e883a5158e2f3c1ff900e855b00ac61d803304362efa153c34f08fd0a960198bbf08e22f245e1824b07b2015417b8f4084573c0c11741db87fa3e6a0ecc6471cb10216333866b010a0b6480f874e810b021455e4161899639620adc053189d025e3638096826f1cac170411f99662fac66083a51d0d02be25f8540815719a4333866b14da29941ba8a5e80d301a4042c5e11eb101a6334866715462aec1ba8a7880c70fc404d402b9dca186430886670cd600ac0318fc90352069c0348c7b18aa319c6438c051e5a16ec2d68c790e6a16440ad8ae680c7021460f81ad05f2018c5fe40858352069c0348c0500c73cb408f402b837a3c6405580631f92021409b802b18f631546438c050b760a4405681d300a60cec3348667154a3f7c1fd851708b2043c36b879d0e0208442c48c84805706f433486670cd60ac40158c59181232a402981d3015a0a4c536868b0bc2329410883fb0a2e1c0c22c87750db2043a015c1bd067600ac03cc28d03b100ae15886690cce19ac4078a6514da0ddc26480af0b760de40568c65197e2e7c0e9851708b22e8c08786d70daa1e743d686a30e121b7c009822b02ba00ac03c817701062faa09bc08500c6184405586190cce16b409b8c7b18aa31e46438c050b2216ec7b041378c22018c30c85ad010a3f24055866b056204dc62c8c0919523d5c1498a6a826f02140318fc901560ac409b86110c3216b40b081d9851e30020b0c6670cd60a4c6038c15015e401209bc6110c3216b4333866b14da29ac2dd8c6518ba326a042c0631f9202ac6338c6d18a6300c63b8293010a3f0c0198bbf00ae3b0a042cc77174a19a430c86110cce19ac63585ad0bea29ac5518abb055e0a9c26586871ff5018e0558033010a307c6118bb7183a015c0a18c1b17fa0a4c01b85bd174219a4308866b0c36047c6108483184e11945318a910d120a941568062810b02ac09b8085016301740a140858c2206f478c86690c36047c2418161010a31ec62a8c791902301423284c905222a42042c61b0c22047c2418f85200e19ac15880b1010a3f940ec8c59191e3294149846514c50216334866b14ca2b3c04281c9116e041c1468c0083b3186c30884830cea19cc333866b1fca13246308c97052629b4531837508be297c65a8365079502c630d861109060f5c79d86750ce214f40428fe5016202b462c8c8f194a14b40ed40858cd219ac532808518c20a4c60840b187ae19ac2648fe518c230f405880ad0526029453380970d861b143dd87ad0dba1b540ae81b70211058601986690cd62ef45da8bc1179e1b3209bc033177e319c6368c531806015c149813702870ff404d4137980619a4308861b023e31ac2418c7308ca132454840ab85b63f2405580d780b2026a055c2db072a1a9c055868506961a9c342814300b206f430c86110cd616b4355850d1ce605dc08980a701ae31ec62c8ca91fee0ac464c8a6a81af184430c85ad0cce035c62a8c8719322e6206bc6670cd60ac43718aeb051a3192055c39505b60f5c0de8f1901ae3cb41f88f3b015631ec62c8c8f0a5a32a404b86c50f5a1bfc7fb8f7481570b6c78c83950d4e035c7968f3b07e213ec1eb81bd0156315463c84c7026d02ae79d83d7020a19a4333866b056207640558adb0b76310405280970d861eec36e8fe902c1076665b8ca681570ac430886190b5a3cec1eb86670cd602ac2dd81d915ce1eec3618097014a30b42c88c3481570f5c02c8c41014a025c36187bb0dba3b740ae80a701562fec09f811281af1aac19d83ef0d8219c433a853d07ae) (q (ReplayFast.packedGroup 6 0x312e321868e9893077c11947cb8f961eba621c05918852b7e2168ade988f151c2b9476b8ed6133a622c5bd0bb20e5a621c05d08f91efe1ed87bf068131060168c3d874a01fa61dc59f042930e60d380ad02b930de37b869a986b3a2c2408c318bb2173a617c0c102e9198633086b0985b01448084c2b809600a2614c3e90b0e0cfa613c0bb023130962e08c2385ae088415f4c218bf21a3260fc2ed03221a0a60ec3a30a45306e723868c983313042e94c178a022ffc6088c1585ae305a5efc1c909da2f7a609c0630a8130462438ebc981b06cc2924c0b851e36aa604c5450add301e20d848708852ffe20d8bfe980b121c280810d18071494600c6f70fa52ffe243810d08862ff63ac87d097f7039c1414bf7863600a25fac0ef05052fce276844e97e310b426e4103816a05b207ec103002e03f25f7c3270af11b96372877897db0cac2bc4beb889e2fa630f857897cf109c7644be5884e113a5f1c4151d492f8634b868297bf1504031853a97bb113c30a8ea68f2f15b438c879697ab1b7434d4bd38ca23a9a5e7c4ff0a492f2e273842708a12f260e486990a812f1611187850ada17fc2204bc3884e11525e0c26505092efe1328282977b0cac5ddc42508a52ee61958456976f08041434bb58d3214da5d9c4fb0d192ec60368152975f19cc36a85c2975b10942284bab8962113a5d4c3310afd2e9e34c8ba58c6e1a0a5d1c5530a592e8634c81c705d92e7e16b82c097331ee404d4b7589d20e2c26d4aeb89d62b7a574c5550af12b9e3bc852295bf05a426e4add86563a4256dc0b502dd134627f84d095b312b456bc06d06e12b563b68acf8eb2110a563c6eb0cdd2a8e079845494d7155c2aa802894cb1b1c3434a63884e136a503c0e908a1257625885368fab1f5432e48b784ca0afa15dc25b057520fe03a8073103d20f63678796904313f47c587570ef2305c292481f8a8e170a407c6990d051f3620e84d28f930af417147c780a61cf479f8eed1e860024105470b80ea0f9438547c589d213823e1c2f70f830cfc3dfc6b300c90f8e028846507c63a1408747bd8ab214b23ddc4f103391ee6287842d09b51ed605d816c89af135c72247b38ab217c23d6c5870bd51eae14781088a7f12fc29cc53f0cf614e23d4c0c104ca05b23d2c0b5031205b20b8c16d02e2030c26d459b80e2014c12781a91ddd0a962b082a48b2b009405b80b9024e16542cd86248f470f0c3cd422b80e6092c158822a8f430d3c4694787833e1e1a140c28104811e7e1fd81268f3b078c13e479b85d61a0a3ccc5d90ba11e4e2a9857880c3027401680608d7f0ac40d4815c80fb1afc03e479185ce1a0a3c7c0fb020602dc744478d893e10947644789816604623c3c02d02f6186a3bfc76505691df6008833e8eeb0ffc2f947738ab216a2380c2910c223bec107429d87e21452095c29d02551a9635287008ee30a4430847678de613323b2c7210d0d1d8e06f81f900511d761f78126853b1c04352829c8ea71764341474f9cf615ca3a6c023017a0a0c10346bf8d7e1a8c0dd474b878a021a3a4c1311f391d1e18183010c491d0e7ce8ef70c210ba617486828e831a6c39cc6f70a451cd610787319e7a0cfa397cf6b00c91cae0298ee68e53012473a469d80aa1a720abc07502ad0f8e1f18f308e4f017439f471f8c6239aa032c04f00c9019e02780668ae318ac2b845738c5615ca0aec07102b90826029820882bf01c40af416380e2058a19fc055067d01f6037807c86fb01d41be433d80aa0cf21a1c05506850d0602a8340841b014c106421180a60842105c0530415083e029820e821f0144087410b80a2042a084c05102110dee03a837a80ff01bc03f427d8c5e09f2223c62d088d11163168444888718b4221422f80e608ba1bfc07506fd110631684408aeb18ac2ba456d8c5615b22b7c62b0add06f631881bc8e3b1ed43d4471b8f6a1d8a38cc7b50f0d1a263e086888dcb1f0437247178f5a1e32387c7ad0ecd1c363d6871a8e171ee47db465f8f72197a383c7b90f351c0e3dc874083bb1cc40ee46ff8e621c9a37ec7310e2d1be6398870c8dd71cc437546f78efe1df2379c77f0ee11ba63bf87648dbb1dfc3ae46db8efe1d2a36bc77f0dd11b563d187988da31e8c3a446cd8f461e22332c7cd0cc91b1e3e687928d8b1cbc3d046c38e5e1e42360c72f0ea51aee3ba879e8d571dd43c746a98eea1c7a16ac79d05a91a9e3ce87728d4b1e7438e46a38f3a1bca330c7bb0cc11a7e3dd86f88cdf1f24337469b8f8e19ba344c7bf0cdd1a1e3de866e8ce71f1433746718f8619ba302c7ab0c0919963d2860485ab1ca416a42558e1e09520eec6f703b9004e35480128cc71a9400946618d3e004a32fc69b0025186e0508061809e0182095c0530255184605680511e2118263278ec68beb194433145d58c6219922e9c6311ced15ee319857a850b18dc14245cf8cce173a10ac05b04290b0633582c088a318d422844dd8cd213722e8c6670ba5137e33484de89c319a427044db8cd2136a089c0590225046602c8118822b016408a45798c6615e22c0c6330b0115f6319857c8aff18cc2bf44578c6a115a229c63508a5113e31a844e88ab18d422a45cd8cce17422dec6670ba914b633385cc850718dc14142878c6e0a1a271c6310cc10b1e33582c6858719ac16142bf8cd6) (ReplayFast.packedGroup 6 0x2cfa7d8c6290c5a28a27d7c29715553eb65c58fab852e2aba724c58b1c913ea62428eac9f4f0b24168893a9f4b1a243d88e709f4324841668a0a907b20f47424f9f8f6219727cec62b175d3e6e36e8c069f330a5c5454f95852e24c27c9c48d11952ebe2a38bae9f1f124c2438a369f1b124c24a889c8ec707fc3b1422b835208aa3a6c0b30e9931460298c508f7f028c3df43e3835e0f8a3d6c3e90f5916561fe85949e7b18fc79e4ec1859a3b0276cc1ab1db138462748e1098e7106c63947ab835a1eaa0abc3e102ad3e1e2768baa9edf13ac7b74f5d89ce3d72781cc7d1e052b7e2758ade8e3f1a5438f4f838cce00843348099073e00aa5d1c5d71745129e34a84a69eff3dd40434f7787360e6421382ff08a93dd600c82349ee3164434e4f6f82d2137a7b6c1691ed313747b2c62305893d8616b8eba9ebf071c73a4f5d82d23cb2368c6730da20eb27acce51048931d60688c749eaf127c2274bdd896e2f7277ac4ad08f9311631085a88e93154c2eb857a821331142e740a9852204a4054802f0e920424049808d041e3bd47ce4749805e1b647418eed0d6a083c04787489ea7099416047c1822e1e240a9469d8f821a7276bc1d31dad3d2e1898c469e7b122420d846c9e770b4416989829e7313b42284ccf8266333a79bc8fd118e0c4c46b4f318a421032797c1cf049e0822796c42709b93cae31287471e5315740144e498c7639243464f2189261f5278ec1e504693c661fb84d90a253c4e2ec855f071214b26c1c5a30ca60462669ccd30252360a41ac48b091e12445984827906a209c2468824906b124c24488349dc716447714f1189ee0672787c4f308a93c3620e8440986f30dc295407d813e01f2781c05900ba11f404c8bcb0a253c060d7846502153bfe2bc8ef98c3e1152750c05d00b2187c30984829bab074c39541d79a3e0e9c66541d583ae07543324d2f8cca1eba68dc61f0c2611fa2d5c5450ad9169e2d586130b4d33460168f12983718ec3464837871614b21bdc2f706f51f960f985748f83004400187c08fc706cc0a545298a521a5c77c84e30c9e38bc3f184c10fc920a6187836a8d3f016402b8cd08a531a5c77c85290806017402b84ab096e0dac1878ef9090a016427186390c9e38bc68d8c1b0d3e20a42c581291ba920a640a8829106e106c0838ea08d3f016402b8ce11a5e0a4434f4d1b80ba016402b8d1b0252371277cc52908063be277ec41b08813be602e805706dd386e04c805d00b2145470d85129def017402c842508fd38be04c86510a2938b602e805900ae34ac670845f1a3514a629485d29c3710b423f4e19825a335a668c73919a204bc6c0c125199d334602c873900ae211e66b812119a11ce609a813102523602087c2111df6043a34fc58b102914a629480990956145425b848500b2015c3f18739102a211c41488371942106c0d9869e9837016c02c805719fe04a46d647e38132017402d85830be61f763ee8e191c26161c70d47dd8fba38b42c48e2e8fbb162c2c88e368a53130429447b398361dda39cc09900ba016c32785a90f6616aa294c48501321f8c3ed8697193a185c32887df0a2a14a416b8ebb0e721f4a294c7e300b6016465382d90fba0b0417681550366072c29481690ef21f843ab8f8a9ddf13ac0b481968d3f14a434f8e9a9d4311ac75084409dcf1c743bd469f8ebe1dda2d9c41b0b663a8474d45b381a2301a0fbc1cf0e6e1cf434f8eed0d5607dc10682970b65172e2e485cb0b450476094811c8d3b1a741054ee5839e3b8e128820a8e5f1cbc3a84ee1803600840138e4108a53b7e2f685590b453b760d18f009db313240b14ed784920842765c049067211341b747b989d20e0c3dc46c58d8a17aa19bc337008e15fa763c4a50a6e310c7254ec38ce61b542df4ebd90e201ec43048ad915a16bc4554ea58cd61a0a742c63d0cb91d761b6875d06e13a0625b8ec89cef151c2b64e7589e214f2739c5bf1dd61a32738c63b0cb939ae2ff843d0ae536e61698db89cd31a04732c1991c7b065c02080869c230e2c1e94dbf8aa215e26ddc6db0f1536e603d8db18ce61b441d84dab89fe13326adc31d065e00a2055c017015535563278c9c99831a5c25d8ea6997f0b4c3444cbb8eaa1d7c2354cb783920bb265acdbb051a36c2659c64b0a92396264bc62d04be325a658c1910f3532be0638442995713047534ca99952356c1d18d5499530e941d38dbe994f36e41488e10994b1a5c1764ca1820e367c09a8ce0993b1a5c2714c9b986e14925e9c4bd1d4d129e2538bd2993310542a04c9785b21dfa649c3130ad932463028c8f8dba1102646c3751c75322e25c8450991301b4256834f06d9321e0368150990b0b34640c1590cde1bfc7c44c7f818e066a63ec4ed093a2eb263dc5470add31e624a8c77883a110a63ac41b0916110a639c64d020e122c067846b1d42110a638c4fb099d31be33986cd0ad931b636a85c08f870f843e14a6594ca1702635cf4d0d1d1dfe165877e827b19ec09e4c6983922ec2354c6a90d6d04f609e82ec98cf13fc2674c65838a0bb2356c6ad08852b3e567867098c32f5422047d58c521f5262ec651095e3ab23bfc2270efd316e31281e90589316671d848d09fa1d5c62bc7790a493156297851498a713a45f84c51849e06c47a140eb81d60a1a627c2bd02d9))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c5c444af875e12bc3e6c4eb1eda41b47ba44af875e0dcc25787678c5e27ac1678b3b1faa2dea257ce8b0c5e0dcc5968b6913ae107416787670ce21a1c5a887590ed21f340aa8aa31f562e2c328847b090a12bc22180d111e92a8e30f862306123a3c1ce85db0afd1e06335802904d63caa1d7caa31eba4314273842709ba05543178373075e0c9484f43af95463d74273842709ba3bcc1d790c502aa115422780c7090a2e744b68e81094212ec3758b5f12061e04857c5011d893a065ce896d097606040db8902875f43140aa84e7084e18bc1b98b8b1d020eba779caa31eba139c21384dd02aa0dcc7798325218a18bc84fc69b0db61b5c58789eb213e25b2779c44f053612e4481414982920bb2551c3731d1642dc551839d06123bcc3178b6913ae2e2c16790d495470c9427990b71546431c8698455215e3a045be50df836e326a857c0c706e63a0431789ed172a0b3c0f986710d0e3a743b490af04f9434e1b9861521a62df466090dd954a0a5447650d3884a185420c862f21a60b3c4f689c3198213fc6d589931102436e3b6871b1d35431e85b8e8b0c5e0dcc5b489d717160b3c86a90b71716185466090c695472a8c19882ff07392a8e745837317122a8c1ce83091de72dec31789eb173a0b3c77990d308422d7a551cb8915462dea86bc4251de52a8e27990d708aa113c06390db059e2a8a86dc4b713d92a8e31786870ed219c474e85db06e636ac301827d03da2a8c5d450d98e361db286bc5db17d143567798b510ecf108434d85050ecd434e34d86f31b5542de14b8ac09fdb176c1988fed154615e27f6c3310bb63fb430f8623085210ac2bf8e8f073e0fb40b790b721a307ec7204aa389e60cc422a85db1fda18842ab830b216a0e7c05a83ed154605ba867c18902dd43360898482a19713fc7a850c991020a644c950c7955e0a5447a50c585a20b3c48843ab8d361b5c36d81810a420eaa1d7cb0512c60ebc4eb50a5859e07cc852500d89fe4032779c4a11de5430e2808c8ea1833a7485fc60104f942f61678914a17713fc84350b98a0a13fc5aa47978a8e411c2d78796a16f13cc040833307a92a8e2798aa300520bfc1ea818d08a942d611a82c491570a6c45550b385a20b3c48750b18c2e0b02857c6031b5542b672a865ca157180c84e50a982aa429e16b82c2969b14145a650a58ce2427674e871904fa42742b9509f85a6427a851c55703f615ea850c6530c490ebe34d807b0dae1b6c1d7509f80f60ebe1d78185213b0c3c0638454a137411c5c3509989ce109c025804708a93f6e7ed8eb4a12f10844d745bf8b7e3bac60d5095891a425241ed0470b5e20f2647d0471dd6421a3c5cc8f0f15425627e8e3b0eda1c6c38e9093851611aa813d0270cb94246167869a912b0a6444a508f859e396a846c5671cb1422e1898c609cc319ac73050898d36396436e82730885421e2f086430d19421620e8c60a1070a5c4c74c2386262f123b7c41d0a8e18ec3168fc509fe1db43b786f30e3a1b543e98257103e308c75a507b859e41ea7f0c62d1f8a3f8472d50819cd6396282ac2cf20a941fe036836ea0fb0554161507b83e640a283cc6070c16168a83bc5a704360daa83ac221103d41ce355873ca0e3180c13e503da07a1e2a837c5010d19192e12c864b0cc929162498a44a0db0e0c7b6823520d7007c04d50698c423a3a833c41b0a02301c832c7550ebe418e147846aa08318b4337869b0dfa1b7422184470c060c3c820827c98c318b4630505f8c5a417c34d504ba0962b0a830c2971569417e36e8c74a0bb194c1a7847aa0b70a5c54341d984b2076282cc1c90a75415e30b8c9ca0ab0c4c316869b0ce22ebc36d8719075e08fc7a54f6d89d63db2829c2971325414633986d5208d413e14b8986a08f15242f085be9eeb411c7ba8f7f02d206640cd81c501fd413638c8f4aa09709643ce504984b209f27acc07b1eb1411e0118234a08b01ec34d86db075d40fe81f827c9d0b16bc742504387da14da820c1ed0b0140fe3018444a07b1b74223503b852e29ea81cc3ed073140de5ea8446a06b0c4c77e50338ca6168a818c501193540be18283f5073140b631182c0a05712244a850298a8e39ee73d856e9d87151c76150278f621d5c71d50238c9e16b280fce41089e114417f901d81c200a280ccb4911de2a9c2808ca0a02f141426650158c8a14147a85013873e0fb41ea501195820a64481500d8a022d0a551c4f306662a8a805c297156d402605a80f8a00f18a43158a52a00b21242808838a00718a4317880c95cf1d5c5734fff82ea066a7fec15503313fe620d871c9fdb00847f64ff797c22e727f8c42f00513fbe223844104f239aa7f6c099073d3fae329847a9de7194423d4bb5882a2ed22b8cef30ae13fa636e878a9fc310742498fc51fc21db27f3c43100513f9614b8a8c9fc70c9c6df4fe18eb23f7e13b84429fbb3f545be4ad59f8a10742498ad49fb70b5c7ecc15505813f462a88fd09fab396c7e24fd384ae0b027e8c64f0b453f3e4b680d516753f36280846a996b041c65a4fcb8bc22e127e4c4ff16ed3f1e2f08a549f8b10746d54fc3805209b421886249d5310743e68ea908813f063b487769f7f124c22347c18f82054215dc2c905752f863188be09f7703546034fb98dba1edc7384fb7821a28ca7dac97101aa) (ReplayFast.packedGroup 6 0x86419ad0ff17dd08662ed843702d20cd410c8bee866b13dc2ed801b01020cd47d5421982ca05a42ab85551cfe086483450ff8c42155c85a506d96da10745984437886e41b427b85db0a2a0c9c87f5101821a3aec54e50ff87e20e0c1e5506da0da3dba87ec3f70a2910de1938436a1f72ca47c58b1ca1f3405c15f50f7852e1f6a87ac5010b6505360e28197184e0532574c05900ae053a21bc5db03b62d3c57484370986195487a80570eb910de2ed8ae909ee3eac21b8b4f038a195487a8c2500ae01640a5818d0af2188485a50f589ee176c7d584370102309483450f3852e21c221bc61f0c4610dc2bf81651d1d076e19581daa1e33e2c27e8ae6a18f0a6444849ff946622644ff90c721df108474d50d589ea121422b80e921ce292c51b848f11394346320863f13ed431e51e84fd1465076e27a81db084e3d740b4844f09c20fdc24f8514a00317c42d14be984ca2f7607a828283b7076c27a84b717ba113c33c8be89d43140427f8a2a83b713d43c081da9d033a0444d42198a263a820edc1db09ea435407a8a5d0432188c2278e3f1d030a645004c8d946a285c51f8c8d14b1086686390d501e6038486890eb1d0218cc33586250afa19540fd802906920c341cd900107da0862876c3750b8543ae02b805d0132434a874d0010619439e8718893092228b2872c10d1469434686a861f03b603d486850e38932123444750d589ea1154311828321a9438685a819b21af006404350d583b613d422a861f21a343442be50d3882e0daa868c20310124342863c4f50bb6431c2bc85810c421554747818d1f55431e2ed84f51dfd4316613814aa14f021c0ce509fa02e0b0283ec885091e271a834d017005241060b290b4a03b274c7c589c6a02f09ac1368028a0273a2c8664faba0260f4a0edc4f503b6109c7ae816909c20fdc28a8fab1ead3fde14a87ec9fdb0a5c14d88ae9f570cc47bac2ff07312c1614b8b049e9b18bc1ba85c31de70b3c4f74c258c6619ac13585570c491e062128f5683b70cac0ed44af91e21c4c5a544a18ca61e021d7c5490bc2309462541db875e210c1d781db094212ba420c5010c8a18267a6868c894318bc27a8b7b16fe12843438b491c8e14048438f7516ed0ebe0ed84af075e21041678fab1fda26ac4f783750d2e18247794fed89ea19ac2ed8be113dd3eae16789ed11db12dc2e9484189fe18bc343869b1c8e1bdc42088ed0b86421c1ba8faa9fc7088483e4fab96263dd458648ed8c5e1a1c3b48e470ce21c6c27f84f5173a12845af84211f1604340aa82d705822b043118e9b089e12ec481484189ea176c74b83d30806148c242844f08ae187c311818d1d1e2ea20edc4af03b63eac4208843859e2742420c8ed0c5e05dc580884110861a1c34d8e470dee3f8c5a48501091a043460d85250a46094c2f2829b080e3b727f1c713053623ba476cfcf053623b27d5cf7f1f553f5614c88809f9f13d407484b908ad3eae3178297216e170c1ba8a7c83b70ebc25784f50bb63a5c1e9840303b61fd614b8aa683b71fd40ed8f7f859e31fa0edc4ff00ee18bc33986870b860a5c0ed8e47183616ec12189948feb02042ed8f7f059e1fd474085789eff13fc31784f50d360a5c14d86f7115e148c074848508ad3dd63278dbf0cf2138a257c4af16d53a0627a861f0aae155480e8454895f0cac5c48767075e3a042578f6d859e2762257c62f09ea2c1c5c6837509421a1c5a98769095d3a062ed84f507a63cac0c68e809e5715e483485809d03176c77f4b518832113a250c4250942113a1d7c3af07ee144a1d7c26f075d2d3e2ed8fe2939b18cc2ed8e60875f0ebc1b98f5d1d162d3c5a88e8121ae3fb41cd83f91fa23bcc4de90c313993bce27f8c8f13cd3a065a889ef18ff0a5c4ca4b51969e3d7474583af0c5e0dcc1678b511fda0e6c1fc8fd10b8619cc36a904716ed2d461d78b4f1eba0b3c317837316a2170e34387690ce61b5427f84d11b5605542ff85fb0b863d445cfc221214d2da62ed83310af12d46553829716fd2d3e5a789d884330dac10c85a6969f3d741d78e8b0c5e0dcc16786730d0e1b547238b5121ae35548238ab11f962d9c5a786470a0a1a325a8c4f515623fb41ce830905fe11540748297165b0a5447c4b05853622a23b3c297156112be2109016875f1d9c86283af0c5e2cec5c484af122203543388759180e270c4c9905313da0a5462e8880895f0ebc2578767218a18bc5c98fcf03e619c474e827d04b22b02551c4eb03363dfc1c1809a93af0fd404d42458c5e19c43398e9d03b609f4122807718fd23d606381b3032d1d9e1d783731712275c47a830915d61d9a4ebc4f706e60ebc5c4862f13d61d9c167816915be1a1c26e8b5f1c8e188c5cf810c895f2a8c86284af061e0ebc317837316a22cb44eb8963208a2c125a8c327095d2a8e25782ff075e0c9c47ac39d09d63dd47b644af895e0ebc55188f5165b18bc8628b3b13d63f3c4b68b0f00f619c434d87590dae301c0c38b5f036e240c5608c5d052e2e72368c07b0da123d61d784af11ea2a8c27485db165a19ac7fb4b2d8bb6431459d84931f9e4102551c8f5095e43141d7862f06e62cb44eb896301aa19c434d87590db62a8c8178b0500f60eb42018fab17160d9c24284ab0886106c5a84aa38cd613a42ed8fab17c22e2a47ac3af06e6)) (q (ReplayFast.packedGroup 6 0x3b4e322864715293aae0f982449d53191432389f6897703a425d8450991b13fc28088da98f3151c2e04c6d821a271262dc66b18b642d25f7c4eb02d22bac5bdd0fd09c12dde072808103350efe1df8198968b19cc2a38c6c934f05a44d34b25864a3f3a58ac019004603fa586c1070c9a108427e8f8b160343642354aff881e026a234c46922192bce826867090030dd41898f0d1d521d6c0aa86d520ea0b123e6c62b20f5138e3159028866b065c0cc804101fd086620d8cba83cb193423541db83ca05a419a8af303ca076c3e6821902d243fc27586330cd6138c3288c5d085a143c31284e104da2002271c4eb0d2e05a428a83f709c218542714af383ca29ce0b489b0939b0c3c769465f951a0a6446b44d1885e0d1c18641e583ca195c57941fd84ca2fea0f2c1e509a207f446a8a4683fb134453989cd0d2e197c42c81fc94e713445ce81db03ca29cc51e8b2704ca1a5c0de8283168e031c60b4a7383ca29640ed84ff1d72099459d8903083a125453986970ec206f45608e9b16bd134626881e511aa28fa268c4d103ca235452444d189a2273434b8af289a31344579c65f11ab099476848c191aa31e2268c1e503b61a5c60c81bd09a2289c750841d113628d450090db1919134634b826509c63a2414185d30c723a3c0c4848502aa0bb416b84ff0d221f3c3e8875714e61c6c268837511812bc61fb839a951708042be420587da0e6a0fec2650bb644140b2820517de15e42bd832103f929ee27f841d04ca124c4e7876d0fa2319c75a815505ae3d4a4e7c759139d29ce20e82230eae443c22049cf91aa110a4d8c265134f3a3c23849a59cb644324d1c769099d0816078820505092356063828283cb076c1378ef30d2e27340f2816909d6415c85a90e10032008c60c80fe90030e6400d80ff221107960ed826f1de61a5c75581e5059e20044e789b7132613fc0de8c19138616cc440480183ca0b3c40081db04de3bcc34b8eab037a306446a8877131226c44d784ff06ea108486d8e3a91ab23541ba841d09fe3f143b6871b132a220c74d89c491ab26344de90f510f507960ed826f1de63aac0f2862f0ce21d64343875f0d2e2dec46a85d288d31db43ac8f0c83cb20040ed826f1de63aac31786871c8e1da43af86c708d243fc64e85d30c2e3a3c85a82c50afa079443ac365043d11a634b81bd02aa11a443a837509a121d658a8501193a421c3278b2488d31a5c0de8155220e11a464e86170c9e21d2234c48708361914280868d08d2421c2ef833b1fa22dda43ac3af168920060ed826f1de63aac34b89cd10ea2bcc53d8aff1352191c16784ff0c5e3d4434382d70ed2319c0aa90b1100121d634b89cd037a29cc16789a3130e269c4d284ff0b66306443a4a738d2e273431786871c8e355458090bb161923065788a731e56230246ac485037a130446a841d0886034448148d595162c6c46a8f2b884213f474d48018c5e19c43ac841d09fe200433c86811d4e121422188f5193520064008f2a9f530cbc2be4eab9eda18bc10c8697139a1a1c36386890f9e2e2475581db1f522e1488187cc9f532dac5838b8506ea411a19ac5db066920061878fa921091cce19383ca84333bcc52e873303b6197c10c8ef30f9a13ec513849310013f9616b8c64900305a487f84eb140220043e986f70532149444d81b31eff065c0cc80e5010d200652c8eb5210e306c16b8fe514a91cce32f816904323bcc4fc880105321ccc44981c51cd13bce10c81db0cbe1f3427d8f7f1de618bc0b490ff09d61a243e78b9d158a3aec843864705ae2e6c3468fe585860b042ef8f1d0c46185c2d6902f09c13dfe0ed865f0f9a13ec10c87671efe05a431784eb03b63f942498c9b0366399284dc6890f9e1a4a829c3f70731413e06381969fbb0a5c54047cd82d213ac3e684de95cf13ec7b7465f8cbe28fc32f8ae714b93e6620184fb0a453d962a8911495cf086432f8a4902ee29647b28a1710162b561ba8493083a13fc7e28ad515ce1bcc3ab8807080a101c3e987791d6a306c29285e7025e3b727b2c1db144d30760688c788e674414795826b04da356a32fc2190cbe2dfc39982cf13b630744d64f4d869e0dba60ecf4d13d91cce3998c1d1fba121420e862f0d0e391c34d86f31f32076c34386c70d361bcc584910b06ea397c0aa909b09f63d9485c4fdd8c5e1a1c723869b0de62e2c63384ff02aa2b0c75d82d71d3d3076399862f0d361a1c72386f3183a2e347cccc6722260dd47e24c1da10a1a6c37b8b8b16223f7427f8c1c8e67076c31791111661197e3fa82191f321d9c8279116862f197c3998316a09f413c82983751fc1414e1679052a22f445c3b351198aa215f288bc1770546124c20e862f0d361a1c14b86dd0de6391c2218c670c7613fc0658f510d1a094c371510f861e110c063910f02aa319a88ac34f20653d9687f834f0ca616a423d8f1d1ec93e6688b911503b63e641ba862f0b860b3c4dc511783b62bd288ac1db165d2b9e27f8ae71b55413e167904ea22718bc5888a7f0b86191c27f825902c216e43465111967a43b457b510fa1fe3a3c85a857f00321a04884510d883a133a885cb0920da2db47268b8aa213021c0cd5107883a3932882d0ff1d1e15ea881c4fb210d319e20e8c66a0d3080c2c04bef8aae155483444378aae07ec2bf42198bb6) (ReplayFast.packedGroup 6 0xb3c3448eab175e1f3c2fe837315ce1a42552c34f06cd23060b08b8d02c228f41328bfb154a11c4747815518ce1db43ac88c1120d2a960b08a7316fd2a8e189903d1e952a6616b824589d605a43238259059e09147a8822109f63da251ec161167d28be14b8a2e942b2ac414b8a48942701b41b649ff883a273a4f2c2971531273631589cd0a8e27b45be82cf1cb527364f282cf203a27344cb49e58ce21a6c4e586f31f162aa24e6c9cb0ed911a627e90f1139a11a24efc62b15e5277632e8e5518f5272624b848911b9270e3c2822318f640a422149b186ea42524d4c71b08d525de32681070dc5210e21086e39602133a2d9cfe9188d09763c58f4a82c305840ed8b8102c22e2475785b302c205dc42186e3054626a412e46e38a8e18ac51c89c916822a7c4bb81f30c8a09644e184f51362396212ec5470c562d4c34387691c8e19142108505202a3964524868d099e097412c85e70dc5270e12c862b0ce2396447189b188362c824d4cf6d149125de51c82cf1391210e2d9869702c209944d8828302aa062417682d716d62d4c3b5c645084214143b586908c9f008c82045f581023c422d9c5b315be13ec2878529013516e62758169070e2ddc80b45b389d605a40b0863103b61a5c7528bef0bba187c31182c1058a42d416b82211e3a007c04d83831ede13ec1ff83fb20463f2c77544bb8d2e17d20ecc8d7052a2a320b0ceaf0b66076c0ec864f10862944317816116de27745ab416183b616cc0ec864f1086294476985b9097618bc769900d02c22a8414a88ea8b7318bc806897702c3170c34487cf0d1a16e40b08b5892ef18bc34b8b431646417c7a88fe511d5210e42181d98b6625dc4e181d891c7096431589cb1103106484e41d983b213d425d89a921ba220454c829511c5220627f862b0d0e1da434487cf0ec210847c58e3b1e5605540b082210c023aac4408e9b132526a631581d90976151c4d485c302c2239414a8a9a9353076425d8aa7052a23ba0ecc1d90c561a5c34486710ec21f3c3ac89a909fe413416b89dd1636307463288e293bb1a243e784ff209a0b5c34387691f16055474f49a9968e2a9459386450a020434243841b20c5076631586710a8e26a42e18161163a2a6c20e81d89353151c3158b49165226a455349c382d22fbc31182c504420b0416b84eb12ee18ac2d986890f9e04344ee89c3153207cc12c824493bb05a416082d70c561a243e782c504423e741b98f6f09f63f4a25dc4f50975272e12c864d0e3926a612c864d1ff125de2d9897713523a84754862b0d2e1a243438f510ec21da416b89cb147a31944ff49cb8c56151c51f8a35084205846d549a992ee3aa42d981db02d22fbc31182c1216a007c16b86310d2e13ac752862b0bba026c1c18f6f09f63d424bbc2651d7226c47598e89050605a40c48511043a411c80c466d82aa065a2d9ceaf0cda1a5c0ed85b30c9e3b4c421900d12ee26a40e282ed05ae1a443e782230eae272c16789df1382264421082590f4e15246aa89dc939728bc5278f8b1c7605541ba8a1309ee065c06380e9180e28824d4ca51059e264414a887e92ef28ec16789ca9087076c769864f0d2e2fbc30a8623084e10d46558169216a007c00c82c105ae0b142758697066a03fc0d98ea7154612147b784fb1805193e34b81db04ca3ae44d88eb31d120a0c0aa816901ea062428882ed043a0b5c327900d1da61a443e78757221a3e2c58c464f954223ac5a1900d194116ce336869703b630142888843208e25dc27f85b31bae071417682d7209a1f3c1118757142a0b3c4d489c31326191421082590f4e15144f2864f19823a9c4db84851f6d28565198a151c1613d451284871f6f0c4c78645b398323acc34b86310bba16cc27a8ea49807300c3484eb3984e0454011826d216925de6028843208e19b434b84f712ee13fc6eb81c505da0b5c82687cf0eae382c16789c31326191421082590f4e15146aa89e49c1728cc7c581551d6623d26ebcdd7059e264c14a88809baf13fc34b8a3313fe2264374871b091e1f4c3bd8525182a3eda4bbcc051086411c2888c19022e25dc6eb82cf132a0a5444145b38b6625de13a89771aaa3f1a4bbcea909fe1a343e787d10f2a1c6c63c823d12ee25cc877886e8b6713fc6eb82cf138a265444185b31371375e27f8ea91aaa17bc7e38e0b1bae1a343e787d30eae1bdc64e85d30c2e1214747852502aa04947c5888e8977330430a84baa08f09944d8828302aa03d40c49046a09b043475d8a98a08f1a5c17682d709fe3f4c3e78757221a43ea7e9c10d1d762a6a421cc051fa6210c51f4fd3980a14441328eb913623a241418c270312087480c4c6d86e60f32602c6970c62076c0b484eb17de3a9420c861f0c46109c16282c1216a007c2ee82d71e3a08840b489b109d619b404d83831ede13ec6c383fb20463f4c47a82cf1386264c63689e50c8a09643e785450f4d23d65198a25180a23d45ff4fd39dd617847e382cf13cd3bae63c8eeb0d25058634387690d121f3c322810d1f16058416b81551fa540a606381ed05093ff627f82bf058a0b5c0aa8f510bf6133a795cf8b21520432610c4ff0c5a1a2479587cf18413f8e7fe84689fa307b47444f2b89fe1a2434387cf0ed21b1c3498c670b820b5c7f147b38f661492779c4ff0a022d2272dce5b1f15))) (q (q (ReplayFast.packedGroup 6 0x143c3108617107a29541a79000866b0cd460687790eee1e54723881f173e3ad2371c6e30482188c5f783778fee31fc31587f520f60a6c32d83768dc70904132862317de1dbc3fb85470c56058451f88e309ea1b8c5008897141d1dbe120862317de1fdc132825702c223d475085470c5628fc3b784f713d11dbe868889913ea27cc1ba876e9133151c31589b1083a1dbc3d383750ec21f3c44c8a1093d343443718a27140228d45078155083a07140cb8605018e3e6a44cd0631d751fde52b8a331132091427a85470482095c31181611686265c3fb89d309fe191c3c689ad06ea323c7398b2313d12d0e27a8b2694af0904132816114662904501880d1132091427a854709fe191c3c68a1906ea323c52b8e731647177c5918b4184da09ac310861701e600a4596c3510b4528ce44c824509ea0904132826b04ae188c0b08f5d02d2138428783bd01e628cc27a8b270fee2892593c54715cf18ac8524a3389ea2034512c49f203d226612284f50a8e090412b86230c5605845f78899132e271c4e9864d09fa10843d3871d0ec21db474d901d112e221244cc1610c56090412b82650a8e09143118bef113213d4852489989ea280c51b864d148213f421087a70e3a1d843b68e9b1f16227444bc15501d23c921dec4f508aa066c1de8f76895f14143b34241895e09040b08b8c9117194c31288778ab63ca23b3c4210d36405437982d71fb2133a257c2410ece12ba3cbc55d042616a2161c2c3164d12be257824114911bd624b88f6895f12bc1208bfb15620a6447b45ad861e2d42257c24102c212bc525426384c611aa257cbdd048911a630184ce848311a425790b708d216b412084ae8b8721dc14c898886ef13fc3158177059e1a242e190ed1e9e326c3bc83770346148c05281bb08161b0437a424198fe13fc31d862b03e60b3c344866f0b861f3c37c868d0b760902327c29b21e511a62578b0108d2123424c84930c9e28cc44c87131449193e2d684af160211a424c8493090a193c0b088e309421c4c51344a1911a1f6431a84f5084a2eb43c6844f01e6222c187831b06ea1e5c250889691c723d487190d509ea07140748b25065a429a234cb0108d22962410c41d0f621ebc3ab8e471fb6133a234c5470b5a12bc580862b08d213d441080e90e2607140cb81550dc713fc31d8a01146a108447186e3021920862578b011d0111a62d684af160211a45008e81038a13fc513880b100e20843b7880106ee0f143d887af0f6e1d5c72386f718ce3ad42928523033e0b740528f06878b13dc7428a55095a0d3c036836d06de0c3c1e28fe2941f0a6444d44699602280458085ad08d220824d8ca1b141e10844d84821944e200450b44698b5a12bc58084f709fe18ec2a3862b144e28d43b7841d11c604341b982d705820554234867910411b8e14786e28b5b12bc58085ad15ce0b0c3fa4ae7858628fa2d6c4af160216b459389cc8b5b12bc58085ad139b1fd451f48e38f9e1f443d3871b212516b62578b010c9e05a416090b5058a007c4718c7f1e3a088416b8bef0c3e18542d648e382d22fbc20c816111c623d62468f8f1435238e16b84eb0c7618ac47a854711c607140cb90e5018e1f3c3e882230f4e1c6c22189f514360a2c7e649af87921a0a471c2e5066922062468493135d16b616781f309d605a431d862b1d5619c43448f510c021c643e784fb0a0215bc34784df0b5e177c4eb85ad16b912be5808161048a12bc4408635084a13d431584ff14ba27340aa89ef03e60b3c338869b0de6238c26749cd8c560b041628c5b05ae088431c86530d223d443e782cf0f2a27b44f485e118f12206257824509ea0584580862b15ce055452e89cd16c22a744e3854704b2191c0f982cf0ce2220472c4ae789fe18ac16082d722021f3c3e8868914ba0b3c4f68997138e151c2108ae6939b131421089cc9553381c1488da691c717fc85544af848a058458088e3058629045548459052a12ba161c169058642d2471c24502c22c0459389d316fa2d2c52081f3059e2aa42a384f50c56238c3384b27884e2fba580cbdd153309145808a989647127c5d64b218e262d8258cc1f903fe00a2580c9a714f62fec5538af3853223ba54cc245147b2fec32f48c19ff63082122c1db02c22e5c0b08a3d118209145c589db14962a641678ab30c8e095c2a3862b15e641b472c4af39566188c425816909d613841b99055161216e45964a9982c209144ed88c114960b3c5c585470c562a64836867115ce2aca54cc16113b607cc315816905822a64559424582c209144f74ae784b2191c38e42c395be143c8354245947a2304122825702c218ac57382cf03e61a2433786870f9e1bf43b4827d018e03441618af316fa2b0c48284ff18ce3aec0e282d705da19ec3364af383e618ac16786730d9a19bc37e827d1cd6151c72c864715522bcc2e185bb18410b0e0f982cf0c5619bc37e827d018e05a42758eab032e08840e282c3153222ca122ca3d1182058431582451602296c5be82cf09fe1a2434387cf0ed2319c0aa82c11ec22b0a580c54702c218ac57382cf03e619bc34386730dfa1da43668af304423ff455482590c8e420413e4af383e618ac1678e5295cf058452e45fd895a2ec2122c62b02d20b0416b85fd14b62b0c0f982448bfb05a4162822105820b5c275862b14ba) (ReplayFast.packedGroup 6 0x91412e80f30d32071c27889cd100212bc5008a7d053602bc45844af90021a640e384f1052e285c253c299015e226a12eca8d052e289a122c169048a1e820b0c9a701e613c43358699174a076c2ee8a3d01e613c42538aa7083a206412e876d02c1129e51e8bfb01e613c4257841d139e1db414c87e902c33a240f68e8f0506129c0aa818d061e058426944af97f62bca1dfc415094a2a9219ac63f0fa909b658c8e8884bb27fc55341db84ba09b430780f309e219ac0ed85dd101d076e07984f103b6071c34c84a51931076e132860f04ae188c07984f10cd6071c34c8683066a2cfc1cd81db13da2d84167905f015e24120edc0f30d32071c31584f10a8e16e41df81db0cca18143aa86f30886031c7888197078e05546388f5e877f274c34a8b4a873705a41df84e0866b1a640e3862b09e228a452d8a371406151c20d864d0c0a1ba420a80af1ebe227427d8e9884db03cc30b826c84bb18ac07984f10cd609742d983350e2a0e6c2578b1116fa0c4c78687590d3227b42ee8ba50ce20b3c52d44af81e609742d983350e2a0e6c34c81c70c5613c433584a50a76177427d8ba50f420554257841d1002133c4d6908f143112be4e98b0314820b3c0f989de873709742d9833501e61c54278866b167a2bdc5958375095e1a6425284130bba0e6c64f86828e2b142456f45b38b6609722e0c9ef03e629722d9c0f3082a12be34c81c709e23de2253c5b31e190cd625380f284bb0cd425787e70e2a09745b08b1116fa106c189850508821d543b484cf02aa1e8212ec0f3038e18ac27885470b821d6c400831313a62d2c12e8a408eb72c0c57e8a1903b61414322876714fd170607981c709e22fec2e0880106262d2c20d84410eb61b347e88f4a8b832c0c57e88c914fe14142e0471581e60cd40e384f102d21c523f3c335095e18ac58f8b3d15ee151c3d0815502d22cac0ed85051c9a1db45478977139623645fd8a288f4303cc0e384f10e2b42d486b819884bb106c0f9825c895f1c7c0794335866a1c542578b628edf268c3434767939609643b68605099e1b740aa904f088512be3158767095e27bc1678a5c8ecf141407981c709e22fec59f89070b822b1238ac24516fd1a56167841b18c2417c18788f1082a193e03684bf06e1170620d864d020e25dc23581550ec2065c1118cae8b7319143238a9c866b03cc2788334877b145c208854082c305846364335838e1a5425e8c9884db1a545e9424581e605a485a801f01360e0c2858f6e815f10540574241883a425a0edc41d08422c7a0b0c4110135053627a845081e703cc0ed814d02c22e0c13680f303b605340b08b8304820912136c265048b3ebc521424181e605340ed816117062fec555829911e505360ed816101e605345ca824120c2293a120cbe903b603cc0a68ab503b60584079814d172a2ccc12281db02c203cc0a68b9514e60902122cb6f14f6090614b8a4e829b0ef4122871303b60534132824101e60dda122c1db029a099412b824101e616e431d8629048a09b420e83348b73076c0798241029a0ef456f84fb0c4613ac0b484e106e6323c2878ab704ca0ddc31184eb02d213843108617052e200c52685b9205e40021dec1db029a0994311824101e62fbc2e084f50c520914371837701d207141de81970e2a055472d45c181e6076c0a6862317de0904132863b048a095c314826d0dc6106c19ac3bd13f61c544608fe0858715242e0414d9602076c327824101e605343898376829b2c040ed864f0586090407984f50c52091437184fd0ece1c5419a80e90972053238ac991059e27ea371ca2f1529193e12080f303b62a641e2cab7077b0a5c5284377866a22ac4fd4335852e2252136d05b14410916550829714750906079816103b62e5a079c1610482099407982451f5a291a122c26d066a091427a80f30482095c3118b2721050cd60b080f3048209945258623048a13d44ed8257164d091612280f30482099450a426d81e609041328a4881e70904136826b0c46058419a83c509ea0ddc2428451089e03a407983bd09320c6c3f39016877b21645fb4377866a0ddc85b8377078a13d419a824104ae188c3158161158627b41678647077a2df427f8f5115ce19c414782950bfe1c6c482846b16410ef619a816113da0b3c0f983c509ea0904311862b02d22fbc57584e10a1e0ef4063904a894303a464543c5866a091485b83778482099452c8335878a0cd41bb43c58dc60f1419a87f7048209941368a010e26431c38984390532127c25043c58fee09041328795066a1b8c3fb824104ca095c32785470c5618ec51f8a27083a1e9c3d881c509fe05dc513880b15aa0f1450b464f8fee09041328e808b7f2bc480943358dc61fdc12082570c4605a42758adf09c2143c19a83bd018e16fc38984eb0c9e07cc167827d0e2a1b34623830f1ead16fe3118adf0a1e05a427584e1077a03cc389837309f6151c132826b0b7e323c2ef876f05321f64512476f84ca1fe45a089fc866b05a427582410c4613841b986e315be13ec3fb826d0c2e1dbc19a84850932124c70d87a1038a16e47bf47a1822611fc64787a0866b05a4275862309c20dcc132826d066a07140cb80c718fe095c31581f3059e1e723b7c2410fee09943b787958926289a3b7c24104ca1fdc0b484eb0dc62b7c31184e106e6)) (q (ReplayFast.packedGroup 6 0x6847ad80010c35063e3228849091a016c70a80591ba2017471484630e1e38b47018189031e37946bc809d076e0a6c3f043b7891a191462c852507c21ddc72381d50b361a421d5c6450a52212402d880d0ffe123421083ab1c29018642480990a2a017402d8059106614a444a864500c220342468e291c2a374423183ab8e1e1fe2030ce2d0a52109c27384db06e61374526884900b201841d587f3104e0edc0c48dd10fda048c70143ab8a52400c0aa830f1092031c16886e51d920eac41146e58a52016c02c8e151ba20a4440e40619c5a191421384e709ba0554063805d00b6016402b801d002a12347148e151ba2118c387806102ee0b4407c815103660604372852480c3109c27384dd00c20edc3f7406180b2374400e801501f206240c68e031af2048c0d08060912b14a43fdc83b0ff61ff2419c849009a007400a85010ffa20cc0bb80f919821fec41d4833884e14043f883b70fae0a6c7568526904f12144248827091e0edc3f6473187d2073c398481586e614b21dbc4f5140d01361db849b0099204e0ac8f8a894313d4250480589722f2a3fdc2971021126e14b8818809b212402687fd01321454280849b00b6017470980591b8a0a443fc449b909201343fe8501013214541db848d00b6016402b88051c2a33fc6d687fd08c6123432b849b02521f6224dc7fd0a0212e424d87fa900b18e402c87f90e1e106c23187fb1ba212e456f47678b223922387c4071d6a0a4413143b7809a21241db880d0ffa1a7e2808528876f212438783b7009a149c41d88310836209c24dc05d00ae126c3e787d304461bdc2208a5b0a45126e31c805d00b61a342ef83bb8b4e19521dbc04d0c2a21247c18021003a005400f85291c5e126c40184c101fe1f5c34f81cb09d61d9c5f083b7077622542eb8338876f017402b836b076e43aa401c8490a0213fc419449b8936016402b801d002a0a543eb8a7b0f811f5e28087de8e1f013442480990a2a1c3c294881d00b6016402b8295080e1fb465384b90f070b943e0470f91da149e280883a8937140440844398e460ad2203c05b00b20b7e147828d1b59013631c884900b2015c3289003157e1e0c406881d052a1fb4251871302a21fcc0d982d10fda128c62184fb0fae10e422c804d0f1a208c64d85271ea2126c203840505be0b743878f428f072afc32890030ca61e0c04c8297053620543ed84a30e26310c3f7851305a22934187832b102615142d78c6e8f0702643fc880515d6128c62184fb0a262934187805b00b20cac40185450b5e15b43c18e471d760a3c1468dae95d71fe456fc2990fb12afe328884900b2015c00e8015157e2b7c40687fb09262bac3ec80ff11e92bae02c8057156b007400a8ab495bf2afc56f8aeb00b2015c578815121ed2bc602c8057003a005453d90f695d70a6c56fcabf0ca2207456f8ae91fed2b7e02c8057003a005408080ff15ab07140a84abf8ca22afc406881d052a12b43f64abf957e2b543fc482189fe208256ac299095a1f6255fc297053612b43ed4ab582a229ee53d814e9543080410f4a73897229ca54cc2570cc929ee0e281008cc3198403246ad8d5a1972539c32b1499296e187840306d5212e1958dbe904f11644138831090e212a12ec4eb04b9295e2ed8ba8949f1764708416789d6059a526c4e717c9292e3179006948f014478f43cf8d322f7a1e6c3cf0d020f32521c28d1e5d1cc62c887311dc529062918c010d2128f61a784ad06dd28ee31586889467033c5674a2f8c7e124432e4a258af2428c6ad4a2184d20a0a50cc4b51e711b9e20e80cf08861b9c7604a15896a41623e5c7cb1ce1284627f8eba935b185430b80c48863405c01480d902ca10c44d649ff8aaa0c8c2bc49fd89d62e624f9d0c5032916762ce86248f77071c3dd49e9883a11124e9c04901fd203e85c880f16d927360148165213d26c6217830c935b044406249a78a021d024d1d07d13b51d6e191842908a901e603c823282cf059c3ad49778bbe0b5c76a48f599a604c40908cde91e702ec08948e383323dec0ce48c185fe00a2455c62305051e863488ebb0f4122663178fb0912f0b2c7c4489589d61d9c26e839902ce39fa17ec2fd1079216606f8028907b099c13480288e9701143a5481f8222052a407c50116952006089847c8d271a4c6258b7909fe2e1a3fbc0e7050d1f9e2498a608f43190c55f476d991a23a428288dc816f02dc05c86248b7318ec2dc476789d6136a3adc43509b91a56278880e8c0b0054010805700ba0ce41b6416181e613c40b084850d322f8a2d9c3fb06dd169624888d687372f9c1cd43c38ca616920edc34706dd058633580f309e2058431a86990d06177407984b10cd603cc27886350d321a0c0e3854107860f1c2278199084e10940ed44af822611fa253cc27032d0ef62d78a54873713c419284151d92115c214839b0cf20f541e5818f1cf214e21cdc4f10a8214dc0c78e79079909760b484e083b713c433c83bd09e2076c0c4853a83b7115c1e1853682c305840ed825d216e296212ec16103b609945fd901082c319ac07984f10d320584307868304ca095c3118547038e076c31585dd0736097425389d10c7610743328e5913021d547ef44a78a8e18ac4e6841d094e0b3c31d8e58894f1a640e384f1094e2802122c41d08362d220b0c16103b6) (q (ReplayFast.packedGroup 6 0x41cc2d8415785ee055c3a28f3f185113561fb84d4970f01cc6ea4b798176313a5bbc59107d23cfc7b9833f16df004477147e184a2208a1d9c3b30fc1140e281840c85f701d41ec82fa8d271a3c31d869296af124c4c44b49969233cc0948d9c969304ec70c4b4581423d9a456c8ad11652cce27b83ca8e5f028c3978700964f0f6c798404b80960ce2423c04902011c061d18700855f18cc31a8019055d0b7e16f8ca68e732ff478642f98e720be44234b239a0e0e546804b11861e421241dc32710752b1e3148c9a92b30b3c03d80d5030d254620d8489088523ee195911891bf0cac3c048d1958e3b02465c62b1d85209630b86210b451ff62c58d1c8fe318842be47d98c2e31123e2cd390ad6350224dc5df09351c3e21684ca8cef176c2bc462781ba0444251814e8ae313cc1988ef914ad1436012843302da1f1221dd0ad1ced0ec6014816b213d070628f81a5038109e61c283ca84e7221c45180d510c108262d78900839b0ef45284133876236ec2ba402f82662544017843f039a0344286863304e6082446f427381a210ec21f848504e615c4104c279041115c63198b4911f509ce31382730c6623f2286c631120d0736318863714ba18dc3188f8d092e1f64286888e826700bc31a8637039a04cc0178951090a18cc31a8627119623445a488d304ee2c4229dc1c70a7509ce31e854504f209cc2b8450d912619fc33b850d01350736099888c805f1214063806d1606054c0e4802f16461ff431a863712b2124c7ee8a1a805f121403680c716061fc401781cc841309dc73e41cd8c6618d431b836d06de087c57f870e805f031c242806d02a6046c4a886330c6e2f4401780670d5e3c2c412821f18c60b94641824f051a082439381cd0dca0dc2412c0c7090a01b40a981c9104a2c8e0368b33201d2c462a282791cf51ace359806692b318c431b89588fe32c8c3f84959946e18c431a8b1f01aa25624a8c485162218c431b8b2716922d144a886310c6a2cfa286c50d1d8d2d163198b45092e2d5c47e495192a229725b6c94f01a2248a5abcb450b5e2d5a37ac4930de92546318895096af125c4804b5182262d2e011821496932c8c30586070c1a0d3c2d18d8708f52d16319863516872cd42d78b389683124c4a64b338c0e18341a5847b07e20dba593cb11090a2c86590834b1646026a590c06d16422c8e303860d00b2017423f4b218c0e183423d806306dd2c4624280c70c6218d431b865b146e2c7c06880d511ce25640368b03838a054a4a8c0d1120d209631886351c862d8a3fec6350c6e254451680d5162d1fc631a8637104a1fc406a87fc9603191c16c82cd18d5135618484d5073d2bde05b802895e7040c3e24af1978a3e7a575c4f30662113a56fc38b1edd2b56027805100aa336255fc1a7033e335a53dc6810331296e27f8c1a89fb18fc27e8e9284c719141318690940f12d422b403d807a021a4d7c043010d225663e84ed093a0124227484585b2097c15a45f187fe17c241dc5db0b0120ce05a80b909b920c627a8454904f0e1c186482387d23dc240ec09d00c920360d180a50d95202627984568ee717c43b985f28273049409a813919bd1ffe01180f88ff702b408547f9816e03e20b8c2bd02e11fce0d18d8e8fdf0bdc1f0833e8fdb12c479c47e187da3dd23efc25f056d1d2e14b889a85f304bc0d987391b010116022874b010e0be44d747d78176045207fc03f01fd049e1fa8305024d1dde2c48ee50e0a1b0c2d841f78b1607dc19f47678f8e0cfc005c00b00221caa1d5c5d707551d0e1c587c48e4b02cc08a450b8a16410c26d470f80960abc103470187b2102a372c04b040d1b6641e802901b60a0a369c06d14790d462ad83510b511a9620d84891f72110a30dc62b0faa17e473d459b81de12e4229429f851a290c352829e8a530e4c26d43b98772105a293c725099d126e3158b4484f71e1411186890aea09ec2224407860a3a2c61a8559024d0ede1f082f7067907a611b823303d214b21d5c5530b9d063e2eb855317d905762738f2c803f007c24d880881530b940a5401f815220ec00f815d09821f7a0aec0a90ffa0a5440840a98152057434f884882bb203414a881c8153007c04c8515109202a40ae818f0a522074063820d097220c2106c40717fd063e054801f10921304293415d8152007c24280990a2a212402c8057029606cc0ae85270a4a1ddc723810d080e20720aec4c1003d02a61068848803f026428a804d1092016402b801f029e02a40ae818f041b1fb43eb8528831f123c47a415d9d5a20ea054c05900ae053c05487df093223d2054c05900ae053c02e805b091a23d43eb8e2d1c5238546e88d850ece02a2030c1692059007e00e8015003e03fc080805900ae2b5200fc061100614a43fd8061100614a480180990a2a212402c8e2d0756007c422815d0fda03a43f982d1103a101c80a415d891e04a46e8401f9c5a1914424805d00b6016400e8015091a38a470a8dd10ece118c387801f02ee03e40b7811b1bca184436c8eed0e02083404780030e85007e3228849091a016c70a80591ba2017471484630e1e1d9c1d585292006007400a801f031e03e40b7811b1bca069c05686110da61b647848eed02ba3b5c15182331c3d063e3228849091a016c70a80591ba2017471484630e1e38b4074818f0246) (ReplayFast.packedGroup 6 0x1c404a80a717ae02fc6a783ff07f2352c6a281ab012e3d0c39586e11e7e16342c98ed9076e0aac1598460817f074c1eb80bb1a6a025477185910e0a2e1c39681ab058e352c17b83f71a8900460088d3f02ae02ec05f8bd1045e351c1f883ed09960ac466180a105e70b9469b42b19a6a2f446a383ed1a8a0fc46a584c907de353c01d81950b4e00ec69b8d3b17a2351c1f78d430b22256c0dc841316cd042e1eb81571a7602ec69a8095021606ac0cf8d4b1a6e0ffc1fd803b1a9e350c7b88cc282170f5c0ab8d3b00a602ec69a8071012a025c3648f430d961b847768f3f00d2042c6a782b107ea350c2c88b6f058f0f5c19f42b1817634d4038809507ae055c69d8053012e1b8436580690216353c7a18f3f014e008c6a282c704760a8c76c82b0858f35146a783d700e2025402986cb00d23d0c7b58f3f0b6e056c26482b19a960fec6a1859106c5056e1eb837f05ee0bcc6a18d4106b20d5c6618bed1f65042e1eb80a700460ff41ff83f91a86352c6a284c91db20bdc085401182ae34ec02980bb1a6a01c405e8095014e008c16b81a9002208bc16386e1045a0f5c1fe83ff07f21b2c6a18d4b1a8a01a42648ed905ee0ac40ad837e858f004411780bb1a6a06a40ab8d3b00a601c404a801d0d7a025a117c01d17a21a12008c01d1a9e00445e886a082b716dc2f28d3c8023353c05d8d350352055c69d805300e2025411782c70d923d0c7768f3f07ca11641f58d430b220d0c008815a87d711e45d743e5975e055c69d8053017634d4038809503520b1c7a18f3f0d923bb4012879f1a86164414682118efa0842163c0bd01760fac1f483e51a96350c6a28477024d08be6a780bb0b0608bc30982c71a9e0b5c0128017003a008c3458d4b045a0fdc2de909f04650b1e05d8d3505ae055c69d80bd012a008c2f28d3d051a0b1a117c5831a9e02ec69a81a905ae055c69d8053017e02f404a802317b62f6431285590bca34f40e982b10dbe08bc2dd8d45170e009400e83d707be0e6457f8d468dbf01c404a80a70e123d1c3708f9102c60fa41f284c51a863a2c6a245e5858208ea163c1a905ae014c038822105623b5c1638a6d1ee617947a146a18136351c1f88bae8b970fa410d8cc30f8a1a820abc0bf017a008c5ed8bd9042a055c6a1859d8b321684312415797b22f6c05f80bd004608542cb8d4f0b0602ec69a8095067608b40ab859d0356352c1fb85ca82af0fa4053802317a2351c1f683f11a8a352c6a682f709920cfc0ab87371a7a3c247de8ed902170dfc151810a8b3b2f645ed85970b3a330c6a783e90b0601c4350459d86762f7a04ac0951a9e1b7c10b821b1a72330c6a68be90f7e351a04ac59d0dbe023c01185df012a172e6a28d43042a085c2c18bdf1a72290c6614095849a34f41298d3f0bbe16746a180950dbe008c10a821717be34e46618d4d0b961efc3e489ad1a8e070406b459d803a16744eb8d448e7f1cfc6a3459d86e6025436f8025002e00740118bdb17b2085461d85590f7a16845d185bd0bb208cc80b8727042e086c3128d471a72330c72080310e5e0ce46a040958dbe02546a7824d1e3a34f2125cd4b1db2351204ac6df0046085411683fd1a860fe46a282f707fe352c36f8095014e009400b801d17b62f642c1833f0e6e3c2412582a3202e3b642cb80c31a69092e011823b1a7a092c1718d3e8b2f165c2ce46df845a34ec1278d3f05c609446a783f91a8a0ff46a182f707fe352c1248d3d049e34fc04a80a705460af469a8ed90dbe3cfc5cc4bf784a23e046a74bed82763522281c58904a2082c38286c10a052fa66a6900f07fa07046a14be580622f8e10b8d3897c30f7c1298f42964f2f4469d8d43039e3b8c38286c100762c9c69b40058e0a3c2c39686af067e00140334bdf8436169a5eecd4d038234e25e9c1ad02392f4605180a51a6e00ec6614bc5824a34da5d8c1291a650d062328340975f1a2c6a5450384a20f5c1fd83ef07ea352c6a38d450146140c17d46b38b0e1acc1a047bf811e403c39383f307da350c6a78d450b0e086c6618217148634e20e0c3db00620bc435c86c10d5e3c1405181c11a9e161c20687bf1e6635141fb85011a95070601882f10d5e3c141fc83ff1a8a352c79983b708b611946a48d330b0600c417886b50d462d440a28d37014604d40e047c58b0e35323bbcd4506c70bdc19f4143851e34ca01dc21b0286352401d835f1a8500ee1b18d4d00ae3e0401d8d468d0b3e046a3414386c6050c6a380571f01050e1b18d4d00ae1a140a18d4286c71ddc1b28d491a9a0d8c1ac8d470d0a350a3bbcd4d1a76353c10e8d390f8a1dda087c3fd174900262c585891a86050c6a74007800e00240874ba986ae3522091c11b0246044c699474588b211943a2410b8b6e08ea007c00f0022042c77d820a801b1cec39e8e831dda042c006820a974b015c04d47d78e8e30aa0a3c1a1033e34cc69a814708ea1f5a5ccc33f0b163532521c0310f851d1608c8d3285e3028c03241f78e8a0cfa01dc6851a920d946a082f107b6087469c87c5007607dc10d8d3a8d0b015c52182f71a8a3fcc1ed8d4f0b0e2e641a0845908be1a146994b998b0e2e62521ca431a9e161c6148b998e7a1aac79a4a4387b6290c19e845f08b634cc6a583ff01ad290e39e8eed043a34e410d8d3b14862e2e1728d3e8e8b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49467040bb83960bb2058c139169102a62128aea814f0b4c822409585a63d62047c325101101e6309861515b901ce2ef83aa80d3089c12f82d905960ad2033c48920690196253814a80a70e2c3cc40518bb203ca01dc079177e007605a90ce802318b44d2400f901e1a32006c8f5025a04ec667400b8bde17cc1fc85d080130e14003c5d90f79000e01882f0800335340048cc30002000c69d805b201e085c69c80071a86161c6a78f810075001e0048cc300160b1a001c0010b12162c6a780b11a850006001800100b600246618d3b00b234cc094829101521f6a000c0091986016c69d8059000234cc69f824f17a5000e0068d4f0006004469d4003800600346a780091986001c807834d1a8600746a383ed1a8a0bdc614872d0d72085c69c803100a2019c0078000803b2f440288be280070024661801d1a76403c10b8d39000601446a187270016351a001c00919860004001811b16a101460048cc300621f0c6a283ed007707046a3401d801a353c008c09b04a2002466183d700221a746a1872707f60fd46a38d4b1a8a0bec28181ab0362074c69a8d3f1a7a0af462481cf1a7100460048cc3000e0004001800f8236044a006c00919863e046a3809b07f235141fe8d431e661cb435c8f3f00ea0ffc6a583d717a2003469d806500122f94661400d8012330c0038c511f6634fc09182f2801300245e88d4706ba2e946a1821d1a72086c69d8d4d00ae00245e88d471f02353c2c48ee50e0a1cb404883ed0eed002610d8d3b1a9a00ec69b8057000e2e941eb800f01262fdc128824f0492351c6a78d3f1a7a043c00683ff0012350c6a28d4b05ee147c19f873b0d4e1d1428384c90f9234d2007cd4d174a0f5c10d8d3b007634dc0078d4f021e0ffc6a18d4b0b1606943b3400f9a9a2e941eb821b1a76014c10e8d39007634dc2c48ee51ee6003c7a181a51a960fc40a383fb1a8e2c9c6a4400f9a9a34ec2c485df00ea21546a283f50b4d00361fc8ba48017002c6a583dd17a2085c69c8031201e0fd46a280650e5e1ae46a086c1081a146c5d4400b87f6403a002c5530afd000e02c80a11a6e2f446a38091011e3e0439380630016353c6a18d4b0e7a161c77680050d66000c018820b1a72085c69d4005800e116422d8115028a3522000cbd11a8e1c9c6a18091011e34cc5d8800108ca352c031805b1a76162c1488005041d00065d88d3317a2351c3938d430122023404780011a96018c02d8d3b0b16003c006833e80032ec46998bd11a8e1c9c6a180910002002c1a0805b0b1634ea000c73b0e5a3a0c35c8f010002019a005cbd11a8e3e046a787270136350c1f68c2905ee3512003c0250176350c05f8d35000e0f5c1f383e107b6352c6a28d4709b20e5c20a8f18800f00740058d4f000e361c6a5400b800e352c05d8d43018634ec2c880c100a200446998095001606840348d3680a3001c6a580c10176350c0088d3308be352422c80c31a76001c6a5809500a2068469b803b018a330c4118d4e80a3004469980c31a760a4405d8d43002234cc22f8d4908b2001c6a58095014e01446a78073018a2f145234051818634ec05d8d43002234cc02880950b2204747a18f3f1ee6084208ec0071a96007403a8d4502170fdc04d40c38186086c66180bb1a86007410b8bdd013503161ff8c548187001c0ab8d4a818300745e8809b07e2351a003c0bf1a6a030c06080bb1a860044699802317b62f6423280071a7608542cb8d4f042e086c69c8d4d198600c409486b2800f0ac405d8d430216353c2c880111a6606bc2328095014e03140038f628217004469981af0176350c2328095014e08bc0398f63023a0a4c5c58d3680e702fc69a8025004601cc03a8d3d0216351208ec22f002234cc0d780bb1a86119404a80a7024a30b2085c3f90b9208ec0b5839e80171f1c0058342817f042c6a780bf1a76004469981a7012a08bc0a18ba5023a330a0a1c10b1a9e004469981a700e202ec6a18051012a0f5c1fc83ff0d9635146a5872d05ee119419e410b8176350c05f8d3b0b220044699810b05220312085c0111a6602fc69d82910176350c1f480111a66069c04a807100a21b2c39686c91dda02fc69d85910421031605d8d43002234cc053801d17a2026c6a383f107da352c1f18d44817f2d2c0aa80c5002234cc0d380710176350c04a80bf1a8e085c2e5821b1a72353c5f48cc2817f055405d8011003a3e0405f40c58176004411780bf935a20942d1861f018902ee08580bb017e34fa05dc0111a6601440ad8bd917b6050c1168d3b056634d40d3809500e20d6436486bb1f223c242cf8d4f0b4216642c180a7004a005c00e802305c60a8c80b8fc30b3a10d40b185eb017616dc745851704950d6600e8bd10e7d0b1e1f78d4685670304061859c856300441488d32845b004469982910215056e1eb822c82af351c00e80628287042c0088d33004608541488d3a821700446998051012a029c7d183d707f60fd41f78d4b1a8a351c0d7807517a21b2c7b186c108ba35241ab87011a8102fe008814281770fec1fa8d4b09923512008c01d0022026a034c03b1046330a008c1571a7600440858d3d07ae014c05d8d3500e2025405f8d4307f60fd41fe8d4b1a8a353c0d584c90e1616ec36586af00d2056a05fc1571a7600440858d3d03a60f5c02980bb1a6a) (ReplayFast.packedGroup 6 0x93c663401580ae005434b81bd1071015e02b88490d3e005202bc015097a175400a404d99c604d46d04015802a206414c885a804304a40928cf6802b00543f4401f883612ca00ac85b00b2015c00a8021003e18dc2cd81511f06017402b836f06da18141e087a2803f005400f4021802a007c02d8057154100560268867095a208c00a80c7013214544248819105a40141068838802b016c02b821f0402208c40e8867109212b4242809900ba0164010801502960a0c3e481b30c461f643d486bd0a56149462a840310060dac26e84e906711af644e86bd0b5e214a427c699196d1af6100884e803f215402c8057156a1af400f489d8ef61b3c32e8493105922562ec84ef174d0136433804c91030e8c1d48d748d7b128c35e8f0289fb1da440941c3891a13f20dfc2cd08ed02360e1808d037d219e25f8854903b016402b81c51039215602c80570392054241bc4e7178501c603a80711b250136026805d00b2007c2568e1b1de91af607786bc906b106c418d08d18c1208e25c80ef15d12076073814a902303d44558830901b13b44ae480989123bf23fdc623086a1fce11882c48fe342cc4be82d3123d1f6e48982d113011f2631f864110211f1e16582cd12291f1625c859b81de2ba45fa86230f8a166a19ecc270679166e26686d90636166a3e2c26717e91efe2ed833109e63bfa3dac32b096e3a9c33c867b17d5162e3098615096e2b72224c635016e11242c547b3910226fc24489b28e7f3a8439f8a388f5718ac3168b368f4f12c43d0c4ed08ad1e767208454818b0c4c6d840c1818a03021f4c05507d23d023c9c0dd08a5084616682108efb19a43be459b9c82166a3bec625086b10d43be420f841e10bc7f3477d886600a2125cca9049635641d48dc68eef0b341648922890f390c5c68b63090e2cfa3b7cb810a022d623b3cabf19ce068466a41a98352069c0d081ad1bb106a63b3819f0352365a3b3c7f31b191d363a68da3033e36523a6c1a7034237823a2cfcb1711169624485a48e7f1414516473b9d2a3e645ba403f80ae00fc57b4735852e2232399c55f072616f2397c12d10d6035444d472d85a62662395c92d0532219a245cc7316c5117622e848b11661224452448b8916125c54e445d91462a042488a8e87a30c4c81e8c9287970f447eb83ca827311742e484b9073204e47bb4727885603e2388caeb0c3e295a384c4b9011d1c1625c8be68e0306dc24a86e6842310740ac8011159e147410846e1892631da36fc12312351b2e51c849314391b2619380048a4f056420e85270fbd048e09188cd01aa2242362c42517e51afe35f8b6d019e033451446bf91b221b406a889c8d7b013477b46bb88ea1ed45f846b39f4e3e8205ec0bd02311a9e0b684e08d430b6475d469d93ca2962345c63b0875037606e80ed00511176273845c8d0b0bf4079420f8ca6083a0d2c201034919b6322906e8a1b0e1c28645eb83422d12285c4e50a15101e1fa840682c315940b0439b89620e6a1bdc3e106f5133625c84cc87f31a641fc445f8d32117a0a1c65302851796016881c86a3194c1a843b987da0ee22e5c49f177917262738a628b43175c3c9459d884a22522ccc62d1921165e75a87a083c718b40f145938c523e921e7c4b5079d164631789ca8b1b005c3a640af89de02ba2c5c0471d7d0eae0d387fa84a309441d5454b89de176c20a87328a770c4c2498af08a3f13d407484b91771146e2808a40862f15142a583168a0f1404281c2d91ea1136627f8a40899b03b4196845289931b1440644b38c5a2b3a253c69909e2304a23fc31b089d11de0ac876e88d3031c33644658c5a28ca230c34f0ca6109423d445f89e214ea22eca4d0766298a22dc06d069e194c51e840da0020fcc81943f989da28521f5c395057d0f9e06a844687cb0a5c55e43e3973617845ce406f80de013c04e8cd087bb1eac7cb86be87b7194c23f43ab87d2164439a439f93fa0e4404d424785a601ec7288246872f13ac0b4910886ff0e2c579843501f601240208a4e86c717cc296435d89e6113a1acc47f016612ba1a1c5011d350d0612d82c904f90cfe25985d4867b00f40a542fd8bb2398217dc0e70bf90bce0738152800b175c00242f184be1e9a163c1f30f0a1c4485f856e857718bc24a80d1057618bc068879c8587178416142bb8c062b3a15bc22705750ad66c382b50332017402d83ff0eea1dcc329851702d20b8a15ac4eb09e23df2159c5db000a3d2452742b18f9e1c8c3ab8469056d0a9e16982cd13410a4e02e82fc850b18b481b424f9a220e94687424b995236f2124c019004603ea11dc0f101be21da117c6991d49066e0cc8041032d010e0238043033508b605c8ff084230b34468420f895a0a9a105c4ff0f65074e2928fc10999073e2ec88368383009c11941b194d615f20d7c4ad142506ae51290a314d6356c83441a58fe23b420b5c57d0c420a120b1c3331e1d056e2a88fa882af19ec1ea41478bf62b3a0a1c55b165904ee27685408273009400d80f8825b04b406780d1124104b64a680cd144d048e0918945019a2872091c0cf01a2246a062c835018a125c24c8b16823b016c7f940c5906a03145aa410f882a39b2062c835092a2c7a061cef316d5030606088f911b2121c47340c18182272446740c189263e4a05fc0bf1b3e04a467a40bf826a)) (q (ReplayFast.packedGroup 6 0x391c2018995156e24c453e8ac103e601ec04a83ad0b760dd43468aa709f604e2088c4031182105432d81110a35230631488c1052e260450b8a511752289a460cab70c5226545468931118229f25d7cdb913c12ea6460892092a725244a8895290b30b4449843bd9562123454d4111878a21641de8a010ca6044450748598b5e0a5c55e8af30a47194c088451b878a1724314885914b2292451a8a01144e151c20d851b0a02148c1448ee690b30a5c54689311536106c42c4ba592620a5c4904b999492123451a4111869e06bc3cb8319065200a4088820e9717091422047958f2a29225c3ca8d09262ac25bac63f0c822a522e4c63f0c822a6a059c1530166054209cc4e70b920fb409c4b6f864a0f5223fc4b908a212e423f80dc92bb40344ae4b6d89122a4a5b3c36f06e20d2419c4b27895a0dc40a88153065e0444080463d8c7a2c9a454c8a9092e2a12514cad700da12b451441db895a076a1d9d02f07660db23c9caad0b5e2aaa09fc7e3084a2eec3c9834706ce0db4102813f1a3626c2522ca4514452d9655684931511204607a881105062d56196831b0f4527c64f882cb059225ca4f8c985059e27c2479c42303fe07e447942f380da0bca5a8c22d06b12d363118269095d108e744828701e21e8a062c653069e1e5c0a18825084501de189806d186e0a1406281b3018e01dc2fe89f291e71e8c211c05905050fa621183e889af3af445043db8ca60d3c3cb90b511e60f6c26b847c900b0994402847091830c4c6dc48059d1a0afa313c0ef100913360368653084a0d3c31384cd035e1e5c4604b4b897229325a4c0d505a219c442c8e9d20e12d160f9807b1ad92cb616782d3122d2c9e31f8641152d2c660aa8184962f256c5e54b0d932a29f46dc893095ff2bcc57bc297141d2bce5008713853622c219ec4f50e2603a40e2819d067a065a578c6290d0e1c8414b8a59130201a450542b782b20ada574c0f7050510e621c87ce957f26541658a6e956b265416989309397272c1434aa18e5e03f40004a8f89520ea252bcf0d147d1f6e3ed8a5705a62482353c4e50d4d29ae169908490a718dc335826508e22efc0fc81ff01b620e44294321864219da531c0b701f5293e1958a4e82d708040b549fd8afa27f42274a5784de0b3c3ed4a4f89623e1c2be89fd885210ac4fe4a4789620ea2521c5db0f7e03840d54a39865601b425c875d0aaa10a47484a338c524222061cef3018614145a94a2986d6049c599808307990ebe31085430d0e299472386c7044e0ebc50546f58dea2cbc24c88d6944b285c52c8375147d285616782c90fb603cc4cf4a139f922e124fec20303f600a24f2c5d71095275e2cd89d690b7072442d48498392054a2bec57d0b02187c424416b8afa05ac2aa855701ed275e06e8a1882f735e46f2817b1c05273619584b91399251e8158946939b27fc2bc861f0aae1e4a4e5c0c7050927264ff83310f7e15e42ab80dc935b128c05449a586260a124ccc37520a1216616880d509651f8e25c8bcb10b22932131c41b0a02098c5ff8c03018e04143f148d18a0201b481886890e8206cc3b0840302a2234483f497d89ca1a0a4aecb4d16c904ee25a81c90275256e21384e7128b1a9c05a84e0925b0cec79e491f89b619fc31249159d960daa433c0ab06d503de07b886691eb0ccc228844f063e0372199c4f30852166c06e833308ad223e447888d0922286a447c489092e223a468c33b020a11ba460c31b005122ae4558b53092223da455c499091a239244ec4a50baa026c445c34b20fd21de25283a890cf038c014485b8baa150223bc4210a0a11da42cc31b01b9215625f83a8905b01b407484b916051dae0aa876a84772efc1328e8903f207fc31b866b045a214c416823b0ab2038c06d87fa90a708b485048498d02113a3fdc2651d1207fc7478bbf016a03ea158c2cd05b2284427f815905611f7e24e86c48f870b4c51d44a781ea1fec79c415d85b2391c3908ebb09f61f7c0aa815c8753071c253845e874717b404d424b8bda3b7c1fa87bc83af0564586412981461f0a02bc24b0252015c0eb83a30752332241ecd2d0252374a3fdc0f5115515ce5d2821e849f0a141278572802b00543fd4449802a11223cec0150f391df600a877c886b005421a4793802a1e4a107c015041d037600a80dc873f00541cf44a7802a129a0d8c0150361042e00a810a845b00541164839802a21da416c015111508ee00a823a9047005479347d7802a1f5a1d8c0150761207600a8fc29033005487c4803802a3e0236cc0150db106ae00a81aa8fd300544e64431802a10c23e4c01513f91ea600a88c08f47005441e478b802a2bfa3b1c01516311d0e00a90168d7b005484f469f802a356a1e7c015079d181600a87628bf300546c34063802a018a04dc0150135175600a8e4a80530054014459b802a390217ec41b0912273a0b0c2fd02c10cd631f841b04be20c419a452b8bfe324a294c3130a7617e42fd878b0ad914566118f9e8783097c320871c854b078c13e406180c20972136c26d057a1d0a08fc3ff023d09b62ec838b00a617342ac877482e32dd456f861f02e1093e0f680c7178105c6274838b00a605c426f420d802a10d42948028837b189409ac0150549026606d8073802a09b202ec22100e5016e18f835c80b30054078885880af) (ReplayFast.packedGroup 6 0x6de0db83bf82720b7614c8209841223f20dbc11102b606dc24288ab084a0986329834f06b22d3414141b782b618a413082dd156206dc56384fb20622a6c1d7c49f08c10b7614c82618b0618a445887eb120623f447b86410a8e0b7413088e485bb1a243e7869b0dd240c4280810d0cda068c0dc8289051e0b7472c83e908dd056e088862902b612140ee831504c2125c59d8b350b5e151c3388b390476194c1a78acb169a0f04141841906b109860888629120623f42d7868712021c841df415b8cbe0d6c1d781110c5209845588ac1116204e455b81b7019e0c4461b8ac708ca0a140ad8a7d080613ec20c841d061e08ec329834f154a120c55384e90d7509861ad81110c52190414c890311fa16bc343826112021c8447283bf847622f40348882875f04441ad865f0c761a6431483af1162240c47e85af0622098448088c711ca105427784a5047614dc45e84fb0a050ebe0678299158204e455b82850622056c18783bf14f90d6e435829912610c5654684971161026604c8bbe85fb07243e0424f863a1e8a107c34f0a4606bc05581b58da6194c1a7879701d6083c41c8ff51b05036e088862901b625944988967129a25b424986410a8e19c418889410a46255c20d814385fa095c72c40db822218a40a186d31c86172406d8b2f151a2c740da8507159506d64dc8b3b0d121f3c33786eb105e20ac1328bbf08e23a3c06381550a0219b481881850e820f7c2f381b5037201ec78340db82221b4c2e486290ce20d6c31486710e3219bc37f85830da6056c2e4826116b227142a380db00d22b4206dc06d04ca2efc12780db061e01cc1a4836a828701b4088862902862a3459a8b3b0a8e19c438c8315069e12b442981af15960c3c1e08c47083207b47f5821f07e2403a18ac629165e100c72189a71639050e0888315069e148c0d780eb06723fd40a143158222390c2e486290ce20c541adcb9316be20d412b82fc862b03ac2e484030b0618a41308b5316b21d0461b831109f606cc57d840f062a031c06d84b30832091427484db070e0cee3d18072862b01b414181530c2e18841ad900081d707fc07543118626277c0f689ca84c318a4338875908360bf44a882570192034c72c88310a9e1534428884d03ab16c4355866282b717243148ab7153620d420d867104ae273a088c11103aa3a02088c1d502b6004c0e68a4f0222193c19784bf00da09820adc31102b62d3c04581d50026293c0888921142e2604513807b154212fc83f86d3051640bc51a84e5091228946b943118fb6075400981111402294418884ed0516283a188c1d5140204445138a0f0da628d4244833a83ab1f6c0ea428b897e2f220eac2970e26075400984b1022213b45e4426183922124059810082b7080c0ad42258d32072405741dd8b4a2c7424b88e483ab044432d86d0830722a42498499114504fe09f8b6d150904fe249848d1501004e088813f00260cac0c183e71401060e09f83af002704fc08883e51402004c1938b4f0bb620ec1018a29141d004e1f28a49027e1f6c52c8a171402289c2498921022218a434486710d0e1a6c33787610eb21b5c14c889b00da004c52a81d5146a12b4593907f06e206cc817830f158e110478684fb1302106451f84cb00f605540c141d58c5219c43ac841b101232cc187828b125a0daa009ca010c822964403880b0aca18a42c186d30b62260451a86c308362024603830f062a0c440649119002607b40ea8261044a153c0ee43e587ca25644b5c297170d256608886d1852e1b444ac829b061e2b644584959951a24c4468c0d505091b4654689311536035400f43e7853238fc56b889a827f1f6c1f38a010c8229240e6813f022218a414c8e3f11361b4c51a8b9911a119de5c085af170911b625c8ad687cf0f9414b83c5027e18a456086710e32044414d88b109722b5c1878c4703e6265209fc13f03df07bc0e6413f878a044409f8a271492124c3ed833b9402190431486890ce21d843ac829911361b4c0368a35106a106c404828b061e11b419d836a827f0f1432d813f07cb0b447ca413f8c5219c414b8759151a24c409f856b07cd0ef64b585af12cd0ebe195829715e612e44e6868113f907be1f285af201507864fc849313e904e655b85af1579044608881390bb607844e48afe83c3044409c83270cee20ec20a8b4f03da18a43ed81e11302296452a8fc7075d07867ca8297027f18a45588a8d09262d2209cc11103de04e420186290fb604fc4c08a171242289436841398656109c27381391f0e237c14e413f865618cc1de849f084a3b3c03c857d03c204fc57f43bd949e0a5c1de46db965a25ca330c4bf18d1146e7fa8f64883f124c1d6c489145907be2ea87db0112100c3148ff503de0a5c4c08a59142e289c4908a491b7201ec249830f15421d042808a35035e12b41a78fc71af907be3ed86290d361b5c4ca8b0d1402205c5588a8d126229f440d83bd06220c5414d849301aa256403d88b116922b3c0dc84ad00da07bc20f8661199904461d681110fb6100c20a878d0c520ef414b8a49146a2e644d343bd8c522ac454d83bd134d0eb6088863b0fb6100c31486870d36391c36d851b1302296450b8a51124236e403d856b075a025451285bb176604e228dc629022218ec14b851a91832c2c5d789668a371f6c34d86db0d0e))) (q (q (ReplayFast.packedGroup 6 0xc6c7c3834307820b4c3954343802631ec2b785ff068624bc169899286873f54169896312aa0d0c434415d8cae05721edc54707b51036492829910c50fa61118b1b184631dc57c80c5168d0f6e20d8a9913850f0643f829913210e66009893f0a2a252a19ac30d0c2a16a2107c653069e109424f84ae8193069406441dd836e3e1a0aec0f3090a0f6c060406580da0192064c0c901d60984012815d066a072408c8c870c76083a0aec0c90f8a004c0ae85c91c861f520aec8530c521d94009863b03aa3c841f340c982ba03240ee82058c7608120eac399151903260ae863b0026032437a87d482bb18ec009815d03aa1f541e088aa83ab05740f5863b00261f5424288ab03aa2fca1f3c9d917122ac40348ae086b30ea43fd433590a60b8c42740f781ee1d8c143416384ce03dc0b187a2865b38840958e16862f0d242ad80250ca60c5c819842f20020ffc86643178ca6103436942fb87e6400216ec5430c423f442b742618f460c5a107c485040b004c3ea41eb8c4610ac214807283ab0cb418d87a3036e15740fc8213046e07aa0dbc32d063603dc2cd87ec836b08141b34111869e194c21283591775032e16582cf1415004e06581a5022206d442a80cb034a04440d88012836b098406540f181e206da065c1b50272032c00981d5077a0ea425f82dc836b032c00981b502222154065801315fe06d600d80d3078208ec12787fa8197032c0da801301e62afa0dacab50025032e00980cb036a083c0d8806d01ce1fdc0ff81c505f600e603284f70071083e00983bd03ab0b4c0ea85af13c106d60658335041e004c0da81b181e606c2107c11100261f141078e4301a609942388bbf013207b474780c715b6031419d83df154625b416989ea87bf250416989aa8677253416989b8866b0f140658013066a2b8c132833b17f6259a19dc2d313c10cd616589e08623258416989d485eb0bd449b82d313350bd616582cd121d083e3e2820e84af26d4169894883ab0b4c4f341b1942a056e50582cb1301032e06580f300260a6444182cb1179041643f82cb1171036e2f890cc81a7034c49d82cb1225034e16682d3133d032e009829910d60b4c44140c9894a01de1a786530f2e01da032c1c500c903162ad8349063210cc4134077969a3a2414181ff16a1006e34c801b038e23cc20a8e7506920c642f890768073071404389f2802703141888077158200e455b85470192004c500882d156e18a45468b870d3619cc33786dd0d9a1bf432c8fef146610f42b59070819301dc01c8ab702722b0418880c501922fec47986170c420cec1a4849b0b45032603b8039018a04e41888ab10c5224c406d86271d6213343438aa714de13f454d4039862201dc56080c5034a004c28f8b870a3e2a340d28a010aca205c40d86290d3619bc36e86fd0cb207140648441088628cc01c80cb05ea153c2a481d48193147c54681a5140201b4301841b153612b42fe80b3018e0394142827d061e07b40d840778192031441680c5062203241f3810502b618a41e2865b052e292451380d3146a148c3698a17080601da069c629066a034a082c3e701920c440628105036b2fec13480e700da07140da80bd817a052a082cbfb04ae2044073806d0c8218a433b8b4309261a1c3af81c505f6052c1ef8105083611ac418876e87cf069418880c901e62bc21f2c49313b1034e0798a0a81930c44062811107ce03243e280da8193044406287c506220f9c33b8b430222031407580c907be034c0a1c14301350d6e256806d15ae41fc0ed8293062f1b640118072828712b4207888a81a712b4314869b0dba124c03683e5080630dc0d9841702a60fbc06381af061e3efa064c3e7077a0c4433b81110c521a1c363835b0926190420d83e90742050c5678c6105ea034c0648567109a0c5c5c743e98836044418883e70cee124c32086570c523a1c0a1908b0c022e4c6598b8e87cf069408841438c52050a1f2c06d15ae076c19c4311862222740624399967626e40348aca86230314127c4bf039201b43e040c5849e0314579424f818a2bda0adc297039903160ad88110189092625884a6818b197c57f824f049209840ad862906222b0409c8ab70a8e03142ef8a6506772b040798995044e29ba188c15b04c2092412786f50532240c47e820906220d3c06288c70bbe232c47983730632156c4d8424f95fe1724130862906760a645608ab7049e2a6a19dc629120623f4472824f8a8e050e20d81430ce1092632f815b10ee0cec1278249067709840ad833b07ca0e6447e43e58676056c1308299156e0e6631b869917420584171435b90ae20fc428433b84c2077419d8299120623f418888c686772b0455b831114f9006e27881c711e6009400d85dd010e2e9c766819884c3069457f424f8e9622c2124c299053628020d2c2011d1205ae310826704d21a7c54540f1976e3b440d280f1049d056e088815b04920cac0b5424982b604440dbcbb71da2069412482690d3d0576212849f04c1056e1ad811102b618a40db869907820e6419d815d14de2a6c23b8aa6867712c463e859d0d8a038c18d833a87bf2d642d78b5c82bb04440ad81b7078205721ccc4b1149a2f9c213850b162e0c6c1cc415d853218a445e815d0d0d0f0627684b10d3218dc75284710bba07e40ff859b1d9105760ae8c8111dd) (ReplayFast.packedGroup 6 0x4de03988111d12036c31b82870c3a185c3108267007e09042388233043601ac64e816b0c4616dc25786790d0217640da8115098603040eb85bd0bbe0b8c176804d036604dc211c7a509c104de06084c3185e04dc5538ac50c7a082c3c941379c2e38846e98de7026e38920ebc12705fe0e3c20b8366836b18843118347055613f41b2830c80e7036c03585bf1d120a1c3c78b550c6e187430b862104ce00fc12084710466086c31181d7089e01cc5268681095e06d418683450ae506d609381b486bf004c14fc3e3101e38ca0ebce890c2e327406d806b0b7e0454143878f16aa18dc30e862104ce00fc1208471043605ac311848506be112c186837303ae17bc14f8013054e0f8c211850d0bba1e442e488cb16b62e0c8618b90884714e44658b96853f3a2406d8637050e187430b862104ce00fc120847102d6327410d806b0b7e1e3c5aa84850c460d7c18681d70bde112c13784230a1a17743c8846107c63874706829f1c4d075e1c9842303ae0ef431480d30186082486f86768847173c0ebc97116c6241c5628aef171a075c5bf42418692142a07bc63d0b861ab420d82411379036e744826901ee204421180db0acd107e17f882306d10e761c0838d07390dfe4f78b9d15de2b1464b8b3e81b7185c64e86230692209406d84c306da0dbc18c820f87e6105a06dc3a301b503de7448617193a072c10f856708e23a24133823302d61884107811501ee130c20f815d01620db41b8834d0b3e105c618801b054e239c45f88b311f216e428340f78ace3a2413382690c42188c07b8b5506920dac412830d1fea08461f98389082d083e2b384711d1205ac13486210c2e188c14380c7041e0d3c20f815d20660dac2ef80db0bda105c1bf821110d622c458088bc842305742f8829914de2ac45538a8d042224c22f8caef12e22c0456245e78a9a173e06984648b932d845618cb5120911863148e7108c21ec22dfce89050e0aac24f878e8b5b176425745a58abe17722cec2cb0eca225a263c9e1098e2ada2c4c4ff017d131e59a8b93192e2b8a170c4c705c10a9e3e382a7127915c631d82f585ea1f522b7c6411e4114e629c8ac28adb0b8c652456b81a61f52166c629059a39c20a0c1410905159e744821f04ce08520a0c14108f5157617181cb19490e762df80250739156e0738b02878338c471985bb1c3d0bd61e089dd05e915561c6809a8a9f0f3453f8057116514e65ca896f15da14e45be454d920e038c05f454b91ce141447845398c563212295c83d065914a63d18ae887a713cc1e9450b84361f62281c38904c111be2378cfd0b0e340a27ec38f013512be00585ce894f129c2f9800b0abe39fa253c1350b9d01260248a62893737cc6f18d710f0e344a237c5890ff90ed61da9038809b0134148828d1b6d01366058e0e8043008402644658c7a1f52166c7b104461b3c22382cd0ce11186069868888b718dc132877c865b374c70b829106590d762ad90e90b4d053e141814f04d2046218fc6a9054102f605e828282c70a4409540e396c614145bf407389e607ac1ae8451063e038c0b18072888317c47fa8538887b089c4dd44379d120a0c0238e6e883f118414343d18a8a0f42206c571066213cc2ed875b1e923eaa1f4c63f091a1f521eecb57131d0f6e5308a6714d20aa452f41478a56051a1ccc4e711bd043e2ed84bf169e0c9c2a58415021e049c78d8368806b108401a4359883e286c2468a1e8667176c1988aeb086e0cca1a1c5470ada16b43324321866220da18bcadb05890bce446849311250b5627688de858f262463b898c825b1cbc09688d68557185c5a683470f45058e31181628133099404c42a9892614a213dc2cf058d04ee34c813a84af199c44a41f58cea238a0e8c5550641057631487aa828f18bc13d41058cd62072078c5f7028d032605683dc806b18bc325401b803603ac130807d006a121400d80c9038a0bca064c035090a032400d87c500da0bf43d982d3128e124c2468942806b006c0758261006a01f62ad845a806b006c075806d006a01de0738038806b006c07580c904c206943e2844101a6004c32e87b10446009c1328471177e42d40f680c715b600d406289dd07d20e644a882d3136d00d612b895312a20b4c4e0401b8036121403b801b090a032432b8035081a0ea440880c0806b006c242826508e23a3c01a835902b900d62388bbf016a1d8c24280f515b60c6c526401b887a23cc18b843d08ca03c400d88f306920d0c01382390ab603240098657022a130c237849b1c4200d403e823d1c12277410b86390b5101f62a3862900fa262c43889850c7e106c51782a91a5d01f631486410532197443c87b107b61eba01ace211ba600d41008105053226441658a68806b05dc13782871c1208f40e881f50df60b541558de70f4a06347028d7b024a068401a807c8937170c1658a61053222d2237d0c9059622ec14c8a6c88cb204421e446180921e3a166c461059a1cb2230c9350596242a220c63f0c82262c1698928822b1c945108114887b03241a1840c87830f0416982cb1271103621e82d30596103221ec43d130a0b34484443d887a0b3414c8872887b0a6442e43c1933a0b34488434384ca3b441a1801b01e50d0e0648265177e11c474780b500e608ec0f68ed100261fec0f5863b0cba1ec43d787850ebe)) (q (ReplayFast.packedGroup 6 0xb3411984af0cf202ea166c2170b510ae61a2809a84a31ccc3ba820c81bf18ec32e87b10f5e1e141118e4701bd09061c48798847b157c2de40df81be3024509869083ab004c1f381d5098e14ec4ee8b0e84372dec26e40bf817e27ba108c78b04173d241e641919cc612041b341898f9e25c43e18b968227004c2b840df966a31dc5b840bf92e22e6c5bf8b8d05a6190c86540b196262e5c5cd83d1167d021673887b10faa0cec1ef851513c232fc4b3400f807e09fc0fc820103fe07b431b821d042e003c40880df0c0a021433580f3026a044c04d80b1068a02fc2e9836d06de1f5c40183ba817f00fc1a280f3071e19ac408821d04fe031c31b84c30d2e327430a8bef061a36241b084010312171465880bf183d062606382c5116e062405f40db91c22ffc46940b181e6026c1c780df022604d43358637068e08b41a881090c4a0c34058836f00c611f2058c30f1d5e037c089866b018e18dc242847306c210042ef81910b8a32c405883bf120e2dfc2c48b8c8163036c73880b081b71ec43c2822301b5064606388b705ae084434987cf0446111c59f40b18042241a042c03f001e18144088217043a080431b8c49010a045410585d301820d4c0c880b105c60134458419183221e6c04d834503160db41b7841f0bba0c0c40185bc82c714443b68dd11c3e058c70a420b810a00fc00786051022130c64e8615041613ac2b6809b0f4a0e34270420b807e003c40880850986327434b8115042e031c6c482e301860b7c54d8ab1182e2a3205fc2d7017d075e0c585dc810b00fc007860501be08741a38109010a0db41b78319082e0fc440041098aaa1f22042c485007e07fc10081f9001e037c62482170c0a0d4411683471d5e087413f863702120b8c0ba818b010e072c17681b3010a17bc00985dd07c60de460f40858cce04d404286250bbe18e41df8b7f04162e32042c13501090426242803f042e003c302835103fe07e411683471d5e312406f8811043a09fc063820103da18dc15682e302ea062c04381cb183e177409a81090c49072e33d82eb0331042631c8613094e02140848e690bbe39c40d981cb1706082c5b941cb97362cfc1e88b1283170c643c5836a82131ec4111878509fa0c3418780db8aea111c59a408589fa16f2007c03f043a031c0fc820103fe003c3b185290b1a02e405a80850316036c7a982d705ca026c1fa83fb099602fa06dc55d007e31240c58085001e1d8c05a80b9040216340fc81ff0a52085c10e80c703da18dc13784c301820d4c295859501b60424093879f099504261a6809a81b703042618407039604243ae830f01b504261a685590211072e28880130a72203c1e0418b810a0d2c04d41379d0e0efc4b8824713dd021601f800f040207e40ff8529043a02141b6836f0f160ce2042c03f001e1d8c05c81f903fe14a410e8201010a130c34b81370396144417682e300c61fec1368866826f00fc0fc81ff001e14a40428763016a02e4100858d043a04dc3fd8f5305ae0b9404d818b0722132a0c5c0c7017f030c05f88e511ae2ffc47b4137807e07e40ff800f0a5202142ae84c2810b121401f800f0ec602d405c82010b1a07e40ff8529042e087406384ab02ba021409b86130c7211cc0c5830f06c23b2c62981d70ff63d4c2ec82d701360e1429685df042227bc34987cf04461a2422382d3129d08461df8ed483af07b406d418b807e085c100800f0ec6163405c808503f207fc294815d016a3d2410e827f03da0dac20181d703160b147a9822105ae0b943c5821113de086c743809512ca13644af421b8042126c47f88c906262362108c3bf00423cdc24d418b9892062c4b88b3f16fe2bbc48387011719075e05a88330e1e314c1da8391082d062e2308013095e1764731841707e616f209bc03f042e080400787630b1a02e404281f903fe14a42558485016a087431b848309f6062c09b8f5305ae018c04d836b0a1e0c3c0eb89ef12e22cfc5358b7e83af0efc3e541b5853204e209bc775043a312408582e114c6158c2e6867901ef0b8c17640db81b603dc1538285167d03de06982851685036e16682a7050a39f459b40858ca6169c24183ff0ee5003e01f821d04fe07fc31b802501f607ac18d800f0ba60db41a380da801f00fc0ff802501f60c6c0f58217043a09fc31b84b7093e045406d836b00e6195400780851d1a04d4186400f807e07fc01280fb093e12dc10b81eb063618dc13f821d01b60dac0398655022a112c2428201001e19ac45b86250f221e2c2d240db8692049c183865505c21892007c02501f60c6c10b821d06d601cc32a8085061a157c7fa895b03da036c0d980f700260a9c1f1800e81b7087406d40f78a2215c41f1880f1c6d036e28880db0026153206dc5110bcd0216177830b07da18947c282b9010a0b6c128837880e7009441c85a706ba084419a400f8b72203c00787cf0fa628ec37b8525170500fe03988111d12036c31b82870c3a185c3108267007e0904238823304360bbc64e8623018e09bc09b85ef036a045426180c101ee13ac0b58e171c6a374c704832d0e6204947158e05024e108a07bc0c1098617bc288835f0182130c2f78e351c4238241f18465047a03da0dac1371d12036c31b82870c3a185c3108267007e086c0358623068e0aac1b2830d073a15ca0b5c01306fd) (q (ReplayFast.packedGroup 6 0x100c02b403b84ca0afc1608c2700760542024c04d001e2efc0068099004e07f4075822d00b201cc1a3855f072626c403681db0092200c1aa84cb16f21cca039c099177e0d1c2af8393136203ac013822d004a01b40ed804906aa04f41064059801e003404c847103fa03ac02c806b8632140c1084059801e099400681fd013200940b782c105ae08ec02685d30f8a23540ae80bf001a003c0fe80eb0116099404c8025068e05bc16086370abe199c5df8027045a189431c823b009a174c3e288d502ba01b40428e87077a076c0d7804905ca100c187817b1b7219dc27f89d080af030c7a8869114821f3c4b283110f862762026c00d09821f1400788d502ba2efc2568485018e11c40f680990abe009401381fd04ca199c075806d0c6e085c02b86790bb2052416b809b068a013432a845b0e8e18940b7836b08320b142018221017e057431d80df1d0e0ef406180950b2e29043e889cf1365015e2af80270cce18dc02b809b0f220d141c7818b0a5a13e42f6865508b5015e2af8025004e099416080570caa116c0b74057869201361d185a68043157c257400f801a03ac036800f038a039c2fe8038801f0034036800f009a053c242800f009a00343e281a50506185c64e815d0c460a1c0f680eb04c2157c012806d042e312401082410d0202f40d9814502da0b9410d809b0a220d141c78edf061a0c3c02b82a7101e0b7c64d8ab280af057431d856b077a034c74382470d361b745c589b8809b0a0c30b8623001a03ac1308347095a11ec024c0eb00c60d6a007c00d01d6098400780491892013404d8345071e41fc401823c809b0b8c0a44049801e0034075826100da19e4010c55f042e312401085d106920bfc184807306d5008601280271892129a007c00d01d60984013823301360034075826100da0e3c11e85ed0acd0036006863700422edc1438283177e07e40ff861d0c2e003c03587a3007e327408a80830092013418c8415079a0e0404d404d807e1a642ee868300ae13940f68699090a14cc17682d7043a0be408980ba80930084006828703fe2efc141803f0c2e32745db81f900d6003c08a87a304d2188c02c804d0092015e04d821d068a104c1b7404d87261a9a024c48502e6015c02482d70176013410e82f88093121434c804905d9015e31d856b00ae082202cc6210c2e0d241d185a2809306cc59f890712e22dfc3738aee8043012410081f9001a18dc01084f100b20874055803f013608bc1a281d68157071c5d081ff0d3218dc3338257007e1a54043809b14f617541c782bd1cea0ad411e402180920874010404d894a14bc299804d09ba02ea026c4a50a5e14cc26e80e30099015e06981b50b25013659f8ac5091625c2010c04903fe00340fc806b01f602d47a4827f086e08040f6804d0ff60b041628257013608842ea80ab0e3e0dac0ae83f5069a0b94010805710da221404a88c880af0124100800d03f201ac13f84370d323d2402687fb04ae07fc07d80b5058a1754055871f0582026c1b583f5069a0b9401081ed0c6e19ac1fd80b707fa14b41b884a502ba0884063863b04120dc424280c08043008402b8e86818319743d8878504460b744a988c5012a21fa05bc6810b8e3b1c32a80b6809b01240ff800d03f201ac07d8201009a030434c82e305da14c42d9809a8183009434c85d506e214dc2778338809b012410b81ff001a07e403580fb017202d410080c1021203dc26e804c81ef1a6429980f682131a6429780f6809b129438f8655090a3d2407d802504fe10dc0f680c70c6e04241728535013604ac026833904ae158c2f783e306f202da026c36b07ea0f342a782df0a96015c743804c82571c7c32a80fb004a18dc095833904ae158c00982ad016d04ae0ae836b07ea0f3409b85ce8213129438f848502ba07b434c82ed0a7a0b5c20a812b021202ea095c15d026e1182084c1370041030602481ff001a07e403580fb05c6129424281f900d6080438f815d042e031c34c82ed0a5e14d4299809b10660d341b585a7061e17b400d82a701630a1458f894f165611dc566406b89da06dc0f58baa809318dc7448621001a188c133847103ba185c30e803f14c601ac02480b10baa0dc2058c47105c602c205dc2a710da152c47888b311b2149c45f40b1801a11c431b8e890c42188c13381dd0c2e187401f8a6300d6012434c82ed0a6a026c1b5834d0acd01362e780b0807f0b8c5d0400f894a0aaa006c00f177e0b8c0078109022a0a0c30b8c9d007e07fc3d18bbf040209bc006881102560ae4261821718920132006c00f021204541418617193a00fc0ff87a30c462efc10081f904de08cc05d812b042a0874026800d05260d141b88453082e03042868162809b08741b6800d0636030402688ad0a5504ae1a482170fb102ee00781090506185c64e862309862d5422a867b017504260078bbf05c600fc0fc820103fe003c1418bbf0f4609a415582db0c2e188413782cd02ea0b3411c8c9d093e121410a810902d608742f781d507c6389c6c58e231c3a34c414681310255075673887b10e4618ec0f6821d05de3ffc27b81d485df0d1c043831913620ee41b541758c4208cc12084af0d0244241cf8174859b0d1c16642db8c2e188417782e3193a127c16d816a85df185c31082e3193a127c24281ed05b615c41bf42db868e) (ReplayFast.packedGroup 6 0x247a0a9c26d02e1048e0bb81228227044c4b24147828e285a09ec785027905262738b4b0f02226c0738a34828f29241548a26802b005410d413d8626051a095c69909524162080c5df102903ae0808152816f1acc2c9403f838e13c4732400180020034075803f0e9204f409580b701e627c42c9412b807e04f45c3803f00021d24079800d027a27c4095413d80021d2401f800d01d60a5c09e81490c82053e314865d0f6206c4344413d81d60034000803f0e9203cc09bc297028100fe0b580eb001a000409b803f075212145008995059e164a01fca47052e19041d48485038e13c401f814f0cba1ec41118757027905ae00081638c66199c2eb869482bb0c3c88c413d947e285c513813d14b1053e07981c709e205a471e8a7a829313d446f851f21cd051652b8a268283056c096413da20e11a463b4137838e18cc34a86190afe3d140fa41338166211a08ac97905a6246a078ca2718ee28fa000c115001a03ac00087db025a25ac14b87d5151a24c406a80f0825b289c524856f140103de0c1829905e500063a48115001a03ac3ed80010b261214099829706290006075800d0e9204543ed8089144e24844c08a1700f6164c0008485091203dc51a400181fa04b4000413182620b44167890a8267072403687c101ef072403685fd016603dc0108019020104c64ba82d3123104ae0758592822b045405bc485016d04a609482d1059e2172094c86f05a6217a089c2d30225045600680eb0fb6164a089c2d112f5042614b8a7c820b194c08240fb8716073c1b183f3079503de28d8f4c803b1a6400e40eb8e92004a073c48f215d038e33381bc817b02f44d140df89462eea069ce452169031631486710faa1d642fd863f0c82110c54040c18c3e14b205fc321081902f605e8499091a21e205ec87d092226fa05dc5a1002502de195857c816318ac3a740ab9db63eaa039c13500e600a204cc7e714cd022e2ac9114810b0064010407d82d213ac219839309c101de59e843d159901ce0e08240806300c40944059841e0dba02bc305068a0d8a01dcedf0a25009e20a85d91cd900963338752803b19a44be401b8c5639ea007c3ef082d0036006800f097e01b407582fd0baa0d6a007c00d0f8a006c46a8c19001e03cc04c8471177e00941328e8f02de009c063801d0076004c2438b3f172e2c4c02689a48077015c007801b01e6003446a8c1908e207b401d4057801a1f14007801b01e623542388099004a0994747816f004e007431d86570c52121c042401d801a006c46a800f01e602642388bbf0f8a19ac036863718ba08ec2568347003a004c1b683e30e52201431c82d70d1e06244f7401d801a317400d88d5001e03cc04c8471004a0994747816f004e07b400e803b807601364f782d312e100ee5ce84e3172d009e1c38058803b003462e801b0c761f1446a815d001e03cc042801d00ae0cec16983e4803b00343e2800f003603cc46a823b18ba057431d808504ca11c47478155177e031c344866f0f9e1bac00e82d70c76015c0c085970d1e14743a2401d801a006c00782650132009c11a82be8037003400781a501d60984036801b0ab600ec28687c50ba6013400e800d00da159a026c1ed06fe004c31d82f50026131c069804909c639f41898b3a803b0034075826100da006c2ad803b0a1a009c21a81a5001e1f1400e807d16ce0a0c14e83b309961e943e0403b801a006c2e987c5034a01b42ad800f00e607b41bf803b002618ec24382f480770034075826100da006c1a3842f009a0a0c30b803b08f50136006800f01d609842178347034a01cc0f687c500da006c2ad802502e6174c0ae80270c6e076c0d78403061e0c643d484f90bba013417086830c720bac1bf801301160bd2039c00d00da003c075826100363a2400e86170c460a1c2e987c50ab601340b584870a2217bc2e7829e803b188430b8349003a0bec1b7404d80da0d1c0a0803b9cce076a00dc00d09820694007801b0f8a12b4026848503da00ea00dc00d01d60984013801b086a0a1c3fb82e30a1a01b40a4867b128a0c1417f838d21a5006e00684ad00360136075806d00ed006e00681a5001e006c0f684c10f8a121401dc11306fd006e007801a8043085410f401d8692209200dc00d0fee0a1c0638e890f8a0694260815d095a1214075826100da026c1a285670036209415383f3105202c2007c00f001a02642af8025004e23543e280eb00da01342e9801d0042116c1c98655018a2d9c14e820d0d02200c3de4021801a013400e800f00da1e0c01d401d809a003c00680990abe009c5df80eb047608b400e839300e6008415e84e109961a04035c7750a590086012802700421a04128401d801e0034132809901d608ec00e804d08e207b401288d503fa1f140b782c100d60b5c2e9815d017e00940b783470ba601b40ed81af08060c3c172865b02ba022e460804900ae39f4099817d02fe377a02bcb4112c90126583849315e9007602685d3001e003404c855f004a009c075806d0092007422d83930caa0d241b7829d041a1a04401852c803b012402685d3001e2efc238800d013223540fe82650f8a01b408d863704de144401d87c11e2e007404d82c5068a0e3c02c8057101e35e4695831f0bc9015e31d805680b30c64108405785ae14442e9815d0cce13e417485c50802))))) (q (q (q (ReplayFast.packedGroup 6 0xf6c1648688805f06143f44025801a00bc04580250026176432d862b15fe1f6c11283250f1a12e43848ec90e0a11b406180ed0832100c04183d306e61d0472e8b6a805f009432c865b0b5e022c3158099052e00bc5248aff0fb6295451386890a461f3c51a81750512043204cc0250cb6022c2b2893114022a3409c8aff03de0354291801f153500be012856515fe04440f74025801a0094017808b01320a5c0a9878d17310266012802f011603ec558848d0f1a2a6a012c699005e022c0be808b005e18d42798699004900be006802f021205e409b402f805e06440068128805f0034017809902f200bc04c8183027e00340f080b70c56216434486730d361de436686dd0de6035c3f281f3061e30240a44099816e00bc04c808b0bb2003473887b10f5e1d5c7238593022a044c098841d02021884410402f8132022c2ec800d09de08bc094848502fe003407e81290116060422c802f17f105fe34c885a8253022c2c98225025102660da8099034905e614b8794829332245b24099801a02dc31586b301320a5c0bc814919021b2a0a4ca090926281204cc00d0d6618ac05b869b0de61b7433986cd0cde1bf451d877902fe035c04c81e10fca07cc1a0830f181210fc0a441a5801a06920acc15918cd06d600680b7011618ac35981a502fe06d414b82251112217c6408890836b00340d2817f0d66022c315866f0dfa089435988871146227c438886104b607cc06a827c834b39c43d886b3147502de04580b7036a00340a9c62b1ce2054c3d840b7801a02dc0848137052e1e540c8c63b0faa00340b64137970e03ea084c08b001a089457f40fb801a04e42c940b7811602dc006813703220a5c3ca84e90bb218ec73887d50f6e044c37b810901f506463158b87001a18ec73887d50f62216448b8cbf12e504de27485d9003a182c07dc0fb0746073a05bc00d01161acc0c880b7026e06d42c940b7801a022c0d280b7036b12145f341a5801a1acc5c3859283230034359808b0b2612140c88be703010646274850917690606112818083173fb452c418789e612e447a4185846220620bec41509de0c9440684b11f0e1e9c2a084d51e2e0f320bcc6b3122e24642b7891c82a71f6c344410194b604046d54115822a0b4408a82cf121904e642c8a008213187c2af85610e76054c19483b081af24244c78989131a124c3708c6702f22f3a045c565001a035c045810881af285c045cba501ae16bc0be829705a2196c00985b715fe04e440d881702222ac40458a9b0c52140481888411e9e1d041298405099105f65d2803b03da18a4099c2471301022e036808b041e28f2088c1c9049e133409940d7974a00ec0f6811101ae0b4414b829b09c6186c73e801b115e0c3c2a28abb19121a74127848d155d04465d2803b03da18a406b82d1052e0a6c30d8e7d003619c4242830f062618042a28e9d04fa031c0888149149a115c770845317761a0430a817d061e092c0c89025082e22046bb8ad709ad05f655683e9152d05264518a89191204fa088c7a11146052454440d7974a07040be803b03da186c73e801b090a0c3c2ff854501ae2934187803b03da18a481281850222144439f8d7f00f60e9c72e8978830b18a4123897e81af03dc5228c8901ad05f60be82d3130105f601d81ed0c3639f400d8485061e0c4c2a2817d09da1f7c22b8bf3008e10ac12780f882fb288c0bf817d029332241274111893e322408840df86e608842e840d781ae0aa42468a1a81af0eb450f404986ea35d201dc001034a06d432d800d0fb6037c06b81b500920a5c14d8149091a06144508187037a084c4c38a750fc61f34329834f075e00ec81d4187852e061c0f989aa830f006c2a28a78830b037c14b80891262062c4ca414981ae2c1c06b896501be18a40db89d881bf06d4024800d0fb6003450b81cd091a003424281d51302003431481d70cde1be403d8247048628d40f8842501be295482e80630da5037e40386290ce21c6434d86f70dae1a1c723863b0b560c3c0a480df147e031c865899914b6061c0c285e9037208aa0ebc00d1241075624c800d1135073600680d7149106d60e081b50212003450b41b58b2601240da8297035e24c44ca808909722d120dac049001a035c0008aff039a29244908981097213340de807b011228d410985010fc614446bc4049800201240d2c00d078904ce25681328093069402481c10cb604f60848629052e19cc34d8a8d0d9a1b741898fee809304f400680d7009204c424981128093035c0d2813d052e012431486730d9a06d44dc81b7129906d624983130fca263a09ec1a50b260b4473889410f6204f44a641a581ae06bc00680010c5207540e681c11492289c50b849321160c4c20d81a50369075600680d7028d070600687da837b01b410f41b783e6091a06bc00d01ae2bfc09d83f907e201b4807821e81af035c57f413380da17f40998c88836b248450b8db9130106be0068afe834b01b451a84031479062e0f9807b1add062614c829b092227da094c12905320a6c36d41818cae223c14b845c82ff0a6414d849713e905f639a88a281af00340e4806d097e21240598151108e035c3e084790baa0da206bc1c900da054429f841301ad016e214805a82f7162c3da41758c5a20d20b9c64504c505c6322850682db06c43ed416b8cd2) (ReplayFast.packedGroup 6 0x5dc0068fb30d5e1ac435b8f051eaa1aac001802d031a026c2fc81cb07f600cc6fa8dfb009f161c2da80150b6100ce0198c411bee0bdc01bcc291bfd00ce6b182f7185235a2016c02d038a066427584f100be05442568510805b000c027811b1f661ae436086af006e3c540e2805f02a212140a580e5021613ec0bb8087013617e41d083d707f600b46fc8ddb1b3237d420481a7015a0eac0af846303a500b602f81c50296039404383a103260b9c16b811b1f661ae436086af0e0600dc78a8f051ed605dc016803305ee1fbc1db806f06fa119c231874d1bc230fc2a481b10c221dc461c822905e20952019c03300be30cc3c883c906d501be1d082f706fa16dc2dd840b1bd202bc0d2402d8816366a001c11b1f661ad435186b11eaa1abc3818f05038a017c0a884850296039408584fb02ee06ec2f5819f0006364c04d85f907f61d340168d91010e1fbc1db83a10b1e210c1bd400382363ecc35a86a302ee06ec04985eb0d623d543578f05038a017c0a5810b031a026c2fc83fb005a371c6e58dc10fc236a410b8dc91b4a161c001402d805a357c6ab82f718523572016c02d00fe0e946e78dc305ee30a46e6404f82363ecc35a86a30d623d543578f0500be07140a5810b02ee026c1fd83ff009e06a40c6806f0bd6068c6a98db3188236d2037c1cb00de06b46cc8d9b18823542037cded1bd60bdc6148df0809f071404d83ff07f60f5c08d8fb30d6a1a8c3588f550d5e1c0c782805f0296013c0858177037601c40c681cb00de37b46f58def1ac21c2c17b87ef074a178c1be41cb9bfa35ac0168c3d1c0101be027825300de1c2c6b2407182363ecc35a86a302ee06ec0e282ed01360ffc1eb86970cf21ae43608f6b00be052c07280d9009e042c0e580870742073c0e680711b362f846d141cf881637ba0e6c00d051e06ac0dc41c18142028c6cd41b9958a005455b41b78dde3c243788f23015a0eac0af8459036b1314288413982723cec491407b925601ec4c741b180aa01d41f08f4282af19e40ab40ff833a066405a80fe834b03cc11b4191901e01944ae418b83be00341034185891a409a002c327000a154c5a785db06c62e8c20781090415060e0f9800d14050606258808e82f310545b741758f621ebc3ab8e470201000e00186af0d6e1c1c35587ad0b6a16dc00941738bb6393a0b3c3f30be5050e2eb814282a7008c00b8206829f20ec000414989da12d44eb859b0646113a094c41509de20340be81290a2d03a627880e90662281a054c49d0151051e21c868e8287154c257413f827e155c5b441418a92299209fc1d101ba1efa09ecec512e104e679d90bc8243106c3228501024104de1b98e5c825f07cc16782ba8243048409781251976301a090c41b0a4a30443bd81211351039e6038eb701cd04c62808645206230547a841298bb20e1420883ca80af176402b83890619047e3bb8a0d05a224f208ac11513060b2c5064115859e0b244d040d7838a035a089c5010c1103de33d82ec81e3020c1e940c583e6006a061c047040d02de287809a803718ac00d408b8bbe1ef203ecec90e4e023a039c3890051019e061861f016d0196006801480b313ac0b3820c805f0e2418c855f09a100562b28025002a2bfc42a806d105a196432d801303de156402c8073142e289c5248a0100ca28d4256802e80cb019c20d806502e501ce32d8297027a0b3c4ca4059804a00542b28aff0cb607bc42a882d038a196427b8523026e031c02c8a271492280451a906717fd0196280906480b3196c14b8a8d132a2a6c167801e805f0d3c02c9114802b2bfc0128855004a01cc19e8025038a01cc00a81150bfa031c0a3862b052e0f7416781f3003719c4860801a802b03140128073002a0e7c73885930f6203dc0a3401580e6022c0628025038a18ec32e801505da19ec03280c701ca00bc03e80f0802b01cc04580c5004a071416b811309d63bbc0b480e50029044e31d865d0f5e391c3d886910b261cfc07bc2770225022e738808b0f610316012807301e6022c3d881291ce1022e0a38297011501ce57f8073164a0092039caff044a009403981c515fd01ce0398afe8133059406c819680e7009427b813700e6009406b80c50132036409a80fb01ee045418c843104620e8c2d640f780e6031401280d701b204d407d809912ee0c640174073804a031407b80d709ee01b409b80d9026a01cc0298e5703be087a07bc02509ee04dc063813902860452062c099061e03140c580f70d15031601280c5026218ec08a814e818b009427b80c5018e04da062c02501e60264187811f1ce218ec3d8843b0226296204ccaff004a031427b80d7013205040cb8165027d050604c802501ae031406c813f826a03ec04d81098bb20e141f98b328133009427b8137004a035c06280c701b204d404c81390212045209cce7101e31ec4111811301e1031657f802509ee031409bc5fd00c903160628afe82631ee404d40c582120312094c02501e6047e4b58140821312b4036809b0f160422062c115018e031208ac13f052e0d62062c02503620312089c223052e09ec16340578692015a088c4f70f1609e404d40f783060a5c07b410986960da207dcf13186208c401440d781ca17d2061c38b04b902de33384f70716073c56f8169023d02660298e57189206f2045c62b0aca)) (q (ReplayFast.packedGroup 6 0x4264804409d861e1682049c1831571024610981bc80df007c0378295007e23da037c03f001a292200fc03f116201bc048801f1565024614d8090803f00fc037801f131e0b3c048c00d13f1007e01f806f193a194454985d31162007c4fc905f096e01c200fcc9d0ca22a4c2e984850c2e0a0c25b80c7003e01c203bc00d140101be00688b100ee024403785d3193a194404989f7096e2a04097898a812722c403b809100de18ac2e984850d2e024c09089f502620b3c4c4409391da0242037c5d3193a194454a809313f601bc25b8a86812732743288a950ba6185c34b8283096e031c60b8a86812301dc562808d801a01fe032837680ef003450088b100ee0a6c56240779d5e05ec4588a8d15362804037c4950a02191463a80610446049462b4061843231d202cc1af120d00fe0d7803f0e3e241a027c4b117ce04a201fc00d15fe1c7c562871f05320a5401dc00d14b9009606780cd13e9007601e80fe800b260400e8a0b004a289c0028a3f00fe18a450082d904be1dfc52c803f14921e5401d403f8c52001451f8981003a282c50082d904be1dfc52c80cb00fe058c64089208077154c2eb863b0076013c030865c803b00fc03f801d14b2154c2eb8025144e001451f841d1402058c3208a490f2a00ec32e80bb061e05143aa8e470ed2040201fc98100fe007452c85d70cd618cc3148921007e1a64752817300de285c0f6824680871b24000403f804a1e543ed892100fe289c0028a3f1402190401f87b10cba2c4405d403f930218a465f401d804a18a42db8013003a1e5450086410cba1ec44c080f3197e248200ec66b00fe18cc314869902e6285c00081ed003a13c40998920803b01fc319866b0d3205cc00e87db000a28fc57f8ba1151e00fc16b876b14690076002807f0c6619ac34c8173142e00945138a3f083a18a472f84fb0a0a023451a4005803a004c002804309ca164c57f848502fd010e002801d0026009409640058fb6056c02c8a4909ca00740098025144e001403f800102d21c540218a350d4a031c1cb4059803a14640b6401d80fe175c0128a27000a0004319898100b228d4244841b03f6080c21a801d00ee164a00ec0cb0fb600745f74059816e01fc0028a17130200040f6862903f6080c02c8247124102360958afe80ef3184030c30f01750016030838b000a01fa030c025144e01843ca8497044a226a030c01300fe18a403b80611242023473840618bb619a4319869500c101de52c8025144e282c5008c97130100ee20e8174804b01fc049892100ee285c4c087db007600940f68091149218a40fd82030b360cac2d08a5907d2025451a8221044e172c24f839914162b743108316804b024c0128a51012f0cac05d409380ee0cf457f409180fe01dc0008aff03f6080c0a4407780ee01fe00a8a5080ef0cc40498a49012e01dc1598a3f00fe024204bc82d15fd024e04980e915fd024e054810f15fd01de04980770662293425a8afe812701dc57f80bf0662176c27984b501da016c041c0831f5501de4908077012328d44d68afe80ef292403b8331017618a431f865d011b1ec465f898080ff18fc19880bb0386061420183731d2d01de246878d146901d602080b5031a03e2038c00d143e01c454282951832233a038cb31150a0a5c0068a1e80df13bc278803a80cf03f407c80b9089d018603380f280bf3ed452e40558c8e0b64865404f8e722842022c5ef072a12ba01bc44d13a500ce00c87fe8007018c001402d80260f8a001c10b038a000c016806d203633c46778ced07b20bdc2fc8cf919ee30a42c381f70e7a019435585b4805b17e403680370066013c3788f3f076e11643f786a3008a02941f082f700aa406c03a8003005a0dac187805f012e06840308ce480bf116412785830e1a3cfc036882d1832017c5bb8c29049a2c8a02fc459005a07143e084850c92160c085811b1a623394237858508c6085c1ca821519f634240f385bd01e6004c03b82a104e21662027c045014a00cc01b83e105ee01b400181c5023605dc77481a1009e12b4016814b0ece33940c68cc5074a017c79f80619852338a02fc7510815013e80d907e808b00cc01b83e105ee0154036901b0006026c1ff8d2900be1bc402284ad20fd011608d8177011a1464036807502160714016814b19ba068402781bb05ce027c022818d1995017e79f8c291a4d0116036901b038a01140cc84eb0a2101165e38193008a0daa027cd29038a046c0bb82ed1a1a144433c825300c23b740f4809f1a0a332c064818d19d500de036901b0006345c052806d0066000c08d817701360fec01b81bb011a06842908cd91a3211d4016403787f6029403681c5006e00b423a907e806f1bb41fd83ff1a3a046c0bb815115aa336425f84ad034206dc288870b19d205a412982e31a1500ce001810b006601b480d8d14806700dc001810b023605dc03684ad0da6347c69087750a42349404680330de100de036802d0006042c08d817700da347c66d80a5034206ec37880330bf23492019c717001a013c69140038006017c01684ad08f241fa016c1190f12005c01c400380be042c0e281770296039400180910142027405181c11bf2359c0c68087013637741d083fb07fe37dc70082f7006e1cdc7848fbd18720df415185b70b7608dc6f44003838a017c0a5810b0236) (ReplayFast.packedGroup 6 0x524059402d800a00b401dc065156d00b632b80ff10aa00b407989f1005a21544168033970e0812016c06d038a010c2eb82030356036440f8038800b0a5c002400f801e0db2013ce5d1ff6182200dc02d01c500660168694802700b4342400191da003400080f90031000600980010119004e01d80128033176c0008027064a13cc227808f00ce187c19b40138192000601980270032014c012832509e61e3425c870901de113c06384190082176c2ec86b300021acc525869b0d0e19bc33886f30e421bf4009804b0036011c13e82590149011e04981f30ad216444e3401b8036031402380930c9a271a025ca49124628344098a36808f19c438c86870036031404989ed04b20d0a009cb9514a625a457282b713c50006032800100260402020c0470082019409f900a808f010438480ef0066014c0138629064a03b4078837300321acc27984b9089e1064012878d0e7e3972020c0190e1203bc013803300a600940208a49124628341588a028083014c01383250e1203b40788373003203bc35984f30972113c20c80250c5e397401980530f1a203a019c047008200ca023c6790bb205f2020c41509e60a2a019c18109e605e402084b1004e003403e40279022009c04480aa804f290c07a83251f9e008e03f80c880330064011832500a20444079402380320c947e7839b03021054124802701c201cc03a81048033013c3c680230bb6176400c80650002004c2c9800d0fe1006601185db00a61e344078047120e2e5c315804d0066121400c808e80671a243bc804a8033008c2ec85db008e014c19284f3089e188c0568317003200cc0c58470808f014c3c6880f0b72008c2ed8025064a13cc25c870901da03bc227805b149604e420c869b0d0e1bcc72384cf02aa1af416b86908047011c029878d0046203c0068a4b019213cc1928053004a12e438480ed089e106409c813701e1011e029878d0046144401d8b4f09e61e3451c809f0f7d008e3c6863b00ca18a40118001002619743678047001a1fc4338404780c2003402340618972020a023c4f301f2011a011c3250046061c2d0808c80a703f45f3404b827a2e32024c4e9004b012c757804b004a05ec2e98c19097a23bc0248a91001a0a54515404991de2dac322804b0ba6121428080530dd21c6c3e9877b00921a42029c501154e2ca41228e9a804b012c38f800d009630640128089113500960258c1900a6012c2e984b71832032c031802501121db2012c6470096174c242802500e223a40838060804b012c2e984850d2e034487a8025117a0b240694025805a43d420d802502c2230c84582cf10f5032e0258c19010223aa029c089114d0096012804b96fe1fd40068a3e804b174c25b84bd183212ac02580cb001a00942428c9d0c72014c031c08911b5014e20d84430eaa1d7c029850117fe11ac147801e80a7259402988e880970034025891a80a7033c066404f809e0602025c5d3183212dc25e84ab1136287452480cf1455008e2b0802304620414029816e802b00542e0402d8c6218dc01680fe808b0fc41fd907e80630a3c0f2402d80da039c33f867d049e026c018802d0006018c1fd83f707960dac1578044805b039c036824f013600c401640458c6618dc3728020805b093c03686330c16181c30786350c1a00b4087816b07060e3409383ed20fe0dac157804b042a21d2016c6310c6618dc65c802d043e317c0a98119181e0a440dc402d8c1618c433e8395008a12bc0168cbc8063039c33f860b0c0e18342c1834d0b5241e410b880307fe047426d810f179a32546268cad0062328a087c6330c620642073c0e70c6e0224319863100fe241a073c4ad1641033e06780e68213106c2c8410584d61fca075c081120d02ce05980ea82032dd43ea40ff8112016207ec00d01f3022405040e9801a03a40448c1911c103a6074800d146103a65cd8297152d03764ff80dd0aae15e4224857a81cb0be40a5890681bf1394284812a81a718ac0b840978112025a068c0891199009601286de819b0a5454f40258246009414a88648197233414a8a8281930224483403b84de00ea055c0a1011d027e19885db0b02168452181d1013e02aa05ac3c914f6067405a8036817f17641c281090a5902f6319831d020902e607e86350ff1025e2e984c111350206006808880e713dc2ec8b3307aa0204039408981120a5414c803b0ba6121404b80b9146a12dc0908a268173022414a82991d5e00ea04bc089052a0a6401d871f1491022608d801e80f7109c810402584e6009449380d1122d015e18c80568093149416b81b319490006000824f00f50006721800d00f600042468048810713cc02d80bf0662176c0768a4d0105000603d84850112000419581fb1472080c2cd85511d210226032800d0dc501265248297009101ee009803f001a439c03d8657059e02f203dd0e7052e2c140c483e9114901260248c191565012625c80651556147c539832b012e2a7c199818f00da02242368a77155e0ecc03d8048808f0cc405f8711008e019e0338456816f13fc84d40018e220002057c00514b900262f68008815b188c06940a78c5619ba04ac09501be029a054c62f2121013e192878d082a013c76d8156814b0d0453840938126265a051c5470161028605084b70972241a050c4b9035d027e21384dd106e))) (q (q (ReplayFast.packedGroup 6 0x190c0048a4b105a009406280a50c1100660008002802f04040014007819a000c0c780050a8a0024525800700221a1c057804104b200d406c802d15ce00ea008c003008a027a004c0030f8a00ca001c003000f003402b80ae8007000c00380110012018c023862d0d361b7400b809f180e031c5df805e802f0064003c0290006014c023800700ea0024031862d0d0e1da40ac80490d361b7434487cf0cde1bfc05d8c07013e010406886a11f1213ec07c400780a602cc01d80470c5a0024031800309ee010412f82d90c8e01542ce800702aa01aa004c0030102089402c40038006011c316807d0d361b7433786fd001a02bc01f808900120164029801b000a00541a080c7002e017a00dc04700fa18b434d86dd00060034057803f0012014c02086470cde1bfc16c884500ba006a004c009003201d4026809e800701f40238043000600144ef800d0029000e021800d015e011c316869b0dba19cc36a866f0dfe1bf4338803b00f20334038804103da01a412c827d005e014c001803880f300ec2a482c3044e014c00c809f02120102038c03b008e4464020830f00d2014c00c809f08363bf42228003090d01ae07385d901e203ac30f806a800f17640738559000e17442ef8221028d013606a804c806300c40864025805a036425c8107089e0c6c0818024807f0c3c189803e80cb011451c403f8b42001201cc00901e500be03a8041008e017c16882590549009607590530049006600c800901e62a3c019402781c2009200cc045008e00a405d826f019218bc00c8065004e1a6c33886dd1d3a27a404e803e804f0114023801900ca1074014804104b202ec13780c90c5e010c65982950d3619c425980cd00b21b7474e8485039200fc22080388033018c014804104b201d401d8045008e02ec13780c90c5e191c3388e9d04fa00fc0f6802701a201c400c865322321544612832f01790066021869b0dae033400c802f047e2c62013c69b0dba107427f89e9004e0c3c2d0804280e31d240f682a480cb034c071812b006501860518042808b011424f84bb001a018446f8ecf0d0201e406e80fe80c30034032403f807e01840024065897600fc5258005008a031c3388e9d00c300540579049008100fe065803f0191011625d849f084a172c5dd814d000a0c3c00680c9008a03342a280150161011624f8bad01b231f41d78061008a03ba030c4bb001a172c0114019819a01940214009807e175c335801900c200fc004816503550196055814080c30004028c08100a100fe0208005007600fc0f982cf00c2096414a827d00b2031c00b4061800a00ec16786fd014d014619e8058807f01440574011807e0004008405183fa00ca008c051002100be2f0864302822e7c63540098012011c0318029001a22640178057859e00ea017c05701e61a6c34386dd0de6391c60e8059038a03dc16b84ff1f8a02dc2cb83730115004627b800902aa00a4006889901e6015c047806500c201c405482cf0c8e096420e86f30ce2004414a871d09a6029402c854306e6035c2e88231005e10c2047c0f302ca0554014800d1132015c27f8047008202b463386470a860a5437980590fa6035c34685df01f5015e070808e80530034057401b807602bc1678c6a801303cc082809b019e065c0cd8e6501820024116803300ae10c2004c0f30012195404c81350052006c18080be819f07140194099813200ca060c62300ae1d0a047c08f0cd60062047c0df01e6026c072808f01d60ffc06040ad89fe0104023864704b21074751910c811f038406f80ec80f70d3476f404d8836111201fc855007d00ae049804d00d2023a001c00d000601ec063871f0cc202b2001c0c70f761a6427881c7000614f422f802b094a033a015cef10055033e06387bb0d3213c40e380030a7a00641e3803d032e309c38f80ce8007000c01f407b867e03d4063833f006631f409d807b1431041e01680d908a104061e7803e81f3055401240f587f200ca078c04901ce03b2077c4c50a25009626e802481db137c01240eb89c20092073c38b004903961c8802481c7142401240e182d2009206fc4eb00490366273802481a7139401240d1885a009202bc55f00ad013e12d8259009d00160028b96819f0014072405f800a017a066c0051735032e00281148193001409c40c5800a047a05dc0051f6902ce002837e815b001435f40ab800a0f8a052c0052171027e0028b628127001454e408f800a2b4a046c005146d020e0028a7e80ff001457e407d800a2c4a03bc005161101d6002897080e700145064067800a280a032c00513b5018e0028b8c80c30014559405b800a2b22029c00515dd013e0028a70809b00144e3404b800a24ca023c005167d010e0028b9c80830014562403b800a27ba01cc55101be0f0c012821702ba27a2019c00501d500b62138024802f01b40e28b03029612b401c80170231001600680050076195c07f806d005a000419584b908da0db41f7841705aa093a016ca8d005a00cc32d80bb061e01dc16888d0806700b40bb865701fe01b40a7820303f601040f680330b420c3c021862905a203540f18bd5207d00ce01681770cae03fc036814f040607ec0208033008700b44b98a490c760b4c7904033805a05dc32b80ff00da053c10181fb00820b44019402d805a2e92020c1c9097e) (ReplayFast.packedGroup 4 0x56000800d012d00460068b15001f23b40004009833a02d47a240038a0a000a003c71f0001000e27f88dc8003000c0808000800b0a0413e4001800a014c0048003000e00444f28a4b008a003c0528001000a032c34487cf002a10840df86a100a2012a00ac003008a1a8404940118006000400780050012010c0018045014a032c057862f0cde1a1c00b86ff0ed20dd471c802a801f000c016800f094200ca007c003000a001c00889e5001d004600180050012031401680d9000e292c33786fd0022013c01184b908fe041c063827d03da0242007c003000200940194005803600e400c8009001e184c30a8029000a00ec03a807d002a091a014c003065603f4748401b801218bc057400f8006000400d8039001e1774003807b0135003e007830f007600245258005019200a400281f3015d00a600380610ab201f404a8074801f00cc00180290236003a014c009000611b4011400f814201b4007401b800e000c4258007000600e400d81fb04061544004866b0d0215dc2cd879d1d2212e405c401b800e23ec00140178006011403f8077010605c402d4011800601140468a4900e605c403340078066005c00380cd0012006c01c8643015600a452580c90022044c031402980ca000a00dc003008a006451c8007002e02ac0018045019a)) (q (ReplayFast.packedGroup 3 0xb248188015052a2392001c00100263554001803d135e0214043400380023abc38f800900261a5c73280df036a39a464e86390c26306408b8d5505da0b5c00a85d3001a06540638011042a0224037801f0006096400c802103da030c2bc8357002e002c1108883059e001200cc62f043a2aa413a90ca8013000434b82ed00320af40b2800f001a30646aa871f0026174c079814300361a0400e8c9d0136184c01185bd02ce0ff41b580370011008e000868118323abc00685d3024e0fb41c7836b122a002200dc001095e184c64e40198ada0002009c0010d2e0bb438f801305c5005e006800f011201bc00187dd01b5) (q (ReplayFast.packedGroup 2 0x391c28080308007001400181c500dd00160008eaf1aaa002c0028003038a045c0e381b30ba6121464e801f0c2a185c0068c0305ae00241f582de801b13ec27f80df004d002e321864501d1002608581b501be0384160862301d500160008003038a06cc00a862f0ba612140068c9d0ca20224037801f117a) (ReplayFast.packedGroup 1 0x11832005400781d90002020460c8eaf000e000c00a85d3090a239445888f710d63eec20d87550ebe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31558 : (runProg 6 (evenMask 217) (s31558,get4 s31558 0) p31558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h56 h63 h64 h69 h79 h84 h88 h91 h94 h96 h100 h116 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s31558 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4286,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R (R (R Z5324 u56 56) u91 91) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z2024,Z6184,Z2024,Z2024⟩,⟨(R u57 Z2946 57),Z7482,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z291,(R Z4780 u86 86),Z291,Z291⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5464 u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2240,Z6592,Z2240,Z2240⟩,(R u126 Z3207 126)⟩,⟨⟨Z491,(R (R Z4895 u56 56) u120 120),Z491,Z491⟩,⟨(R u65 Z1694 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2407 63),(R Z6816 u116 116),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3503⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5205 u56 56) u86 86) u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1898,(R (R Z5840 u56 56) u120 120),Z1898,Z1898⟩,⟨(R Z2612 u116 116),Z7038,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4406,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5376,Z1023,Z1023⟩,⟨(R u57 Z2095 57),Z6268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2962 121),(R Z7683 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4802 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u28 (R Z1420 u20 20) 28) u32 32),(R Z5482 u91 91),(R (R u28 (R Z1420 u20 20) 28) u32 32),(R (R u28 (R Z1420 u20 20) 28) u32 32)⟩,⟨Z2271,Z6660,Z2271,Z2271⟩,Z3322⟩,⟨⟨(R u28 Z549 28),(R (R Z4949 u56 56) u120 120),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1744,Z5761,Z1744,Z1744⟩,⟨Z2472,Z6870,Z2472,Z2472⟩,Z3589⟩,⟨⟨(R u7 Z710 7),(R Z5233 u86 86),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1924,Z5890,Z1924,Z1924⟩,⟨Z2659,(R Z7200 u116 116),Z2659,Z2659⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4637 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u24 24) u54 54),Z5395,(R (R Z1098 u24 24) u54 54),(R (R Z1098 u24 24) u54 54)⟩,⟨(R Z2157 u46 46),Z6348,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u65 Z430 65),Z4849,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1496 u94 94),(R (R (R Z5503 u56 56) u91 91) u120 120),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u100 Z2288 100),(R Z6712 u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,Z3382⟩,⟨⟨Z576,(R (R Z5009 u56 56) u120 120),Z576,Z576⟩,⟨(R Z1790 u36 36),Z5789,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2506,Z6893,Z2506,Z2506⟩,Z3661⟩,⟨⟨(R Z783 u32 32),(R Z5279 u86 86),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1961,Z5996,Z1961,Z1961⟩,⟨(R (R Z2741 u54 54) u61 61),Z7272,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4736 u91 91),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u57 Z1250 57),(R Z5421 u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2200,Z6440,Z2200,Z2200⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨Z473,Z4871,Z473,Z473⟩,⟨(R Z1574 u32 32),(R (R Z5569 u56 56) u120 120),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2346,Z6761,Z2346,Z2346⟩,Z3446⟩,⟨⟨Z623,Z5036,Z623,Z623⟩,⟨(R u100 Z1855 100),Z5812,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u121 Z2551 121),Z6937,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3718⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5300 u56 56) u86 86) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z6068,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2836 63),Z7306,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4302 u56 56) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),Z5333,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2052 u36 36),Z6212,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2950 121),(R Z7562 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u86 86),Z4785,(R (R (R Z297 u69 69) u72 72) u86 86),(R (R (R Z297 u69 69) u72 72) u86 86)⟩,⟨(R u28 Z1342 28),(R Z5468 u91 91),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2245,Z6604,Z2245,Z2245⟩,(R u63 Z3230 63)⟩,⟨⟨Z514,(R (R Z4922 u86 86) u91 91),Z514,Z514⟩,⟨(R u65 Z1703 65),Z5736,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2428,Z6828,Z2428,Z2428⟩,Z3522⟩,⟨⟨Z679,(R (R Z5212 u86 86) u91 91),Z679,Z679⟩,⟨Z1903,(R (R Z5847 u56 56) u120 120),Z1903,Z1903⟩,⟨Z2620,Z7167,Z2620,Z2620⟩,Z3780⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4570,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1038,Z5380,Z1038,Z1038⟩,⟨(R u121 Z2117 121),(R Z6288 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7827,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4806 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1452,(R Z5486 u91 91),Z1452,Z1452⟩,⟨Z2275,Z6672,Z2275,Z2275⟩,Z3327⟩,⟨⟨(R u28 Z554 28),(R Z4957 u91 91),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u100 Z1751 100),(R (R Z5765 u56 56) u120 120),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2479 u64 64),Z6877,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3602⟩,⟨⟨(R u7 Z719 7),(R Z5264 u86 86),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1937,Z5926,Z1937,Z1937⟩,⟨(R Z2663 u116 116),Z7221,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4662 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5400 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6380,Z2171,Z2171⟩,(R u57 Z3032 57)⟩,⟨⟨Z447,Z4857,Z447,Z447⟩,⟨(R u62 Z1507 62),Z5540,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2310,Z6725,Z2310,Z2310⟩,Z3388⟩,⟨⟨Z585,Z5015,Z585,Z585⟩,⟨(R u100 Z1794 100),(R (R Z5793 u56 56) u120 120),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2518 57),Z6897,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3675⟩,⟨⟨(R u96 Z803 96),(R Z5285 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨Z2761,(R Z7281 u116 116),Z2761,Z2761⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4747,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u121 Z1271 121),(R Z5425 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2210,Z6464,Z2210,Z2210⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z479,Z4876,Z479,Z479⟩,⟨(R u96 Z1642 96),(R (R Z5578 u56 56) u120 120),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u126 Z2382 126),Z6772,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3456⟩,⟨⟨Z635,Z5045,Z635,Z635⟩,⟨(R u100 Z1866 100),Z5819,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2564,(R Z6944 u116 116),Z2564,Z2564⟩,Z3733⟩,⟨⟨(R u65 Z856 65),(R Z5305 u86 86),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2842 63),Z7429,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4334 u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z943,Z5364,Z943,Z943⟩,⟨Z2058,Z6224,Z2058,Z2058⟩,⟨(R u121 Z2954 121),Z7602,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4791,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1349 28),(R Z5473 u91 91),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,Z6636,Z2252,Z2252⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z523,(R Z4933 u86 86),Z523,Z523⟩,⟨Z1717,Z5748,Z1717,Z1717⟩,⟨(R (R Z2450 u79 79) u127 127),Z6858,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3564⟩,⟨⟨Z691,(R (R Z5216 u86 86) u91 91),Z691,Z691⟩,⟨Z1911,Z5855,Z1911,Z1911⟩,⟨Z2632,Z7181,Z2632,Z2632⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4582,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1067,Z5385,Z1067,Z1067⟩,⟨(R u121 Z2125 121),Z6316,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7837,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4810 u56 56) u91 91) u120 120),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1461,(R (R (R Z5491 u56 56) u91 91) u120 120),Z1461,Z1461⟩,⟨(R u100 Z2279 100),(R Z6684 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3352⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4963 u56 56) u91 91) u120 120),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨Z2489,(R Z6883 u116 116),Z2489,Z2489⟩,Z3620⟩,⟨⟨(R u7 Z725 7),(R Z5269 u86 86),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5956,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z7226,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4683 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5405 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z6400,Z2185,Z2185⟩,(R u121 Z3047 121)⟩,⟨⟨Z456,Z4862,Z456,Z456⟩,⟨(R u62 Z1519 62),(R (R Z5556 u56 56) u120 120),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6733,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3422⟩,⟨⟨(R Z597 u92 92),Z5022,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1805,Z5798,Z1805,Z1805⟩,⟨(R u121 Z2535 121),Z6902,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3691⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5289 u56 56) u86 86) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1974,(R Z6022 u116 116),Z1974,Z1974⟩,⟨Z2769,Z7287,Z2769,Z2769⟩,Z3883⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4769 u86 86) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1290 28),(R Z5429 u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2220,Z6480,Z2220,Z2220⟩,(R u126 Z3195 126)⟩,⟨⟨Z483,Z4881,Z483,Z483⟩,⟨(R u1 Z1663 1),Z5708,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z6788,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3471⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R Z5054 u56 56) u120 120),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z5825 u56 56) u120 120),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2584,(R Z7014 u116 116),Z2584,Z2584⟩,Z3739⟩,⟨⟨Z871,(R Z5313 u91 91),Z871,Z871⟩,⟨(R u71 Z2012 71),Z6136,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2875 u87 87) u120 120) u127 127),(R Z7459 u116 116),(R (R (R Z2875 u87 87) u120 120) u127 127),(R (R (R Z2875 u87 87) u120 120) u127 127)⟩,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z5371,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2083,Z6240,Z2083,Z2083⟩,⟨(R u121 Z2958 121),(R Z7630 u116 116),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4795,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u28 Z1404 28),(R Z5477 u91 91),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2261,(R Z6648 u116 116),Z2261,Z2261⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4942,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨(R u100 Z1739 100),Z5755,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2454,Z6865,Z2454,Z2454⟩,Z3581⟩,⟨⟨(R Z702 u94 94),(R Z5225 u86 86),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1920 u69 69),(R (R Z5863 u56 56) u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2655,Z7196,Z2655,Z2655⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4610 u56 56) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1074 u69 69) u86 86),Z5390,(R (R Z1074 u69 69) u86 86),(R (R Z1074 u69 69) u86 86)⟩,⟨Z2136,Z6332,Z2136,Z2136⟩,Z3018⟩,⟨⟨(R u65 Z422 65),Z4820,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1471 u61 61),(R Z5497 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u100 Z2283 100),(R Z6702 u116 116),(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3359⟩,⟨⟨(R u28 Z565 28),Z4975,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1763,(R (R Z5780 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2502,Z6887,Z2502,Z2502⟩,Z3645⟩,⟨⟨Z773,(R (R (R Z5274 u56 56) u86 86) u120 120),Z773,Z773⟩,⟨Z1954,Z5972,Z1954,Z1954⟩,⟨Z2731,Z7262,Z2731,Z2731⟩,Z3866⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4714,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5412 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,Z6428,Z2189,Z2189⟩,(R u28 Z3080 28)⟩,⟨⟨Z467,Z4866,Z467,Z467⟩,⟨(R u63 Z1566 63),Z5561,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2336,Z6757,Z2336,Z2336⟩,Z3428⟩,⟨⟨Z609,Z5027,Z609,Z609⟩,⟨(R u100 Z1848 100),(R (R Z5804 u56 56) u120 120),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u121 Z2544 121),Z6911,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3710⟩,⟨⟨(R u1 Z828 1),(R (R (R Z5295 u56 56) u86 86) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u7 Z1981 7),Z6030,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2806 126),Z7298,(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3986⟩⟩,⟨⟨⟨Z259,(R Z4775 u86 86),Z259,Z259⟩,⟨(R u28 Z1302 28),(R Z5459 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z6576,Z2233,Z2233⟩,(R u126 Z3201 126)⟩,⟨⟨Z487,Z4887,Z487,Z487⟩,⟨(R u1 Z1677 1),Z5721,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2396,Z6792,Z2396,Z2396⟩,Z3489⟩,⟨⟨Z653,(R Z5200 u86 86),Z653,Z653⟩,⟨Z1888,Z5830,Z1888,Z1888⟩,⟨(R Z2607 u116 116),Z7031,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3759⟩,⟨⟨(R u84 Z892 84),(R Z5320 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u71 Z2019 71),(R Z6162 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2939 57),Z7474,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4254 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4290,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5325 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2030,Z6188,Z2030,Z2030⟩,⟨(R u57 Z2947 57),Z7483,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z4781 u56 56) u86 86) u120 120),(R (R (R Z294 u69 69) u72 72) u86 86),(R (R (R Z294 u69 69) u72 72) u86 86)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5465 u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2241,(R Z6594 u116 116),Z2241,Z2241⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨Z492,(R (R Z4898 u56 56) u120 120),Z492,Z492⟩,⟨(R u65 Z1695 65),Z5730,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2411 63),Z6817,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3505⟩,⟨⟨(R Z676 u46 46),(R Z5206 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1899,Z5841,Z1899,Z1899⟩,⟨Z2613,Z7049,Z2613,Z2613⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,Z5377,Z1025,Z1025⟩,⟨(R u57 Z2097 57),Z6272,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2963 121),(R Z7687 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4803 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1447,(R Z5483 u91 91),Z1447,Z1447⟩,⟨Z2272,Z6662,Z2272,Z2272⟩,Z3323⟩,⟨⟨Z551,Z4950,Z551,Z551⟩,⟨Z1746,Z5762,Z1746,Z1746⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6872 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3591⟩,⟨⟨(R u7 Z713 7),(R Z5258 u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1925,Z5898,Z1925,Z1925⟩,⟨(R Z2660 u116 116),Z7201,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4639 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z5397,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨(R Z2159 u46 46),Z6356,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u65 Z431 65),Z4851,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1497 u94 94),(R Z5504 u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2291,Z6713,Z2291,Z2291⟩,Z3384⟩,⟨⟨Z577,Z5012,Z577,Z577⟩,⟨Z1791,Z5790,Z1791,Z1791⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R Z784 u32 32),(R Z5281 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1962,Z6004,Z1962,Z1962⟩,⟨(R (R Z2744 u54 54) u61 61),Z7273,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3876⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4737,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u57 Z1254 57),(R Z5422 u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2204,(R Z6442 u116 116),Z2204,Z2204⟩,(R Z3120 u92 92)⟩,⟨⟨Z476,Z4872,Z476,Z476⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R Z5574 u56 56) u120 120),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u91 91) u127 127)⟩,⟨Z2347,(R Z6762 u116 116),Z2347,Z2347⟩,Z3447⟩,⟨⟨Z625,Z5038,Z625,Z625⟩,⟨(R u100 Z1857 100),(R (R Z5814 u56 56) u120 120),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2556,Z6939,Z2556,Z2556⟩,Z3719⟩,⟨⟨(R u65 Z847 65),(R Z5301 u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),Z6076,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,(R Z7375 u116 116),Z2838,Z2838⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4303 u56 56) u120 120),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R (R Z5337 u56 56) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2053 u36 36) u56 56),Z6216,(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u121 Z2951 121),Z7565,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u86 86),Z4788,(R (R Z298 u69 69) u86 86),(R (R Z298 u69 69) u86 86)⟩,⟨(R u28 Z1344 28),(R Z5469 u91 91),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2246,Z6620,Z2246,Z2246⟩,(R u63 Z3231 63)⟩,⟨⟨Z515,(R Z4927 u86 86),Z515,Z515⟩,⟨(R u65 Z1704 65),(R (R Z5740 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2429,Z6849,Z2429,Z2429⟩,Z3531⟩,⟨⟨Z680,(R (R Z5213 u86 86) u91 91),Z680,Z680⟩,⟨Z1905,Z5848,Z1905,Z1905⟩,⟨Z2623,(R Z7172 u116 116),Z2623,Z2623⟩,Z3782⟩⟩,⟨⟨⟨Z35,(R (R Z4577 u56 56) u120 120),Z35,Z35⟩,⟨Z1044,Z5382,Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6292,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7828 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4807 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1455,(R Z5488 u91 91),Z1455,Z1455⟩,⟨(R u100 Z2276 100),Z6676,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3328⟩,⟨⟨Z555,(R Z4959 u91 91),Z555,Z555⟩,⟨(R u100 Z1752 100),Z5766,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6878,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3608⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5265 u56 56) u86 86) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5934,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2664 u116 116),Z7223,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4666,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),Z5401,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6384,Z2175,Z2175⟩,(R u57 Z3033 57)⟩,⟨⟨Z450,Z4859,Z450,Z450⟩,⟨(R u62 Z1509 62),(R (R Z5548 u56 56) u120 120),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2313,Z6726,Z2313,Z2313⟩,Z3390⟩,⟨⟨(R Z593 u92 92),Z5017,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1796 100),Z5794,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2522 57),Z6898,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3677⟩,⟨⟨(R (R Z806 u72 72) u79 79),(R Z5286 u86 86),(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨Z2764,Z7282,Z2764,Z2764⟩,Z3880⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4748 u56 56) u120 120),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u121 Z1279 121),(R Z5426 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2212,Z6468,Z2212,Z2212⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z480,Z4877,Z480,Z480⟩,⟨(R u96 (R u88 Z1652 88) 96),(R (R Z5581 u56 56) u120 120),(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u126 Z2384 126),Z6774,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨Z644,(R (R Z5048 u56 56) u120 120),Z644,Z644⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z5820 u56 56) u120 120),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2576,Z6945,Z2576,Z2576⟩,Z3735⟩,⟨⟨Z859,(R (R (R Z5307 u56 56) u86 86) u120 120),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2848 u56 56),Z7454,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R (R Z4039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4346 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5367,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z2061 100),(R Z6228 u116 116),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u121 Z2955 121),Z7615,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4792,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R Z5474 u91 91),Z1358,Z1358⟩,⟨Z2254,Z6640,Z2254,Z2254⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R (R Z4934 u56 56) u86 86) u120 120),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1729,(R (R Z5750 u56 56) u120 120),Z1729,Z1729⟩,⟨(R (R Z2451 u79 79) u127 127),(R Z6861 u116 116),(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3566⟩,⟨⟨Z696,(R (R Z5218 u86 86) u91 91),Z696,Z696⟩,⟨Z1914,(R (R Z5857 u56 56) u120 120),Z1914,Z1914⟩,⟨Z2633,Z7182,Z2633,Z2633⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4590,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),Z5386,(R (R (R Z1070 u69 69) u86 86) u87 87),(R (R (R Z1070 u69 69) u86 86) u87 87)⟩,⟨(R u121 Z2126 121),Z6322,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7850,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4811 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1464,(R Z5492 u91 91),Z1464,Z1464⟩,⟨Z2280,Z6688,Z2280,Z2280⟩,Z3353⟩,⟨⟨(R u28 Z562 28),(R Z4964 u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1756,Z5775,Z1756,Z1756⟩,⟨Z2493,Z6884,Z2493,Z2493⟩,Z3632⟩,⟨⟨Z758,(R Z5270 u86 86),Z758,Z758⟩,⟨Z1951,Z5960,Z1951,Z1951⟩,⟨(R (R Z2690 u20 20) u36 36),Z7259,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4698 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),Z5406,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2186,Z6404,Z2186,Z2186⟩,(R u121 Z3058 121)⟩,⟨⟨Z458,Z4863,Z458,Z458⟩,⟨(R u62 Z1520 62),Z5557,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6744,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3424⟩,⟨⟨(R Z598 u92 92),Z5023,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1817,(R (R Z5799 u56 56) u120 120),Z1817,Z1817⟩,⟨(R u121 Z2538 121),Z6908,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3696⟩,⟨⟨(R u1 Z823 1),(R Z5290 u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1975,(R Z6024 u116 116),Z1975,Z1975⟩,⟨Z2770,(R Z7288 u116 116),Z2770,Z2770⟩,Z3885⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4770 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1291 28),(R Z5454 u91 91),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2221,Z6484,Z2221,Z2221⟩,(R u126 Z3197 126)⟩,⟨⟨Z484,Z4883,Z484,Z484⟩,⟨(R u1 Z1666 1),Z5713,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6789,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨(R Z650 u69 69),(R (R Z5193 u86 86) u91 91),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨(R Z2585 u54 54),Z7023,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3754⟩,⟨⟨Z882,(R Z5316 u91 91),Z882,Z882⟩,⟨(R u71 Z2013 71),Z6144,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z7466 u116 116),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z5373,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u57 Z2086 57),Z6244,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2959 121),Z7631,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R (R Z4796 u56 56) u120 120),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87),(R (R (R (R u71 (R Z333 u69 69) 71) u72 72) u79 79) u87 87)⟩,⟨(R u28 Z1410 28),(R (R (R Z5478 u56 56) u91 91) u120 120),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R Z2266 u36 36),Z6652,(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3317⟩,⟨⟨Z546,Z4944,Z546,Z546⟩,⟨(R u100 Z1740 100),Z5757,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2459,Z6866,Z2459,Z2459⟩,Z3583⟩,⟨⟨(R Z703 u94 94),(R Z5229 u86 86),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1921 u69 69),(R (R Z5866 u56 56) u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2656,Z7197,Z2656,Z2656⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4614,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5391,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z2140,Z6336,Z2140,Z2140⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u65 Z424 65),Z4822,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1472 u61 61),(R Z5499 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2284,(R Z6704 u116 116),Z2284,Z2284⟩,Z3373⟩,⟨⟨(R u28 Z566 28),(R (R Z4976 u56 56) u120 120),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1765,(R (R Z5783 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2503,Z6888,Z2503,Z2503⟩,Z3647⟩,⟨⟨(R Z779 u32 32),(R Z5275 u86 86),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1956,Z5976,Z1956,Z1956⟩,⟨Z2735,Z7264,Z2735,Z2735⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4722 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1242 57),Z5413,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,Z6432,Z2194,Z2194⟩,(R u28 Z3091 28)⟩,⟨⟨Z469,Z4868,Z469,Z469⟩,⟨(R u63 Z1568 63),Z5562,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2342,Z6758,Z2342,Z2342⟩,Z3441⟩,⟨⟨Z615,Z5031,Z615,Z615⟩,⟨(R u100 Z1849 100),Z5805,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3712⟩,⟨⟨(R u1 Z830 1),(R Z5296 u86 86),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u7 Z1984 7),Z6032,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z2815 126),Z7301,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3990 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z4776 u86 86),Z267,Z267⟩,⟨Z1305,(R Z5460 u91 91),Z1305,Z1305⟩,⟨Z2236,Z6580,Z2236,Z2236⟩,(R u126 Z3202 126)⟩,⟨⟨Z488,Z4889,Z488,Z488⟩,⟨(R u1 Z1678 1),(R (R Z5722 u56 56) u120 120),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2401,Z6805,Z2401,Z2401⟩,Z3493⟩,⟨⟨Z654,(R Z5201 u86 86),Z654,Z654⟩,⟨Z1893,(R (R Z5832 u56 56) u120 120),Z1893,Z1893⟩,⟨(R Z2608 u116 116),(R Z7032 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3760⟩,⟨⟨(R u84 Z894 84),(R Z5321 u91 91),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u71 Z2021 71),Z6168,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2940 57),(R Z7477 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4294,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z910,Z5330,Z910,Z910⟩,⟨Z2032,Z6200,Z2032,Z2032⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7484 u116 116),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4782 u86 86),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1339 u94 94),(R Z5466 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2242,(R Z6596 u116 116),Z2242,Z2242⟩,(R u63 Z3228 63)⟩,⟨⟨Z493,Z4899,Z493,Z493⟩,⟨(R u65 Z1698 65),Z5734,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2413 63),Z6824,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3506⟩,⟨⟨(R Z677 u46 46),(R (R Z5208 u86 86) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1900,(R (R Z5844 u56 56) u120 120),Z1900,Z1900⟩,⟨Z2616,Z7050,Z2616,Z2616⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4554,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z5378,Z1030,Z1030⟩,⟨(R u121 Z2112 121),Z6276,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2964 121),(R Z7792 u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4804 u91 91),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1449,(R Z5484 u91 91),Z1449,Z1449⟩,⟨(R u100 Z2273 100),Z6664,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3325⟩,⟨⟨(R u28 Z552 28),(R Z4952 u91 91),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1749 100),Z5763,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6873,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3595⟩,⟨⟨(R u7 Z714 7),(R Z5259 u86 86),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1928,Z5906,Z1928,Z1928⟩,⟨(R Z2661 u116 116),Z7209,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4642,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u54 54),Z5398,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R Z2161 u46 46),Z6368,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z436,Z4853,Z436,Z436⟩,⟨(R Z1498 u94 94),(R (R (R Z5506 u56 56) u91 91) u120 120),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2295,Z6714,Z2295,Z2295⟩,Z3385⟩,⟨⟨Z579,Z5013,Z579,Z579⟩,⟨(R u100 Z1792 100),Z5791,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3665⟩,⟨⟨(R u96 Z796 96),(R (R (R Z5282 u56 56) u86 86) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨Z1963,Z6008,Z1963,Z1963⟩,⟨Z2749,Z7275,Z2749,Z2749⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4743,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u121 Z1268 121),(R Z5423 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z477,(R (R Z4873 u56 56) u120 120),Z477,Z477⟩,⟨(R u96 (R u88 Z1640 88) 96),Z5575,(R u96 (R u88 Z1640 88) 96),(R u96 (R u88 Z1640 88) 96)⟩,⟨(R u126 Z2377 126),Z6763,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3452⟩,⟨⟨Z631,(R (R Z5039 u56 56) u120 120),Z631,Z631⟩,⟨(R u100 Z1859 100),Z5817,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2560,Z6940,Z2560,Z2560⟩,Z3722⟩,⟨⟨(R u65 Z849 65),(R Z5303 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z6080,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2839 63),Z7392,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4306,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z941 u20 20),Z5338,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6220,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u121 Z2952 121),(R Z7566 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4789,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1346 28),(R (R (R Z5470 u56 56) u91 91) u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,Z6628,Z2248,Z2248⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z517,(R Z4929 u86 86),Z517,Z517⟩,⟨Z1706,(R (R Z5744 u56 56) u120 120),Z1706,Z1706⟩,⟨Z2432,Z6851,Z2432,Z2432⟩,Z3534⟩,⟨⟨Z683,(R (R Z5214 u86 86) u91 91),Z683,Z683⟩,⟨Z1908,(R (R Z5850 u56 56) u120 120),Z1908,Z1908⟩,⟨Z2629,Z7173,Z2629,Z2629⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4578 u56 56) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1047,Z5383,Z1047,Z1047⟩,⟨(R u121 Z2121 121),Z6300,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7830 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4808 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1458,(R Z5489 u91 91),Z1458,Z1458⟩,⟨(R u100 Z2277 100),Z6678,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3337⟩,⟨⟨(R u28 Z556 28),(R Z4960 u91 91),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u100 Z1753 100),Z5770,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2485,(R Z6879 u116 116),Z2485,Z2485⟩,Z3611⟩,⟨⟨(R u7 Z722 7),(R Z5266 u86 86),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5942,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2665,Z7224,Z2665,Z2665⟩,Z3854⟩⟩,⟨⟨⟨Z88,(R (R Z4681 u56 56) u120 120),Z88,Z88⟩,⟨(R u7 Z1145 7),Z5403,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6390,Z2177,Z2177⟩,(R u57 Z3034 57)⟩,⟨⟨Z452,Z4860,Z452,Z452⟩,⟨(R u62 Z1510 62),Z5549,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6727,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨(R Z595 u92 92),(R (R Z5018 u56 56) u120 120),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1797 100),Z5796,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u57 Z2524 57),(R Z6899 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3689⟩,⟨⟨Z811,(R Z5287 u86 86),Z811,Z811⟩,⟨Z1972,Z6018,Z1972,Z1972⟩,⟨Z2766,(R Z7285 u116 116),Z2766,Z2766⟩,Z3881⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4749,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u121 Z1280 121),(R Z5427 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2213,Z6472,Z2213,Z2213⟩,(R u62 Z3190 62)⟩,⟨⟨Z481,Z4879,Z481,Z481⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),Z5582,(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R u126 Z2386 126),Z6786,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5051 u56 56) u120 120),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5821,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2581 u54 54),Z6955,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3737⟩,⟨⟨Z864,(R Z5308 u86 86),Z864,Z864⟩,⟨(R u71 Z2007 71),Z6120,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2863,Z7455,Z2863,Z2863⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4350 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z969 u87 87) u91 91),Z5369,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u100 Z2067 100),Z6232,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z2956 121),Z7627,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4793,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1397 28),(R Z5475 u91 91),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2255,Z6642,Z2255,Z2255⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z541 u79 79),(R Z4935 u86 86),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1730,Z5753,Z1730,Z1730⟩,⟨(R (R Z2452 u79 79) u127 127),Z6863,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3568⟩,⟨⟨(R Z699 u94 94),(R (R (R (R Z5219 u56 56) u86 86) u91 91) u120 120),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1918,Z5858,Z1918,Z1918⟩,⟨Z2651,Z7187,Z2651,Z2651⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4594,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R Z5387 u56 56) u120 120),(R (R (R Z1072 u69 69) u86 86) u87 87),(R (R (R Z1072 u69 69) u86 86) u87 87)⟩,⟨(R u121 Z2128 121),Z6324,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7851 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4816,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1469 u61 61),(R Z5495 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2281,Z6692,Z2281,Z2281⟩,Z3355⟩,⟨⟨(R u28 Z563 28),Z4969,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1757,(R (R Z5776 u56 56) u120 120),Z1757,Z1757⟩,⟨Z2498,Z6885,Z2498,Z2498⟩,Z3642⟩,⟨⟨Z762,(R Z5271 u86 86),Z762,Z762⟩,⟨Z1952,Z5964,Z1952,Z1952⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z7260,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1151 u24 24),(R (R Z5409 u56 56) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2187,Z6416,Z2187,Z2187⟩,(R (R Z3069 u91 91) u127 127)⟩,⟨⟨Z459,Z4864,Z459,Z459⟩,⟨(R Z1521 u32 32),Z5559,(R Z1521 u32 32),(R Z1521 u32 32)⟩,⟨Z2332,Z6748,Z2332,Z2332⟩,Z3425⟩,⟨⟨Z599,Z5025,Z599,Z599⟩,⟨(R u100 Z1845 100),Z5800,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2541 121),Z6909,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3707⟩,⟨⟨(R u1 Z825 1),(R Z5292 u86 86),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1976,Z6028,Z1976,Z1976⟩,⟨Z2771,(R Z7290 u116 116),Z2771,Z2771⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4773 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1299 28),(R Z5455 u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2222,(R Z6488 u116 116),Z2222,Z2222⟩,(R u126 Z3198 126)⟩,⟨⟨Z485,Z4885,Z485,Z485⟩,⟨(R u1 Z1669 1),(R (R Z5714 u56 56) u120 120),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 Z2393 126),Z6790,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3475⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5198 u86 86),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1879,Z5828,Z1879,Z1879⟩,⟨(R Z2586 u54 54),(R Z7025 u116 116),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3756⟩,⟨⟨(R Z886 u20 20),(R Z5317 u91 91),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u71 Z2016 71),Z6148,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u87 87) u127 127),Z7468,(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,(R Z4238 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4362 u91 91),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),Z5374,(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u57 Z2089 57),Z6248,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2960 121),(R Z7632 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4797,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R Z5479 u91 91),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨Z2269,Z6656,Z2269,Z2269⟩,Z3318⟩,⟨⟨Z547,Z4945,Z547,Z547⟩,⟨(R u100 Z1741 100),(R (R Z5758 u56 56) u120 120),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2461,Z6868,Z2461,Z2461⟩,Z3585⟩,⟨⟨(R Z704 u94 94),(R Z5231 u86 86),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1922 u69 69),(R (R Z5869 u56 56) u120 120),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2657,Z7198,Z2657,Z2657⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4630,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1081,Z5393,Z1081,Z1081⟩,⟨Z2145,Z6340,Z2145,Z2145⟩,(R u57 Z3020 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4823 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R (R (R Z5500 u56 56) u91 91) u120 120),Z1487,Z1487⟩,⟨(R u100 Z2285 100),Z6706,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3375⟩,⟨⟨Z573,Z4977,Z573,Z573⟩,⟨(R Z1787 u36 36),Z5784,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2504,Z6889,Z2504,Z2504⟩,Z3649⟩,⟨⟨Z780,(R Z5277 u86 86),Z780,Z780⟩,⟨Z1957,Z5980,Z1957,Z1957⟩,⟨Z2738,Z7266,Z2738,Z2738⟩,Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4734 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5415 u56 56) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z6436,Z2196,Z2196⟩,(R Z3092 u64 64)⟩,⟨⟨Z470,Z4869,Z470,Z470⟩,⟨(R u63 Z1571 63),(R (R Z5563 u56 56) u120 120),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2344,Z6759,Z2344,Z2344⟩,Z3443⟩,⟨⟨Z620,Z5032,Z620,Z620⟩,⟨(R u100 Z1851 100),(R (R Z5808 u56 56) u120 120),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u121 Z2548 121),(R Z6915 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3713⟩,⟨⟨Z833,(R Z5298 u86 86),Z833,Z833⟩,⟨(R u7 Z1986 7),Z6044,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2821 u86 86) u120 120),Z7302,(R (R Z2821 u86 86) u120 120),(R (R Z2821 u86 86) u120 120)⟩,Z3994⟩⟩,⟨⟨⟨Z268,(R Z4777 u86 86),Z268,Z268⟩,⟨Z1313,(R (R (R Z5461 u56 56) u91 91) u120 120),Z1313,Z1313⟩,⟨Z2237,Z6584,Z2237,Z2237⟩,(R u126 Z3204 126)⟩,⟨⟨Z489,(R (R Z4891 u56 56) u120 120),Z489,Z489⟩,⟨(R u65 Z1689 65),Z5723,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2402,Z6811,Z2402,Z2402⟩,Z3498⟩,⟨⟨Z660,(R Z5202 u86 86),Z660,Z660⟩,⟨Z1894,Z5833,Z1894,Z1894⟩,⟨(R Z2610 u116 116),Z7033,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3762⟩,⟨⟨Z899,(R Z5322 u91 91),Z899,Z899⟩,⟨(R u71 Z2022 71),Z6172,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2941 57),Z7478,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4301 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z915 u86 86),Z5332,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2045,Z6208,Z2045,Z2045⟩,⟨(R u121 Z2949 121),Z7498,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),(R Z4784 u91 91),(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5467 u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2243,Z6600,Z2243,Z2243⟩,(R u63 Z3229 63)⟩,⟨⟨Z503,(R (R Z4901 u56 56) u120 120),Z503,Z503⟩,⟨(R u65 Z1701 65),(R (R Z5735 u56 56) u120 120),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2423,(R Z6827 u116 116),Z2423,Z2423⟩,Z3519⟩,⟨⟨(R Z678 u46 46),(R (R Z5211 u86 86) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1902,Z5845,Z1902,Z1902⟩,⟨Z2619,Z7155,Z2619,Z2619⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4562,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,(R (R Z5379 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u121 Z2115 121),Z6284,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2965,(R Z7796 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z387,(R Z4805 u91 91),Z387,Z387⟩,⟨Z1450,(R (R (R Z5485 u56 56) u91 91) u120 120),Z1450,Z1450⟩,⟨Z2274,(R Z6668 u116 116),Z2274,Z2274⟩,Z3326⟩,⟨⟨Z553,(R Z4956 u91 91),Z553,Z553⟩,⟨(R u100 Z1750 100),Z5764,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6876 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3596⟩,⟨⟨(R u7 Z716 7),(R Z5260 u86 86),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1931,Z5918,Z1931,Z1931⟩,⟨(R Z2662 u116 116),Z7212,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4654,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u24 24) u54 54),Z5399,(R (R Z1102 u24 24) u54 54),(R (R Z1102 u24 24) u54 54)⟩,⟨(R Z2162 u46 46),Z6376,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z440,(R (R Z4856 u56 56) u120 120),Z440,Z440⟩,⟨Z1499,Z5534,Z1499,Z1499⟩,⟨Z2306,Z6723,Z2306,Z2306⟩,Z3386⟩,⟨⟨Z581,Z5014,Z581,Z581⟩,⟨(R u100 Z1793 100),Z5792,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2512 57),Z6896,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3670⟩,⟨⟨(R u96 Z800 96),(R Z5283 u86 86),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨Z1966,Z6010,Z1966,Z1966⟩,⟨Z2752,Z7278,Z2752,Z2752⟩,Z3878⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4745,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u121 Z1270 121),(R Z5424 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2209,Z6460,Z2209,Z2209⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z478,Z4874,Z478,Z478⟩,⟨(R u96 (R u88 Z1641 88) 96),Z5577,(R u96 (R u88 Z1641 88) 96),(R u96 (R u88 Z1641 88) 96)⟩,⟨(R u126 Z2380 126),Z6764,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3454⟩,⟨⟨Z632,(R (R Z5044 u56 56) u120 120),Z632,Z632⟩,⟨(R (R u100 Z1865 100) u116 116),Z5818,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2563,Z6941,Z2563,Z2563⟩,Z3727⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5304 u56 56) u86 86) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z6084,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2840 63),(R Z7393 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4313 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z942 u20 20),Z5363,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u100 Z2057 100),Z6222,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u121 Z2953 121),Z7601,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4790,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1347 28),(R Z5471 u91 91),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,Z6632,Z2249,Z2249⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z519,(R Z4931 u86 86),Z519,Z519⟩,⟨Z1712,(R (R Z5747 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2438,Z6857,Z2438,Z2438⟩,Z3538⟩,⟨⟨Z689,(R (R Z5215 u86 86) u91 91),Z689,Z689⟩,⟨Z1909,(R (R Z5854 u56 56) u120 120),Z1909,Z1909⟩,⟨Z2630,Z7179,Z2630,Z2630⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4579 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1049,Z5384,Z1049,Z1049⟩,⟨(R u121 Z2123 121),Z6304,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7831,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4809 u91 91),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1459,(R Z5490 u91 91),Z1459,Z1459⟩,⟨Z2278,Z6680,Z2278,Z2278⟩,Z3351⟩,⟨⟨(R u28 Z558 28),(R Z4962 u91 91),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u100 Z1754 100),(R (R Z5771 u56 56) u120 120),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2487,(R Z6881 u116 116),Z2487,Z2487⟩,Z3613⟩,⟨⟨(R u7 Z723 7),(R Z5268 u86 86),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5950,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2668,(R Z7225 u116 116),Z2668,Z2668⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4682 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),Z5404,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6392,Z2183,Z2183⟩,(R u121 Z3046 121)⟩,⟨⟨Z453,Z4861,Z453,Z453⟩,⟨(R u62 Z1518 62),Z5551,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6731,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨(R Z596 u92 92),Z5019,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u100 Z1799 100),Z5797,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 Z2525 57),Z6900,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3690⟩,⟨⟨(R u1 Z814 1),(R Z5288 u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1973,Z6020,Z1973,Z1973⟩,⟨Z2767,Z7286,Z2767,Z2767⟩,Z3882⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4768 u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,(R (R (R Z5428 u56 56) u91 91) u120 120),Z1288,Z1288⟩,⟨Z2214,Z6476,Z2214,Z2214⟩,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨Z482,(R (R Z4880 u56 56) u120 120),Z482,Z482⟩,⟨Z1659,(R (R Z5584 u56 56) u120 120),Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6787,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3470⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5052,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R u100 Z1869 100) u116 116),Z5824,(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R Z2582 u54 54),(R Z6957 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3738⟩,⟨⟨Z869,(R (R (R Z5310 u56 56) u86 86) u120 120),Z869,Z869⟩,⟨(R u71 Z2010 71),Z6124,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2873 u87 87) u120 120) u127 127),Z7456,(R (R (R Z2873 u87 87) u120 120) u127 127),(R (R (R Z2873 u87 87) u120 120) u127 127)⟩,(R Z4062 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4357 u56 56) u91 91) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5370 u56 56) u120 120),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R Z2080 u72 72) u120 120),Z6236,(R (R Z2080 u72 72) u120 120),(R (R Z2080 u72 72) u120 120)⟩,⟨(R u121 Z2957 121),(R Z7628 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4794,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z1398 28),(R Z5476 u91 91),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2258,Z6644,Z2258,Z2258⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4937 u91 91),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨(R Z1735 u36 36),Z5754,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2453 u79 79) u127 127),Z6864,(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3570⟩,⟨⟨(R Z701 u94 94),(R (R Z5220 u86 86) u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1919 u69 69),(R (R Z5860 u56 56) u120 120),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2652,Z7193,Z2652,Z2652⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4602,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z5388,(R (R (R Z1073 u69 69) u86 86) u87 87),(R (R (R Z1073 u69 69) u86 86) u87 87)⟩,⟨Z2131,Z6328,Z2131,Z2131⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7852 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4818,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u61 61),(R (R (R Z5496 u56 56) u91 91) u120 120),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u100 Z2282 100),Z6700,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3357⟩,⟨⟨Z564,Z4973,Z564,Z564⟩,⟨Z1758,Z5777,Z1758,Z1758⟩,⟨Z2501,Z6886,Z2501,Z2501⟩,Z3644⟩,⟨⟨Z771,(R Z5273 u86 86),Z771,Z771⟩,⟨Z1953,Z5968,Z1953,Z1953⟩,⟨Z2719,Z7261,Z2719,Z2719⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4711 u56 56) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,Z5410,Z1235,Z1235⟩,⟨Z2188,Z6424,Z2188,Z2188⟩,Z3071⟩,⟨⟨Z461,(R (R Z4865 u56 56) u120 120),Z461,Z461⟩,⟨Z1553,Z5560,Z1553,Z1553⟩,⟨Z2334,Z6749,Z2334,Z2334⟩,Z3427⟩,⟨⟨Z602,(R (R Z5026 u56 56) u120 120),Z602,Z602⟩,⟨(R u100 Z1846 100),Z5803,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u121 Z2542 121),Z6910,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3708⟩,⟨⟨(R u1 Z827 1),(R Z5294 u86 86),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1977,Z6029,Z1977,Z1977⟩,⟨(R u126 Z2803 126),Z7291,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3967⟩⟩,⟨⟨⟨Z247,(R Z4774 u86 86),Z247,Z247⟩,⟨(R u28 Z1300 28),(R Z5457 u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2226,Z6492,Z2226,Z2226⟩,(R u126 Z3200 126)⟩,⟨⟨Z486,(R (R Z4886 u56 56) u120 120),Z486,Z486⟩,⟨(R u1 Z1672 1),Z5715,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2394 126),(R Z6791 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3486⟩,⟨⟨Z652,(R Z5199 u86 86),Z652,Z652⟩,⟨Z1885,(R (R Z5829 u56 56) u120 120),Z1885,Z1885⟩,⟨Z2605,(R Z7029 u116 116),Z2605,Z2605⟩,Z3758⟩,⟨⟨(R Z888 u20 20),(R Z5318 u91 91),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u71 Z2018 71),Z6152,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2933 57),Z7469,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R Z4246 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4390,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5375,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u57 Z2093 57),Z6260,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2961 121),Z7682,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4799 u91 91),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R Z5481 u91 91),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u100 Z2270 100),Z6658,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3319⟩,⟨⟨Z548,Z4946,Z548,Z548⟩,⟨Z1743,Z5759,Z1743,Z1743⟩,⟨Z2463,Z6869,Z2463,Z2463⟩,Z3586⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5232 u56 56) u86 86) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1923 u69 69),Z5878,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2658,Z7199,Z2658,Z2658⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4634,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z5394 u56 56) u120 120),Z1082,Z1082⟩,⟨Z2151,Z6345,Z2151,Z2151⟩,(R u57 Z3021 57)⟩,⟨⟨(R u65 Z428 65),Z4824,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1495 u94 94),(R Z5501 u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u100 Z2286 100),Z6708,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3376⟩,⟨⟨Z574,Z5008,Z574,Z574⟩,⟨(R Z1788 u36 36),(R (R Z5786 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2505,Z6892,Z2505,Z2505⟩,Z3651⟩,⟨⟨(R Z781 u32 32),(R Z5278 u86 86),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1960,Z5984,Z1960,Z1960⟩,⟨(R (R Z2740 u54 54) u61 61),Z7267,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3874⟩⟩,⟨⟨⟨Z141,Z4735,Z141,Z141⟩,⟨(R u57 Z1248 57),(R Z5420 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6438,Z2198,Z2198⟩,(R Z3118 u116 116)⟩,⟨⟨Z472,Z4870,Z472,Z472⟩,⟨(R u63 Z1572 63),Z5564,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2345,Z6760,Z2345,Z2345⟩,Z3445⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨(R u100 Z1853 100),(R (R Z5811 u56 56) u120 120),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u121 Z2550 121),Z6916,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3716⟩,⟨⟨(R u65 Z843 65),(R Z5299 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1987 7),Z6056,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2825,(R Z7305 u116 116),Z2825,Z2825⟩,Z4014⟩⟩,⟨⟨⟨Z269,(R Z4778 u86 86),Z269,Z269⟩,⟨Z1322,(R Z5462 u91 91),Z1322,Z1322⟩,⟨Z2239,Z6588,Z2239,Z2239⟩,(R u126 Z3205 126)⟩,⟨⟨Z490,Z4892,Z490,Z490⟩,⟨(R u65 Z1692 65),Z5728,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2404 63),Z6815,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3501⟩,⟨⟨Z666,(R Z5203 u86 86),Z666,Z666⟩,⟨Z1897,(R (R Z5835 u56 56) u120 120),Z1897,Z1897⟩,⟨Z2611,(R Z7034 u116 116),Z2611,Z2611⟩,Z3763⟩,⟨⟨(R u84 Z904 84),(R Z5323 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2023 71),Z6176,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2945 57),(R Z7481 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4282⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31558 ok31558)
