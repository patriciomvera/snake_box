import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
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
private def s37358 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (node (lf 2214830105) (lf 8043555121041219354652) (lf 2214830105) (lf 2214830105)) (node (lf 14027382981) (lf 8559955859918876213260) (lf 14027382981) (lf 14027382981)) (node (lf 135805324288199) (lf 7969903263730184568880) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 352267) (lf 116557292929035) (lf 352267) (lf 352267)) (node (lf 11068532865974057410602) (lf 954857686519414828) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 8117504253868195217548) (lf 7305604288900155785236) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 131407076245678)) (node (node (lf 14027071633) (lf 837769595309211702) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578662) (lf 9150566957436944203852) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564352151) (lf 909828289865531414) (lf 14564352151) (lf 14564352151)) (lf 210014640652350)) (node (node (lf 102814874558611) (lf 119854284357643) (lf 102814874558611) (lf 102814874558611)) (node (lf 17248542897) (lf 7969669054559328321544) (lf 17248542897) (lf 17248542897)) (node (lf 995415378645057692) (lf 936849888300892192) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260711))) (node (node (node (lf 1204357) (lf 3506533) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 8486340029205837201436) (lf 15235113123) (lf 15235113123)) (node (lf 15638143185) (lf 6125039685380314759180) (lf 15638143185) (lf 15638143185)) (node (lf 7047274597) (lf 1044946176573243466) (lf 7047274597) (lf 7047274597))) (node (node (lf 95118293049477) (lf 119856096296984) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719399) (lf 7822338321638029361206) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 828753600833699860) (lf 14027448523) (lf 14027448523)) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 100064887177270) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 1117009263874408532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568621060246) (lf 7969903249436533407766) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3547567)) (node (node (lf 33537051025421) (lf 136347495825415) (lf 33537051025421) (lf 33537051025421)) (node (lf 5570617411) (lf 7010510420318724866056) (lf 5570617411) (lf 5570617411)) (node (lf 1585318752055656480) (lf 828755801064947750) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3506545) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 981870488190664732) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221763) (lf 828759097855049740) (lf 120410282221763) (lf 120410282221763)) (node (lf 15906463915) (lf 8781560015069509140550) (lf 15906463915) (lf 15906463915))) (node (node (lf 1302673) (lf 954848892238331932) (lf 1302673) (lf 1302673)) (node (lf 12819226791) (lf 9150611981338590085174) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226540220432) (lf 7674728321559367811092) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 8121147495)) (node (node (lf 954848892909928580) (lf 102262098051083) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 792721503199559712) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287955625000986) (lf 7453277323980437848090) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3260687)) (node (node (lf 121506840682637) (lf 94565516541976) (lf 121506840682637) (lf 121506840682637)) (node (lf 55530505150469) (lf 972878683709308936) (lf 55530505150469) (lf 55530505150469)) (node (lf 15504007331) (lf 8560145025396877279270) (lf 15504007331) (lf 15504007331)) (lf 3309887))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 10994520702000933650442) (lf 7527109346167288709164) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 100344827939109294114947084) (lf 8781559983183671934988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315497005)) (node (node (lf 3288473613) (lf 918828887084204043) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 981886980865081402) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 828753600967917590) (lf 1744981) (lf 1744981)) (lf 136904835801273)) (node (node (lf 48929945346057) (lf 981901276059746388) (lf 48929945346057) (lf 48929945346057)) (node (lf 4228341791) (lf 5903624711100845686792) (lf 4228341791) (lf 4228341791)) (node (lf 761947) (lf 7305658338692754096160) (lf 761947) (lf 761947)) (lf 3162395)) (node (node (lf 6375596055) (lf 1117004865827602456) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 8560199052099731406856) (lf 15369543813) (lf 15369543813)) (node (lf 1062977070778040516) (lf 7453340383171314171946) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3244363)))) (node (node (node (node (lf 548869) (lf 3490139) (lf 548869) (lf 548869)) (node (lf 10805813393) (lf 9150359765465805717532) (lf 10805813393) (lf 10805813393)) (node (lf 14564335815) (lf 6124994649384040972300) (lf 14564335815) (lf 14564335815)) (node (lf 127008828350631) (lf 909831590682116158) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1400971) (lf 85771235328024) (lf 1400971) (lf 1400971)) (node (lf 11068532865974057410572) (lf 981879284283686956) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 8707854109071898083468) (lf 6272613642368306118676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 954863185621057590) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957927) (lf 1035940071998275660) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667271) (lf 1044936278686892054) (lf 16577667271) (lf 16577667271)) (lf 3162371)) (node (node (lf 120407194820755) (lf 1117012563684425818) (lf 120407194820755) (lf 120407194820755)) (node (lf 17248493729) (lf 7453178234893030866952) (lf 17248493729) (lf 17248493729)) (node (lf 778319) (lf 1071957877122252832) (lf 778319) (lf 778319)) (lf 3408169))) (node (node (node (lf 1204359) (lf 3424615) (lf 1204359) (lf 1204359)) (node (lf 1876141) (lf 8043699236229295472668) (lf 1876141) (lf 1876141)) (node (lf 1044953874766020804) (lf 7305631306099873546252) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 66528037642341) (lf 1071984267011932264) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6346382602072256233604) (lf 126450682494987) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 13893198023) (lf 7674593213570546450452) (lf 13893198023) (lf 13893198023)) (lf 2023651)) (node (node (lf 46731190542357) (lf 918836587625283642) (lf 46731190542357) (lf 46731190542357)) (node (lf 1515703) (lf 1035947768579670106) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 6125039693076896153626) (lf 1777753) (lf 1777753)) (lf 3227913)) (node (node (lf 85837127537679366701088780) (lf 774704900767711256) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 15235326147) (lf 8191102041038283653128) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 7453277330577507614758) (lf 1859683) (lf 1859683)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3252619) (lf 4630683653) (lf 4630683653)) (node (lf 3288653833) (lf 9150611967044938924060) (lf 3288653833) (lf 3288653833)) (node (lf 14698504387) (lf 909828289194442764) (lf 14698504387) (lf 14698504387)) (node (lf 15235375275) (lf 8191291228506517274698) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433739) (lf 1026906486276390940) (lf 1433739) (lf 1433739)) (node (lf 3288719405) (lf 8043699252721969889338) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 8781559987581718446100) (lf 1728595) (lf 1728595)) (lf 7986798647)) (node (node (lf 84022336846697872777953286) (lf 1116994971498381370) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 104466155454634) (lf 1071947978631921702) (lf 104466155454634) (lf 104466155454634)) (node (lf 122610379350171) (lf 999900282681540634) (lf 122610379350171) (lf 122610379350171)) (lf 3195157)) (node (node (lf 990879889489084556) (lf 100063074762776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11953940565911115702276) (lf 7231979435594699227144) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 59930162520133) (lf 8191246172719034187814) (lf 59930162520133) (lf 59930162520133)) (lf 3195205))) (node (node (node (lf 1122439) (lf 3539325) (lf 1122439) (lf 1122439)) (node (lf 11611234467) (lf 8486340038001930223660) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 6493929535256949604372) (lf 121510062301387) (lf 121510062301387)) (lf 15906676941)) (node (node (lf 5435957257) (lf 981879282806915083) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 9150611983537613340730) (lf 12282388627) (lf 12282388627)) (node (lf 102762974726248130400632852) (lf 7453232285785140805654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1153058409375531192)) (node (node (lf 48930482233353) (lf 1035944471588290644) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819325111) (lf 7453151213295266594824) (lf 12819325111) (lf 12819325111)) (node (lf 761941) (lf 8191102054232423186464) (lf 761941) (lf 761941)) (lf 3293467)) (node (node (lf 12819112095) (lf 1117009263874179096) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 5903624713299868942348) (lf 1630279) (lf 1630279)) (node (lf 57731273252903) (lf 7674755355251759988778) (lf 57731273252903) (lf 57731273252903)) (lf 3391821)))) (node (node (node (node (lf 286731) (lf 3408225) (lf 286731) (lf 286731)) (node (lf 1368227) (lf 8412535038512355262492) (lf 1368227) (lf 1368227)) (node (lf 14564253833) (lf 7969669056758351577100) (lf 14564253833) (lf 14564253833)) (node (lf 9076870068535266394310) (lf 1071964475802632260) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 80999653353768227677749252) (lf 100064886702104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9150611975841031946284) (lf 11611234445) (lf 11611234445)) (node (lf 6376005711) (lf 7231844334202947633172) (lf 6376005711) (lf 6376005711)) (lf 13577312605488510992432)) (node (node (lf 10403094675) (lf 1026920779659116598) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 8486484175180238897236) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005335) (lf 8781505945485701529622) (lf 14967005335) (lf 14967005335)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 125353654616164) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 140750240546976) (lf 7010483398720960593928) (lf 140750240546976) (lf 140750240546976)) (node (lf 14967070879) (lf 7453376406470775062560) (lf 14967070879) (lf 14967070879)) (lf 3195179))) (node (node (node (lf 1335435) (lf 3285391) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 9150503880653881835548) (lf 1368103) (lf 1368103)) (node (lf 1044953874766020744) (lf 6494001588452941152268) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15638257893) (lf 7969903271426765963326) (lf 15638257893) (lf 15638257893))) (node (node (lf 7527046286980775231620) (lf 136348770959384) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7449600047) (lf 954863184077553718) (lf 7449600047) (lf 7449600047)) (node (lf 16040714439) (lf 7453250299084138692628) (lf 16040714439) (lf 16040714439)) (lf 1859763)) (node (node (lf 10182981044251920580612) (lf 981886982408585274) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1531963) (lf 9150621013826612281444) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7305631313796454940698) (lf 8120901657) (lf 8120901657)) (lf 3195149)) (node (node (lf 85837127663781805736230924) (lf 1116978477548142616) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14161633475) (lf 7010555456314998652936) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 909828290939273254) (lf 6913024067) (lf 6913024067)) (lf 3391803))) (node (node (node (lf 13221568645) (lf 3449251) (lf 13221568645) (lf 13221568645)) (node (lf 162734700625958) (lf 6863008545114027376684) (lf 162734700625958) (lf 162734700625958)) (node (lf 44535388921869) (lf 7969849200743446724620) (lf 44535388921869) (lf 44535388921869)) (node (lf 129757540335786) (lf 8781695125257353756746) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1695879) (lf 85771236016156) (lf 1695879) (lf 1695879)) (node (lf 7583703057) (lf 9150503897146556252218) (lf 7583703057) (lf 7583703057)) (node (lf 14698586323) (lf 6125039690877872898070) (lf 14698586323) (lf 14698586323)) (lf 2023655)) (node (node (lf 10671546515) (lf 1026932874555457612) (lf 10671546515) (lf 10671546515)) (node (lf 855786745484361882) (lf 5903588682303826657288) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 7453376403172240179226) (lf 122610245001371) (lf 122610245001371)) (lf 3162391)) (node (node (lf 2214846491) (lf 981886979388424216) (lf 2214846491) (lf 2214846491)) (node (lf 117111747289283) (lf 7453367386077380771848) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604257418382426180) (lf 8560199068592405823526) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162439))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 12550791339) (lf 8043699245025388494892) (lf 12550791339) (lf 12550791339)) (node (lf 130305886871749) (lf 7674521155976508391444) (lf 130305886871749) (lf 130305886871749)) (lf 7584211047)) (node (node (lf 9731940489) (lf 1035922479140667399) (lf 9731940489) (lf 9731940489)) (node (lf 12416606357) (lf 8043735291414593568844) (lf 12416606357) (lf 12416606357)) (node (lf 119311307415701) (lf 8560036930209727168534) (lf 119311307415701) (lf 119311307415701)) (lf 761917)) (node (node (lf 50031738724379) (lf 1117009265149542484) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292319) (lf 8559955857719852957704) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 7453277327278972731424) (lf 6241820701) (lf 6241820701)) (lf 3490077)) (node (node (lf 14966579355) (lf 1035953265466703896) (lf 14966579355) (lf 14966579355)) (node (lf 1468229558850871302) (lf 828743704692031500) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 108203214755541699262988326) (lf 909828291610361904) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3211601)))) (node (node (node (node (lf 548899) (lf 3375461) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 7527109337371195686940) (lf 11476983971) (lf 11476983971)) (node (lf 14027366537) (lf 7010456379322219577356) (lf 14027366537) (lf 14027366537)) (node (lf 9076870067985174806694) (lf 1071965575314260038) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112709673787525) (lf 112159514787864) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218125) (lf 7822257256844736544822) (lf 15906218125) (lf 15906218125)) (node (lf 7449731147) (lf 7969714097152671875092) (lf 7449731147) (lf 7449731147)) (lf 958563)) (node (node (lf 12013723795) (lf 1035927976698888203) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 1026937270790029396) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716375) (lf 7674737329858134196246) (lf 16577716375) (lf 16577716375)) (lf 3350935)) (node (node (lf 1286173) (lf 126453166243942) (lf 1286173) (lf 1286173)) (node (lf 4765294659) (lf 7969714090555602108424) (lf 4765294659) (lf 4765294659)) (node (lf 6376005665) (lf 8191264183819008819232) (lf 6376005665) (lf 6376005665)) (lf 3326251))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 6912663591) (lf 954848890426392604) (lf 6912663591) (lf 6912663591)) (node (lf 12175202411205714526218) (lf 8560036924712169029644) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16040960227) (lf 8560199085085080240196) (lf 16040960227) (lf 16040960227))) (node (node (lf 647199) (lf 837755301658050588) (lf 647199) (lf 647199)) (node (lf 16040468655) (lf 981884781841825846) (lf 16040468655) (lf 16040468655)) (node (lf 62127843434573) (lf 909828289731313684) (lf 62127843434573) (lf 62127843434573)) (lf 958565)) (node (node (lf 10537312389) (lf 1035930177937129530) (lf 10537312389) (lf 10537312389)) (node (lf 11584834534455804051498) (lf 720652914045222924) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 16711885013) (lf 7231871359099246788634) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 86322065875085) (lf 954857684640038936) (lf 86322065875085) (lf 86322065875085)) (node (lf 46734412128323) (lf 882806691161735176) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789635) (lf 1044936279760633894) (lf 15369789635) (lf 15369789635)) (lf 3162431))) (node (node (node (lf 1220741) (lf 3187075) (lf 1220741) (lf 1220741)) (node (lf 32438613270563) (lf 8412535047308448284716) (lf 32438613270563) (lf 32438613270563)) (node (lf 51132727140365) (lf 7674755338759085572108) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194637) (lf 8781695132953935151192) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600842271574581133446) (lf 819749699241558060) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318457409680) (lf 954865383100809274) (lf 97318457409680) (lf 97318457409680)) (node (lf 1728707) (lf 7674566193072293806102) (lf 1728707) (lf 1728707)) (lf 13872496543863466164312)) (node (node (lf 13745439023113) (lf 112157702848523) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423171021246398492) (lf 7453115184498247565320) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 999920078253801626) (lf 8781559990880253329434) (lf 999920078253801626) (lf 999920078253801626)) (lf 3293463)) (node (node (lf 2080595991) (lf 1116994970222805016) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 8191246156226359771144) (lf 15369609413) (lf 15369609413)) (node (lf 15369789637) (lf 891813892698193962) (lf 15369789637) (lf 15369789637)) (lf 3293511))) (node (node (node (lf 79174032212100) (lf 9059893259) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055131661) (lf 9150503889449974857772) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 6125012668180596998164) (lf 121510062301325) (lf 121510062301325)) (lf 7449927727)) (node (node (lf 10805715081) (lf 94567329038380) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 9150539935839179931724) (lf 1499191) (lf 1499191)) (node (lf 990909030104334484) (lf 8560081966206000955414) (lf 990909030104334484) (lf 990909030104334484)) (lf 1941725)) (node (node (lf 85232590957989897477251082) (lf 1035947767908483083) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308721) (lf 828744803935240200) (lf 12819308721) (lf 12819308721)) (node (lf 14832853149) (lf 855785095008075808) (lf 14832853149) (lf 14832853149)) (lf 3244321)) (node (node (lf 8191210140627843104918) (lf 1117019159478976536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503777987) (lf 7453151215494289850380) (lf 15503777987) (lf 15503777987)) (node (lf 128108608643239) (lf 7453367408067613327408) (lf 128108608643239) (lf 128108608643239)) (lf 3391829))))) (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 2214797329) (lf 8412490002516081475612) (lf 2214797329) (lf 2214797329)) (node (lf 14564253893) (lf 8781316788803793485836) (lf 14564253893) (lf 14564253893)) (node (lf 135805324288167) (lf 7969930285327948841008) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 614411) (lf 126452897726475) (lf 614411) (lf 614411)) (node (lf 11068532859376786292748) (lf 9150539918246993887276) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 7453178241490100633620) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 62129856946257)) (node (node (lf 14027202705) (lf 837769595577647158) (lf 14027202705) (lf 14027202705)) (node (lf 11437512784544503578646) (lf 8486529206778466173004) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054535) (lf 936849887629803542) (lf 14967054535) (lf 14967054535)) (lf 210014640521278)) (node (node (lf 120407060603027) (lf 1117012562409111559) (lf 120407060603027) (lf 120407060603027)) (node (lf 17248542881) (lf 8191029983444245594120) (lf 17248542881) (lf 17248542881)) (node (lf 1826911) (lf 972878685319921696) (lf 1826911) (lf 1826911)) (lf 3309863))) (node (node (node (lf 1335429) (lf 3539301) (lf 1335429) (lf 1335429)) (node (lf 1417379) (lf 837755300114546716) (lf 1417379) (lf 1417379)) (node (lf 14564335753) (lf 6272613637970259607564) (lf 14564335753) (lf 14564335753)) (node (lf 66528037642343) (lf 972891881070067792) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112710479093893) (lf 125353386082328) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228259887) (lf 8043699250522946633782) (lf 4228259887) (lf 4228259887)) (node (lf 14027448519) (lf 7010510426915794632724) (lf 14027448519) (lf 14027448519)) (lf 811059)) (node (node (lf 1220629) (lf 1116992772206690358) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 8486529214475047567450) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108004269683425430) (lf 8191264178321450680342) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3383707)) (node (node (lf 18143888187405) (lf 136348502524016) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 7305658325498614562824) (lf 13356277955) (lf 13356277955)) (node (lf 1585318752055590944) (lf 7453250308979743342630) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3309873))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 9150566931048665137180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13758980291) (lf 7453277316283856453644) (lf 13758980291) (lf 13758980291)) (node (lf 16040878283) (lf 8560289158177139441734) (lf 16040878283) (lf 16040878283))) (node (node (lf 1433745) (lf 981870489734168604) (lf 1433745) (lf 1433745)) (node (lf 16040452263) (lf 9150620988537844842550) (lf 16040452263) (lf 16040452263)) (node (lf 14027448525) (lf 7674755343157132083220) (lf 14027448525) (lf 14027448525)) (lf 8121147447)) (node (node (lf 1237015) (lf 102263910432826) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 792724801734443046) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765570287955624935450) (lf 891813891624452122) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3293455)) (node (node (lf 121506572181645) (lf 1116987273641295896) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042021381) (lf 999900281473581064) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859779) (lf 7453367402570055188518) (lf 1859779) (lf 1859779)) (lf 3350935))) (node (node (node (lf 188423) (lf 3441021) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 7822257251347178405932) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939107644646129676) (lf 8560262104693537964044) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1941733)) (node (node (lf 5435957261) (lf 918828891312324652) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 9150566947541339553850) (lf 1466515) (lf 1466515)) (node (lf 46734814781461) (lf 7010510428015306260502) (lf 46734814781461) (lf 46734814781461)) (lf 1153058410315186392)) (node (node (lf 18143619751945) (lf 981901276328181844) (lf 18143619751945) (lf 18143619751945)) (node (lf 4228309039) (lf 6124985639985762959368) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 7453232291282698944544) (lf 6241869909) (lf 6241869909)) (lf 3195163)) (node (node (lf 6375858207) (lf 1026937269984591896) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 8781559980984648679432) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 7453367404769078444074) (lf 1892455) (lf 1892455)) (lf 3260747)))) (node (node (node (node (lf 155655) (lf 3539291) (lf 155655) (lf 155655)) (node (lf 88521290514576) (lf 7527091322972686172188) (lf 88521290514576) (lf 88521290514576)) (node (lf 15638077639) (lf 7231799293808627335180) (lf 15638077639) (lf 15638077639)) (node (lf 135805726941351) (lf 1044939579503476798) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1663115) (lf 94567060045848) (lf 1663115) (lf 1663115)) (node (lf 11879686315) (lf 9150566939844758159404) (lf 11879686315) (lf 11879686315)) (node (lf 1695823) (lf 6493974571253223391252) (lf 1695823) (lf 1695823)) (lf 62129722499121)) (node (node (lf 1812127763) (lf 954863185889493046) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 9150621000632472748108) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564253847) (lf 1071957876451164182) (lf 14564253847) (lf 14564253847)) (lf 3195139)) (node (node (lf 120409073901723) (lf 1035953265466703883) (lf 120409073901723) (lf 120409073901723)) (node (lf 17248428193) (lf 6125039683181291503624) (lf 17248428193) (lf 17248428193)) (node (lf 778271) (lf 7231979448788838760480) (lf 778271) (lf 778271)) (lf 3424553))) (node (node (node (lf 1335431) (lf 3457383) (lf 1335431) (lf 1335431)) (node (lf 15369347205) (lf 8412634117704157593628) (lf 15369347205) (lf 15369347205)) (node (lf 972891882010476680) (lf 7453205258689818394636) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7584161893) (lf 7453367415764194721854) (lf 7584161893) (lf 7584161893))) (node (node (lf 7526974222789667537028) (lf 9060614168) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449468971) (lf 8043735279319965663286) (lf 7449468971) (lf 7449468971)) (node (lf 14966972619) (lf 8191102047635353419796) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 46730922074117) (lf 918836587893719098) (lf 46730922074117) (lf 46730922074117)) (node (lf 16711622839) (lf 9150621008329054142554) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 6272613645666841002010) (lf 8120901717) (lf 8120901717)) (lf 3260681)) (node (node (lf 85837127663781805736280084) (lf 837755296490422296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 13624729795) (lf 8560036922513145774088) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 855785095410728998) (lf 6913040483) (lf 6913040483)) (lf 3506487))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 7046832167) (lf 1035913683719208988) (lf 7046832167) (lf 7046832167)) (node (lf 8043708269824413548682) (lf 936849886958714892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 130857723248842) (lf 8191327257303536304202) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1695883) (lf 1035913685262712860) (lf 1695883) (lf 1695883)) (node (lf 7583703087) (lf 8412634134196832010298) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 5903651740395191353366) (lf 6107603027) (lf 6107603027)) (lf 16712130791)) (node (node (lf 10256524826167014998022) (lf 954875280248963148) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 104466155454618) (lf 101166881873968) (lf 104466155454618) (lf 104466155454618)) (node (lf 121510733373595) (lf 1044936278955327514) (lf 121510733373595) (lf 121510733373595)) (lf 3227925)) (node (node (lf 990878240020267148) (lf 1116992771199516696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13758931139) (lf 7305766411889671651336) (lf 13758931139) (lf 13758931139)) (node (lf 107598678076773038304280644) (lf 7674755353052736733222) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3227973))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 12550774955) (lf 837764096207568940) (lf 12550774955) (lf 12550774955)) (node (lf 130306155323595) (lf 828744804740546580) (lf 130306155323595) (lf 130306155323595)) (lf 15906676909)) (node (node (lf 3288604689) (lf 981879286095626284) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 1035930176393625658) (lf 12550824099) (lf 12550824099)) (node (lf 102762974726246480931749908) (lf 7674593214670058078230) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 958573)) (node (node (lf 10330573015638421454868) (lf 1035944469373550603) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819325103) (lf 7674512142180183867400) (lf 12819325103) (lf 12819325103)) (node (lf 761933) (lf 8560036935707285307424) (lf 761933) (lf 761933)) (lf 3326235)) (node (node (lf 14966595743) (lf 1026940568519524376) (lf 14966595743) (lf 14966595743)) (node (lf 1468216364241534982) (lf 6124985642184786214924) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 61029808136231) (lf 7969903260431649685546) (lf 61029808136231) (lf 61029808136231)) (lf 3457357)))) (node (node (node (node (lf 548875) (lf 3440993) (lf 548875) (lf 548875)) (node (lf 1400995) (lf 8486322014807327686684) (lf 1400995) (lf 1400995)) (node (lf 15637995657) (lf 6125012663782550487052) (lf 15637995657) (lf 15637995657)) (node (lf 8781695141208057757862) (lf 909835988728627270) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000833945388945089052676) (lf 102263641554968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879686285) (lf 1035922479812231212) (lf 11879686285) (lf 11879686285)) (node (lf 7449747535) (lf 7305631310497920057364) (lf 7449747535) (lf 7449747535)) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 1026920777309929483) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 981901274516242516) (lf 135802102669479) (lf 135802102669479)) (node (lf 14161600663) (lf 7453367393773962166294) (lf 14161600663) (lf 14161600663)) (lf 3260675)) (node (node (lf 8043618172539944263818) (lf 1117018059967332363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140750240481440) (lf 7305631303900850290696) (lf 140750240481440) (lf 140750240481440)) (node (lf 122610177917086) (lf 8560181050895361425440) (lf 122610177917086) (lf 122610177917086)) (lf 3244331))) (node (node (node (lf 1597579) (lf 3309935) (lf 1597579) (lf 1597579)) (node (lf 3691307043) (lf 8043735265026314502172) (lf 3691307043) (lf 3691307043)) (node (lf 1044953874766004360) (lf 828753600296828940) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 16712016103) (lf 8191264200311683235902) (lf 16712016103) (lf 16712016103))) (node (node (lf 253969) (lf 774704907143184412) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 9150539923744552026166) (lf 11879702699) (lf 11879702699)) (node (lf 16040845519) (lf 7453277320681902964756) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 10537312403) (lf 981886982677020730) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399027) (lf 1117018059967430756) (lf 34638710399027) (lf 34638710399027)) (node (lf 1777877) (lf 7453205266386399789082) (lf 1777877) (lf 1777877)) (lf 3244301)) (node (node (lf 88521223397525) (lf 819749693805658136) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235375299) (lf 7453277314084833198088) (lf 15235375299) (lf 15235375299)) (node (lf 6913024035) (lf 936849888703545382) (lf 6913024035) (lf 6913024035)) (lf 3522875))) (node (node (node (lf 10000375941) (lf 3473785) (lf 10000375941) (lf 10000375941)) (node (lf 162734700544008) (lf 7527091331768779194412) (lf 162734700544008) (lf 162734700544008)) (node (lf 59928551710789) (lf 7453367388276404027404) (lf 59928551710789) (lf 59928551710789)) (node (lf 130857051963562) (lf 8560262142076933308496) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433759) (lf 1116978478555529244) (lf 1433759) (lf 1433759)) (node (lf 11216124826914795126800) (lf 8043735281518988918842) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 6493974572352735019030) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 12282159251) (lf 1035940073541779532) (lf 12282159251) (lf 12282159251)) (node (lf 4094124077) (lf 6124949611188743929864) (lf 4094124077) (lf 4094124077)) (node (lf 120410684874907) (lf 7969885237237047148570) (lf 120410684874907) (lf 120410684874907)) (lf 3211543)) (node (node (lf 2214846487) (lf 1026922976333217816) (lf 2214846487) (lf 2214846487)) (node (lf 125907840311491) (lf 7674728314962298044424) (lf 125907840311491) (lf 125907840311491)) (node (lf 13134604257418583777348) (lf 8560289140584953397286) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211591))) (node (node (node (lf 1677795333) (lf 3473791) (lf 1677795333) (lf 1677795333)) (node (lf 12550758563) (lf 8412634126500250615852) (lf 12550758563) (lf 12550758563)) (node (lf 112713566560397) (lf 7969669061156398088212) (lf 112713566560397) (lf 112713566560397)) (lf 7584211023)) (node (node (lf 10805715085) (lf 1035922481355735084) (lf 10805715085) (lf 10805715085)) (node (lf 1466517) (lf 8412670172889455689804) (lf 1466517) (lf 1466517)) (node (lf 990910679573217476) (lf 7453250300183650320406) (lf 990910679573217476) (lf 990910679573217476)) (lf 1711431637323710524)) (node (node (lf 50031738740763) (lf 1026940568519524359) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 5903633718300100444168) (lf 105015911309487) (lf 105015911309487)) (node (lf 6241755165) (lf 7674638256163890004000) (lf 6241755165) (lf 6241755165)) (lf 3522845)) (node (node (lf 12819095703) (lf 125351842578456) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106338197510) (lf 7010429357724455305228) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118569510) (lf 1044936280431722544) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 7822257242551085383708) (lf 12013854883) (lf 12013854883)) (node (lf 15638143173) (lf 7305604284502109274124) (lf 15638143173) (lf 15638143173)) (node (lf 1908841) (lf 936859785516154954) (lf 1908841) (lf 1908841))) (node (node (lf 95118293082253) (lf 116557292929048) (lf 95118293082253) (lf 95118293082253)) (node (lf 1062946280693907596) (lf 8043618185729653817398) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6375989319) (lf 8191075026037589147668) (lf 6375989319) (lf 6375989319)) (lf 974947)) (node (node (lf 14161207443) (lf 1035927979182309430) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 9150611997831264501844) (lf 105015642742935) (lf 105015642742935)) (node (lf 16577519767) (lf 7969885235038023893014) (lf 16577519767) (lf 16577519767)) (lf 3449251)) (node (node (lf 18143888236565) (lf 1117019160485757030) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033730115) (lf 8191075019440519381000) (lf 5033730115) (lf 5033730115)) (node (lf 6241787937) (lf 8560226086891635212320) (lf 6241787937) (lf 6241787937)) (lf 3391789))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88859811120685952352403462) (lf 9150539909450900865052) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175256455500754599946) (lf 828755799320117260) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040960203) (lf 7674755370644922777670) (lf 16040960203) (lf 16040960203))) (node (node (lf 81605370723245044590002182) (lf 837755301926486044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 9150566945342316298294) (lf 11745452199) (lf 11745452199)) (node (lf 7583965263) (lf 7231979442191768993812) (lf 7583965263) (lf 7583965263)) (lf 958549)) (node (node (lf 117108525670533) (lf 1035930175722176523) (lf 117108525670533) (lf 117108525670533)) (node (lf 11584834534455804051482) (lf 792710508083281932) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1794139) (lf 7453232287984164061210) (lf 1794139) (lf 1794139)) (lf 3162383)) (node (node (lf 121506572230805) (lf 981879282806915096) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021443) (lf 891813890416492552) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789603) (lf 1071957877524906022) (lf 15369789603) (lf 15369789603)) (lf 3211583))) (node (node (node (lf 13221666949) (lf 3219847) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8486322023603420708908) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 59928820162573) (lf 7969903243938975268876) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194605) (lf 8781695136252470034526) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 819749699509993516) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 9150539925943575281722) (lf 3959873587) (lf 3959873587)) (node (lf 1728659) (lf 7969714098252183502870) (lf 1728659) (lf 1728659)) (lf 1693419988264583272)) (node (node (lf 48929945346069) (lf 1117004866834595916) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 7674476113383164837896) (lf 1564735) (lf 1564735)) (node (lf 990912328639266970) (lf 6494001599448057430048) (lf 990912328639266970) (lf 990912328639266970)) (lf 3326231)) (node (node (lf 4228112411) (lf 954875276826345496) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 7674755336560062316552) (lf 13758931077) (lf 13758931077)) (node (lf 15906709733) (lf 909828291207708714) (lf 15906709733) (lf 15906709733)) (lf 3342663))) (node (node (node (lf 1138699) (lf 85771235328007) (lf 1138699) (lf 1138699)) (node (lf 33538124898317) (lf 8043735273822407524396) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306155323533) (lf 6272586620770541846548) (lf 130306155323533) (lf 130306155323533)) (lf 13503521126143398363182)) (node (node (lf 11879456905) (lf 1116987273641295879) (lf 11879456905) (lf 11879456905)) (node (lf 34638307680295) (lf 8412697194487219961932) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 855785094336987158) (lf 990910679573102740) (lf 990910679573102740)) (lf 17181802716)) (node (node (lf 85232590957989897410068490) (lf 1035947770391609434) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819308705) (lf 7305586267904576503816) (lf 12819308705) (lf 12819308705)) (node (lf 14832804045) (lf 882806692772347936) (lf 14832804045) (lf 14832804045)) (lf 3277089)) (node (node (lf 1318945) (lf 136347495825432) (lf 1318945) (lf 1318945)) (node (lf 1695943) (lf 7674512144379207122956) (lf 1695943) (lf 1695943)) (node (lf 135805726957799) (lf 8560172052492199690288) (lf 135805726957799) (lf 135805726957799)) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3440987) (lf 155653) (lf 155653)) (node (lf 10625473221738958618640) (lf 8486276978811053899804) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637995717) (lf 5682272791614206427148) (lf 15637995717) (lf 15637995717)) (node (lf 128108608413863) (lf 8560262124484747264048) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155211) (lf 136348502523915) (lf 1155211) (lf 1155211)) (node (lf 90673421238059478307651596) (lf 8412697176895033917484) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 7969687075554907602964) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856913489)) (node (node (lf 1204243) (lf 918834388602028086) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 1026932872743518284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577716441) (lf 972878684648833046) (lf 16577716441) (lf 16577716441)) (lf 210014103650366)) (node (node (lf 120409073885339) (lf 1117012563415990362) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416589985) (lf 8559964864919107715080) (lf 12416589985) (lf 12416589985)) (node (lf 6376087631) (lf 999900283084193824) (lf 6376087631) (lf 6376087631)) (lf 3326247))) (node (node (node (lf 1597573) (lf 3359079) (lf 1597573) (lf 1597573)) (node (lf 1876131) (lf 9150422815860589019164) (lf 1876131) (lf 1876131)) (node (lf 15638077577) (lf 828750301761896460) (lf 15638077577) (lf 15638077577)) (node (lf 7584161895) (lf 999917876880851032) (lf 7584161895) (lf 7584161895))) (node (node (lf 112711552835717) (lf 125353654517784) (lf 112711552835717) (lf 112711552835717)) (node (lf 7449485359) (lf 8412634131997808754742) (lf 7449485359) (lf 7449485359)) (node (lf 14966989007) (lf 7231871355800711905300) (lf 14966989007) (lf 14966989007)) (lf 679987)) (node (node (lf 46730922074131) (lf 1116992771199516683) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076626847213796245654) (lf 1026940569324912730) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568620961942) (lf 8560199059796312801302) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3178761)) (node (node (lf 33537319477269) (lf 136347495825419) (lf 33537319477269) (lf 33537319477269)) (node (lf 13624713411) (lf 7453232278088559411208) (lf 13624713411) (lf 13624713411)) (node (lf 1585318751787155488) (lf 828759099599880230) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3359031))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 1035927981531652230) (lf 8486529180390187106332) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698520779) (lf 8560081960708442816524) (lf 14698520779) (lf 14698520779)) (node (lf 16040878251) (lf 8781650087062056714310) (lf 16040878251) (lf 16040878251))) (node (node (lf 1695889) (lf 981870490002604060) (lf 1695889) (lf 1695889)) (node (lf 16040583343) (lf 1116992771199991862) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 8191264177221939052564) (lf 14027432081) (lf 14027432081)) (lf 974951)) (node (node (lf 30238247673875) (lf 1116994971229945914) (lf 30238247673875) (lf 30238247673875)) (node (lf 105015911211163) (lf 101166210785318) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765561280206010400794) (lf 909828290133966874) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3326223)) (node (node (lf 720662262378037388) (lf 954863182198259736) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 1044936277747367944) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1859747) (lf 7453376409769309945894) (lf 1859747) (lf 1859747)) (lf 3547567))) (node (node (node (lf 319495) (lf 3473789) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8043618180232095678508) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 5682272796012252938260) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941709)) (node (node (lf 2214731785) (lf 954857688331354156) (lf 2214731785) (lf 2214731785)) (node (lf 12550856883) (lf 8486529196882861523002) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 7231871356900223533078) (lf 48933972254741) (lf 48933972254741)) (lf 1153058410315186360)) (node (node (lf 48930482233365) (lf 1026937272333533268) (lf 48930482233365) (lf 48930482233365)) (node (lf 4228309023) (lf 6493920521460625080328) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 7674593220167616217120) (lf 6241869901) (lf 6241869901)) (lf 3244315)) (node (node (lf 10805829787) (lf 1035944469373550616) (lf 10805829787) (lf 10805829787)) (node (lf 125907840311429) (lf 5534689831825006821388) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029942616135) (lf 7969876238833885413418) (lf 61029942616135) (lf 61029942616135)) (lf 3342667)))) (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 1335331) (lf 7822239228152575868956) (lf 1335331) (lf 1335331)) (node (lf 14027382921) (lf 7453160222693544607756) (lf 14027382921) (lf 14027382921)) (node (lf 131407143297191) (lf 909834889216999492) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 94567328481304) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8486529189186280128556) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 828750302298767380) (lf 5436465227) (lf 5436465227)) (lf 62129454063665)) (node (node (lf 5570256915) (lf 981884783385329718) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091751) (lf 1117004865827897420) (lf 105015777091751) (lf 105015777091751)) (node (lf 16577667223) (lf 7305766419586253045782) (lf 16577667223) (lf 16577667223)) (lf 3219847)) (node (node (lf 120409073868947) (lf 1035953267949748324) (lf 120409073868947) (lf 120409073868947)) (node (lf 104465954111648) (lf 6493974564656153624584) (lf 104465954111648) (lf 104465954111648)) (node (lf 6376087631) (lf 7453340377673756033056) (lf 6376087631) (lf 6376087631)) (lf 3457321))) (node (node (node (lf 1597575) (lf 3162479) (lf 1597575) (lf 1597575)) (node (lf 1876101) (lf 8486421093999130017820) (lf 1876101) (lf 1876101)) (node (lf 1044949476048404616) (lf 7969714092754625363980) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 8121032805) (lf 7453376422963449479230) (lf 8121032805) (lf 8121032805))) (node (node (lf 7527046280383705464964) (lf 136348502523928) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228243495) (lf 8412670160794827784246) (lf 4228243495) (lf 4228243495)) (node (lf 16040714443) (lf 8560036929110215540756) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 10182728842672787832836) (lf 954865384644313146) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16711622839) (lf 1117012562409291866) (lf 16711622839) (lf 16711622839)) (node (lf 5973385241) (lf 828750302701420570) (lf 5973385241) (lf 5973385241)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 954848888546885656) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161600707) (lf 7453250292487068925960) (lf 14161600707) (lf 14161600707)) (node (lf 6778806339) (lf 882806693175001126) (lf 6778806339) (lf 6778806339)) (lf 3522871))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 7046750217) (lf 9150620974244193681436) (lf 7046750217) (lf 7046750217)) (node (lf 1679437) (lf 1044936278015803404) (lf 1679437) (lf 1679437)) (node (lf 130857723248810) (lf 8560262138778398425162) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1302663) (lf 1035913683047514123) (lf 1302663) (lf 1302663)) (node (lf 3288702993) (lf 8486421110491804434490) (lf 3288702993) (lf 3288702993)) (node (lf 5704933395) (lf 7010456384819777716246) (lf 5704933395) (lf 5704933395)) (lf 2040055)) (node (node (lf 10256632915856673923078) (lf 954875280517398604) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 104466155389082) (lf 130854232694894) (lf 104466155389082) (lf 104466155389082)) (node (lf 122610245066955) (lf 7453340374375221149722) (lf 122610245066955) (lf 122610245066955)) (lf 3277077)) (node (node (lf 990879889489035404) (lf 918836583665713176) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295802051) (lf 7453340364479616499720) (lf 14295802051) (lf 14295802051)) (node (lf 13134604257418583777378) (lf 7969903258232626429990) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3260741))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 102816082649251) (lf 9150422824656682041388) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724082829) (lf 7305586274501646270484) (lf 114912724082829) (lf 114912724082829)) (lf 15906480301)) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 12550824083) (lf 9150620990736868098106) (lf 12550824083) (lf 12550824083)) (node (lf 102762974726248130400518164) (lf 7969741119849947774998) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 893021)) (node (node (lf 10330573015638421438472) (lf 1117009264881107028) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819325087) (lf 7969660047360073564168) (lf 12819325087) (lf 12819325087)) (node (lf 761885) (lf 7453250305681208459296) (lf 761885) (lf 761885)) (lf 3391773)) (node (node (lf 10671579287) (lf 119854284357656) (lf 10671579287) (lf 10671579287)) (node (lf 12027736546106338197510) (lf 6272559594774731063308) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 108203214782563847118798918) (lf 8560199070791429079082) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 1466531) (lf 819740901605031964) (lf 1466531) (lf 1466531)) (node (lf 14564335813) (lf 6272586616372495335436) (lf 14564335813) (lf 14564335813)) (node (lf 9076843046387410583718) (lf 972886383511928902) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 81000834017446539126980612) (lf 102263909990424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15906250925) (lf 9150620983040286703660) (lf 15906250925) (lf 15906250925)) (node (lf 5302214727) (lf 7453205263087864905748) (lf 5302214727) (lf 5302214727)) (lf 13577312604388730732592)) (node (node (lf 14161191059) (lf 1026920779927552054) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 9150566961834990714964) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577716423) (lf 7674728322658879438870) (lf 16577716423) (lf 16577716423)) (lf 3285391)) (node (node (lf 8043618171440365453450) (lf 1117018061242564708) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140749837828256) (lf 7453205256490795139080) (lf 140749837828256) (lf 140749837828256)) (node (lf 6376071249) (lf 7674755349754201849888) (lf 6376071249) (lf 6376071249)) (lf 3260715))) (node (node (node (lf 1335443) (lf 3342703) (lf 1335443) (lf 1335443)) (node (lf 3691372583) (lf 8412670146501176623132) (lf 3691372583) (lf 3691372583)) (node (lf 1663051) (lf 7453232280287582666764) (lf 1663051) (lf 1663051)) (node (lf 16712016101) (lf 8560199081786545356862) (lf 16712016101) (lf 16712016101))) (node (node (lf 385041) (lf 819740903148535836) (lf 385041) (lf 385041)) (node (lf 11879702695) (lf 8412697182392592056374) (lf 11879702695) (lf 11879702695)) (node (lf 1712209) (lf 8560081965106489327636) (lf 1712209) (lf 1712209)) (lf 135255098540210)) (node (node (lf 117108525670547) (lf 1026922976333217803) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638710399003) (lf 1117019159479058534) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711885013) (lf 7969714100451206758426) (lf 16711885013) (lf 16711885013)) (lf 3260685)) (node (node (lf 88521223397517) (lf 837764092583575576) (lf 88521223397517) (lf 88521223397517)) (node (lf 8338874188302428700867) (lf 8560081958509419560968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 972878685722574886) (lf 15504023779) (lf 15504023779)) (lf 3277117))) (node (node (node (lf 1155205) (lf 3506553) (lf 1155205) (lf 1155205)) (node (lf 162734700625928) (lf 7822239236948668891180) (lf 162734700625928) (lf 162734700625928)) (node (lf 42336231399437) (lf 7969876222341210996748) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 8781623070961850581072) (lf 1941613) (lf 1941613))) (node (node (lf 1695903) (lf 1116978477548142603) (lf 1695903) (lf 1695903)) (node (lf 11879702701) (lf 8412670162993851039802) (lf 11879702701) (lf 11879702701)) (node (lf 14295916691) (lf 828750302432985110) (lf 14295916691) (lf 14295916691)) (lf 2023607)) (node (node (lf 819742003734659206) (lf 1035940071326973963) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4094124061) (lf 6493884492663606050824) (lf 4094124061) (lf 4094124061)) (node (lf 999920078253867210) (lf 7674755346455666966554) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227927)) (node (node (lf 4228128799) (lf 1035930175722176536) (lf 4228128799) (lf 4228128799)) (node (lf 125908377182403) (lf 7453376393276635529224) (lf 125908377182403) (lf 125908377182403)) (node (lf 15638241507) (lf 828759099868315690) (lf 15638241507) (lf 15638241507)) (lf 3227975))) (node (node (node (lf 1677860873) (lf 3506559) (lf 1677860873) (lf 1677860873)) (node (lf 6862972516324592599178) (lf 8486421102795223040044) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323589) (lf 8191029990041315360788) (lf 130306155323589) (lf 130306155323589)) (lf 7584210991)) (node (node (lf 11879456909) (lf 1035922479140667403) (lf 11879456909) (lf 11879456909)) (node (lf 1515669) (lf 8486457149184428113996) (lf 1515669) (lf 1515669)) (node (lf 990910679573217428) (lf 828759098526138390) (lf 990910679573217428) (lf 990910679573217428)) (lf 2105581)) (node (node (lf 85231410240267290920763402) (lf 1026940571136852058) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911309471) (lf 6124994647185017716744) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853205) (lf 7969786161343779700768) (lf 14832853205) (lf 14832853205)) (lf 3178785)) (node (node (lf 14966579351) (lf 1117018059967332376) (lf 14966579351) (lf 14966579351)) (node (lf 13893165251) (lf 7231790286609372577804) (lf 13893165251) (lf 13893165251)) (node (lf 131407277777123) (lf 7453340386469849055280) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 8043618171436002656284) (lf 15235080355) (lf 15235080355)) (node (lf 14564237449) (lf 7453178237092054122508) (lf 14564237449) (lf 14564237449)) (node (lf 62129454243941) (lf 972888582535184458) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112710479126669) (lf 116557561364504) (lf 112710479126669) (lf 112710479126669)) (node (lf 1433647) (lf 837769593765707830) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 8560009907512451268628) (lf 7449731143) (lf 7449731143)) (lf 974931)) (node (node (lf 12013756563) (lf 100063074762759) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1035944470044786772) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568621060294) (lf 8191246163922941165590) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3482023)) (node (node (lf 18143888236557) (lf 1117019159478976523) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570601027) (lf 8560009900915381501960) (lf 5570601027) (lf 5570601027)) (node (lf 5973352481) (lf 8560262115688654241824) (lf 5973352481) (lf 5973352481)) (lf 3457325))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 127005875298467) (lf 8412697168098940895260) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 7453250294686092181516) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040960171) (lf 7969903275824812474438) (lf 16040960171) (lf 16040960171))) (node (node (lf 1187979) (lf 954848891969896476) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 8486529194683838267446) (lf 12819226795) (lf 12819226795)) (node (lf 7583965261) (lf 7453340371076686266388) (lf 7583965261) (lf 7583965261)) (lf 2023543)) (node (node (lf 14295474325) (lf 1035930178205564986) (lf 14295474325) (lf 14295474325)) (node (lf 11584825526706189451290) (lf 101164465954828) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 52232909840411) (lf 828755800259641370) (lf 52232909840411) (lf 52232909840411)) (lf 3211535)) (node (node (lf 88521223348365) (lf 1026915279751708696) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 909828288926007304) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892579) (lf 7453340380972290916390) (lf 1892579) (lf 1892579)) (lf 3244351))) (node (node (node (lf 1613957) (lf 3375485) (lf 1613957) (lf 1613957)) (node (lf 10994466657705893576714) (lf 819749697698054188) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 59928551661581) (lf 8191264172823892541452) (lf 59928551661581) (lf 59928551661581)) (lf 7315693645)) (node (node (lf 1140957193) (lf 837764098019508268) (lf 1140957193) (lf 1140957193)) (node (lf 1499315) (lf 8412697184591615311930) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 8191075027137100775446) (lf 14698569923) (lf 14698569923)) (lf 1693419988264583256)) (node (node (lf 18143619768329) (lf 1117004865827602443) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148527) (lf 8559919828922833928200) (lf 34638576148527) (lf 34638576148527)) (node (lf 999919527894007962) (lf 828753601639006240) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424537)) (node (node (lf 6375596059) (lf 1026932871938015256) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 7969903241739952013320) (lf 15369674949) (lf 15369674949)) (node (lf 15638241477) (lf 1044936280029069354) (lf 15638241477) (lf 15638241477)) (lf 3162443))) (node (node (node (lf 106507) (lf 85770966892555) (lf 106507) (lf 106507)) (node (lf 59926403964941) (lf 8412670155297269645356) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886822541) (lf 828747003763834900) (lf 130305886822541) (lf 130305886822541)) (lf 16040911055)) (node (node (lf 14026940553) (lf 1116987273641295883) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 8486484170782192386124) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967054547) (lf 882806692101259286) (lf 14967054547) (lf 14967054547)) (lf 7449862207)) (node (node (lf 102815008792731) (lf 119854284357639) (lf 102815008792731) (lf 102815008792731)) (node (lf 17248542905) (lf 7453160220494521352200) (lf 17248542905) (lf 17248542905)) (node (lf 14832803997) (lf 891813892027105312) (lf 14832803997) (lf 14832803997)) (lf 3211559)) (node (node (lf 2214846493) (lf 7527046286976412385308) (lf 2214846493) (lf 2214846493)) (node (lf 1892551) (lf 7969660049559096819724) (lf 1892551) (lf 1892551)) (node (lf 131407277777095) (lf 7453376415266868084784) (lf 131407277777095) (lf 131407277777095)) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3473755) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 774704905331245084) (lf 10805829789) (lf 10805829789)) (node (lf 13356277897) (lf 5903633720499123699724) (lf 13356277897) (lf 13356277897)) (node (lf 131407143526567) (lf 8781623053369664536624) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1269899) (lf 85770966892568) (lf 1269899) (lf 1269899)) (node (lf 11068532865973856059404) (lf 8486484153190006341676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854107422429315212) (lf 6125039689778361270292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129856913457)) (node (node (lf 1543675923) (lf 918834388870463542) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 9150611993433217990732) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14967054487) (lf 999900282413105174) (lf 14967054487) (lf 14967054487)) (lf 2105593)) (node (node (lf 102815008776339) (lf 1117012562409111563) (lf 102815008776339) (lf 102815008776339)) (node (lf 17248493745) (lf 7010456377123196321800) (lf 17248493745) (lf 17248493745)) (node (lf 778331) (lf 1044936279357980704) (lf 778331) (lf 778331)) (lf 3375401))) (node (node (node (lf 1138823) (lf 3408231) (lf 1138823) (lf 1138823)) (node (lf 1417349) (lf 7822338307344378200092) (lf 1417349) (lf 1417349)) (node (lf 15638143113) (lf 7010483400919983849484) (lf 15638143113) (lf 15638143113)) (node (lf 8121032807) (lf 1044953873154637912) (lf 8121032807) (lf 8121032807))) (node (node (lf 112711552966797) (lf 126452897726488) (lf 112711552966797) (lf 112711552966797)) (node (lf 3154468903) (lf 918834387058524214) (lf 3154468903) (lf 3154468903)) (node (lf 16040730831) (lf 7453232284685629177876) (lf 16040730831) (lf 16040730831)) (lf 13651122103079349665842)) (node (node (lf 46731190509587) (lf 1116992772475125814) (lf 46731190509587) (lf 46731190509587)) (node (lf 9076653869361651826838) (lf 9150612001129799385178) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568218308758) (lf 8781559988681230073878) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3211529)) (node (node (lf 33537050976269) (lf 136348770959472) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161584323) (lf 7969741112153366380552) (lf 14161584323) (lf 14161584323)) (node (lf 1585317652275527712) (lf 7010555472807673069606) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3424627) (lf 4630618117) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1026906484464451612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698537163) (lf 882806691430170636) (lf 14698537163) (lf 14698537163)) (node (lf 16040681643) (lf 7969930299621600002122) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302667) (lf 1026906486007955484) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 7822338323837052616762) (lf 1450033) (lf 1450033)) (node (lf 114912791199888) (lf 8560199058696801173524) (lf 114912791199888) (lf 114912791199888)) (lf 974903)) (node (node (lf 30238650343447) (lf 1116994970222805003) (lf 30238650343447) (lf 30238650343447)) (node (lf 102816351084699) (lf 999890384593862694) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 972878684917268506) (lf 122610379350219) (lf 122610379350219)) (lf 3178773)) (node (node (lf 990879889489084564) (lf 1026920777309929496) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 1071957875511640072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1876069) (lf 7969885243834116915238) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 581639) (lf 3506557) (lf 581639) (lf 581639)) (node (lf 102815948431523) (lf 8412553061706957799468) (lf 102815948431523) (lf 102815948431523)) (node (lf 114912724082885) (lf 5903633724897170210836) (lf 114912724082885) (lf 114912724082885)) (lf 1941677)) (node (node (lf 3288473609) (lf 981879285827190828) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1026922977138868282) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400632900) (lf 7305658333195195957270) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1153058410315055288)) (node (node (lf 48929945329673) (lf 1026937272601968724) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732412989545260630046) (lf 828743704423596040) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241869853) (lf 7969741125347505913888) (lf 6241869853) (lf 6241869853)) (lf 3277083)) (node (node (lf 10805829783) (lf 116555749425176) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 5682263784414951669772) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029942616103) (lf 7453376411968333201450) (lf 61029942616103) (lf 61029942616103)) (lf 3375437)))) (node (node (node (node (lf 155659) (lf 3375457) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 8043600157037493141532) (lf 2886000675) (lf 2886000675)) (node (lf 15638143175) (lf 7674521151578461880332) (lf 15638143175) (lf 15638143175)) (node (lf 135805189808295) (lf 936856486981271620) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 42334217805837) (lf 100064618266648) (lf 42334217805837) (lf 42334217805837)) (node (lf 130304007577771) (lf 1026915280557473836) (lf 130304007577771) (lf 130304007577771)) (node (lf 5436465223) (lf 7010483405318030360596) (lf 5436465223) (lf 5436465223)) (lf 13577312605488510992464)) (node (node (lf 10134659219) (lf 981884783653765174) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 8412697198885266473044) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 7453340372176197894166) (lf 14967005383) (lf 14967005383)) (lf 3227907)) (node (node (lf 6862900449933387776138) (lf 125351842578443) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140750240546992) (lf 828750301493461000) (lf 140750240546992) (lf 140750240546992)) (node (lf 14967070927) (lf 8560172043696106668064) (lf 14967070927) (lf 14967070927)) (lf 3162411))) (node (node (node (lf 1204363) (lf 3244399) (lf 1204363) (lf 1204363)) (node (lf 125355869618308) (lf 918820093407363100) (lf 125355869618308) (lf 125355869618308)) (node (lf 1044953874094915720) (lf 8560009903114404757516) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 8121098345) (lf 7674755366246876266558) (lf 8121098345) (lf 8121098345))) (node (node (lf 7527046286980976582794) (lf 136347495104523) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449468967) (lf 8486457137089800208438) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 8781397857995132813332) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 83418980732527781374738436) (lf 954865384912748602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 2039993) (lf 1035953266137808996) (lf 2039993) (lf 2039993)) (node (lf 66526426865689) (lf 7010483408616565243930) (lf 66526426865689) (lf 66526426865689)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 1026906483658555416) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235342531) (lf 828759097586614280) (lf 15235342531) (lf 15235342531)) (node (lf 6778806307) (lf 891813892429758502) (lf 6778806307) (lf 6778806307)) (lf 3359035))) (node (node (node (lf 1122437) (lf 3424633) (lf 1122437) (lf 1122437)) (node (lf 7046832137) (lf 1116978477548830748) (lf 7046832137) (lf 7046832137)) (node (lf 44535388921925) (lf 7453340366678639755276) (lf 44535388921925) (lf 44535388921925)) (node (lf 130857723052202) (lf 8781650089261079969866) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1433735) (lf 85769423388683) (lf 1433735) (lf 1433735)) (node (lf 7583703085) (lf 918836586081779770) (lf 7583703085) (lf 7583703085)) (node (lf 1745107) (lf 7453178242589612261398) (lf 1745107) (lf 1745107)) (lf 16712130743)) (node (node (lf 10256632915856606773254) (lf 981896878281670732) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 102816283967642) (lf 5460866824533992112136) (lf 102816283967642) (lf 102816283967642)) (node (lf 122610245066907) (lf 7969876230037792391194) (lf 122610245066907) (lf 122610245066907)) (lf 3326229)) (node (node (lf 1302559) (lf 954865381221548056) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 8560145008904202862600) (lf 15369543875) (lf 15369543875)) (node (lf 13134604255219359170628) (lf 8191264187117543702566) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342661))) (node (node (node (lf 1630343) (lf 3408255) (lf 1630343) (lf 1630343)) (node (lf 11745452195) (lf 7822338316140471222316) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 7453160227091591118868) (lf 121509793849541) (lf 121509793849541)) (lf 1957999)) (node (node (lf 5436219409) (lf 1026915282369413164) (lf 5436219409) (lf 5436219409)) (node (lf 1515699) (lf 1116994970223247418) (lf 1515699) (lf 1515699)) (node (lf 121510599237781) (lf 8191102048734865047574) (lf 121510599237781) (lf 121510599237781)) (lf 892989)) (node (node (lf 1269787) (lf 1117009263874179083) (lf 1269787) (lf 1269787)) (node (lf 12819292335) (lf 8191020976244990836744) (lf 12819292335) (lf 12819292335)) (node (lf 6241820749) (lf 7969759139746015428640) (lf 6241820749) (lf 6241820749)) (lf 3440925)) (node (node (lf 12819095707) (lf 1117012562409111576) (lf 12819095707) (lf 12819095707)) (node (lf 1468229558381068294) (lf 6493920523659648335884) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 108203214782563847118798886) (lf 855785096081817648) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178833)))) (node (node (node (node (lf 548883) (lf 3514795) (lf 548883) (lf 548883)) (node (lf 1859747) (lf 9150404801462079504412) (lf 1859747) (lf 1859747)) (node (lf 15638077637) (lf 828747003226963980) (lf 15638077637) (lf 15638077637)) (node (lf 9076870068535266164902) (lf 1044943977549987910) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136398098442) (lf 112159246352408) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 130304007577741) (lf 1116987273641852972) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989323) (lf 7674566191972782178324) (lf 6375989323) (lf 6375989323)) (lf 974965)) (node (node (lf 10403111059) (lf 1035927978913873974) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 8486529211176512684116) (lf 105015642841239) (lf 105015642841239)) (node (lf 14966907031) (lf 7453376400973216923670) (lf 14966907031) (lf 14966907031)) (lf 3318163)) (node (node (lf 8043618172539877081226) (lf 126451354222603) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1597507) (lf 7674566185375712411656) (lf 1597507) (lf 1597507)) (node (lf 6376071201) (lf 7969903254934091546656) (lf 6376071201) (lf 6376071201)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 6912598055) (lf 8486457122796149047324) (lf 6912598055) (lf 6912598055)) (node (lf 99739700883462732043010058) (lf 7969741114352389636108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 7969903274725300846660) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 647185) (lf 819740903416971292) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 8486484158687564480566) (lf 12819243183) (lf 12819243183)) (node (lf 5436465229) (lf 855785094202769428) (lf 5436465229) (lf 5436465229)) (lf 991349)) (node (node (lf 14295408787) (lf 1026922978950807610) (lf 14295408787) (lf 14295408787)) (node (lf 34638576050203) (lf 909801899371872264) (lf 34638576050203) (lf 34638576050203)) (node (lf 2040025) (lf 828753601236353050) (lf 2040025) (lf 2040025)) (lf 3293453)) (node (node (lf 121506840682651) (lf 918828887084204056) (lf 121506840682651) (lf 121506840682651)) (node (lf 1613893) (lf 855785093397463048) (lf 1613893) (lf 1613893)) (node (lf 1876195) (lf 999900283486847014) (lf 1876195) (lf 1876195)) (lf 3309885))) (node (node (node (lf 13221601413) (lf 3539321) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 8043600165833586163756) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7453376395475658784780) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194661) (lf 8560289168072744091736) (lf 7584194661) (lf 7584194661))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 8486457139288823463994) (lf 11879686289) (lf 11879686289)) (node (lf 1794259) (lf 7453205264187376533526) (lf 1794259) (lf 1794259)) (lf 2039929)) (node (node (lf 18143619768341) (lf 112157702848519) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094009373) (lf 7231754255613330292744) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867162) (lf 8560199061995336056858) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277079)) (node (node (lf 6375612447) (lf 102262098051096) (lf 6375612447) (lf 6375612447)) (node (lf 14295867589) (lf 7674737322161552801800) (lf 14295867589) (lf 14295867589)) (node (lf 15906676963) (lf 7453277332776530870314) (lf 15906676963) (lf 15906676963)) (lf 3260743))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1417261) (lf 918828889500385324) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 8559964871516177481748) (lf 114912724033677) (lf 114912724033677)) (lf 7449927759)) (node (node (lf 14026940557) (lf 94565516541963) (lf 14026940557) (lf 14026940557)) (node (lf 12349489300) (lf 954875278705459276) (lf 12349489300) (lf 12349489300)) (node (lf 972894631594852500) (lf 7453277321781414592534) (lf 972894631594852500) (lf 972894631594852500)) (lf 2105565)) (node (node (lf 85232590831888008332066826) (lf 1035947770123173978) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 860289795624386718) (lf 6493929528659879837704) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14832853197) (lf 8560081971703559094304) (lf 14832853197) (lf 14832853197)) (lf 3211553)) (node (node (lf 14966841503) (lf 126451354222616) (lf 14966841503) (lf 14966841503)) (node (lf 1630403) (lf 7305577262904345001996) (lf 1630403) (lf 1630403)) (node (lf 128108608643271) (lf 8560145030894435418160) (lf 128108608643271) (lf 128108608643271)) (lf 3375445)))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 8412553052910864777244) (lf 12013887651) (lf 12013887651)) (node (lf 15637979273) (lf 7969687071156861091852) (lf 15637979273) (lf 15637979273)) (node (lf 66527500755045) (lf 999910180299456586) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552868493) (lf 119855827861528) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719403) (lf 9150422830154240180278) (lf 3288719403) (lf 3288719403)) (node (lf 7449862223) (lf 6494001592850987663380) (lf 7449862223) (lf 7449862223)) (lf 974899)) (node (node (lf 14161240211) (lf 100064618741814) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 9150621005030519259220) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999917878626533526) (lf 7674755344256643710998) (lf 999917878626533526) (lf 999917878626533526)) (lf 3514795)) (node (node (lf 15944730714125) (lf 1117019160754192486) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 828753600028393480) (lf 5033746499) (lf 5033746499)) (node (lf 1585318752055656528) (lf 8781695102167609573408) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3522861))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 8486484144393913319452) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893214411) (lf 7969759128750899150860) (lf 13893214411) (lf 13893214411)) (node (lf 15906660523) (lf 8191264204709729747014) (lf 15906660523) (lf 15906660523))) (node (node (lf 1187975) (lf 954848888546885643) (lf 1187975) (lf 1187975)) (node (lf 16040452267) (lf 1026920778115612726) (lf 16040452267) (lf 16040452267)) (node (lf 7583965201) (lf 7453367392674450538516) (lf 7583965201) (lf 7583965201)) (lf 991351)) (node (node (lf 14295408773) (lf 102263641997370) (lf 14295408773) (lf 14295408773)) (node (lf 11584834533905444192282) (lf 936825696159399948) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12765570287955625001034) (lf 7453250302382673575962) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3244303)) (node (node (lf 121506840682645) (lf 1035922479140667416) (lf 121506840682645) (lf 121506840682645)) (node (lf 46734412128261) (lf 936849886690279432) (lf 46734412128261) (lf 46734412128261)) (node (lf 15504007363) (lf 8191210143922015158310) (lf 15504007363) (lf 15504007363)) (lf 3277119))) (node (node (node (lf 1105927) (lf 3391869) (lf 1105927) (lf 1105927)) (node (lf 10994520702001000833034) (lf 9150404810258172526636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 100344827939109294114947140) (lf 8560199054298754662412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693613)) (node (node (lf 2214731789) (lf 918828887084204039) (lf 2214731789) (lf 2214731789)) (node (lf 1532083) (lf 8486484160886587736122) (lf 1532083) (lf 1532083)) (node (lf 14698569875) (lf 8560009908611962896406) (lf 14698569875) (lf 14698569875)) (lf 1693419988130267224)) (node (node (lf 48930482233367) (lf 1117004867103031372) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228341815) (lf 5534689829625983565832) (lf 4228341815) (lf 4228341815)) (node (lf 1810525) (lf 7010510433512864399392) (lf 1810525) (lf 1810525)) (lf 3490073)) (node (node (lf 4228112407) (lf 112157702848536) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 8191264170624869285896) (lf 14295801989) (lf 14295801989)) (node (lf 15906676933) (lf 1071957877793341482) (lf 15906676933) (lf 15906676933)) (lf 3195211))) (node (node (node (lf 221195) (lf 102263641554955) (lf 221195) (lf 221195)) (node (lf 33538393350157) (lf 8486457131592242069548) (lf 33538393350157) (lf 33538393350157)) (node (lf 8707854109071898132676) (lf 7010456383720266088468) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023)) (node (node (lf 11879587985) (lf 1116987274916986924) (lf 11879587985) (lf 11879587985)) (node (lf 11437260579116744491030) (lf 981896876469731404) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564352199) (lf 891813891356016662) (lf 14564352199) (lf 14564352199)) (lf 210014640652382)) (node (node (lf 120407194837147) (lf 119855828041818) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819243169) (lf 7674521149379438624776) (lf 12819243169) (lf 12819243169)) (node (lf 14832738461) (lf 909828290536620064) (lf 14832738461) (lf 14832738461)) (lf 3227943)) (node (node (lf 2214846489) (lf 7822194192156302082076) (lf 2214846489) (lf 2214846489)) (node (lf 15503777987) (lf 8191020978444014092300) (lf 15503777987) (lf 15503777987)) (node (lf 131407277777063) (lf 7674755358550294872112) (lf 131407277777063) (lf 131407277777063)) (lf 3490133))))))
set_option maxRecDepth 524288 in
private def p37358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f040a44ff18d1213027f7c0810f453fb63e887249fd7018404187191f993fa605d87df0e793f9e1cf843a9fcb12cc2934fe38d6e39ba7f0c1031fb93f7e3e987df90b61f7a7eec089056603623eac0ff04151cee05d873b0e7e216442487250faa01dc00483ea9fb701b415a80d89fa7076c03f8fd29fb303147ebc0d705b13f5643786fe9fa7042c17e87a29fa3098400a81749f9f00fc04a4fcd891a018479643ed80c20fb27e5c7ef09813f2679b80908e8b1d1405d4fc784ee0b620a5c06102ba052a7e2c0c11f87034c16c4fb78182031c7db4fc185f208fa7dfc71907e13e360ae8f8c9f7b1cec05d4fbb827a13e2422c861108a1a9a7dcc33706cd1d4603080770e4a21643a8814a9f6f11dc0554fb580c2010c03b4ef581a6033477a4fb380c205740a647bf90621efa7d8c29305b13ebe08581d901020cdc17e81751f2e3eb679287649f570e642478715803602ec38a870a9f5320343cb4fa583b601fc7d247cb90921f2a7d3c10f1e051f6e3e187da9f4b0d9c0ba8fa38f8220343b44f379e6e02ea7d0c73d01751f8e19b80bb0fc605d27cfc04100c203940cd80771f3b1d240964f1d84223c727cdc06101ba024403b8f998e521cca7cbc10b0291096e19b825a9edf01b47b74f958102096a7c9cf6b04a23e463c688529ed71adc7b54f8f90de1ec643087b09f1b018407281d3040a05247c5cf250ef13e2641887949f0f01a47c2c04d1de13d960348f649f071fd43e187389f0309747bfc0911efb1e5c40687369ef7021407a82931e793de615a823e9eef1b6c7bac6f3109a218442f478d907e1e327b9c0c1019a3caa7b8c3fd0a4d1b7635b84cb0a5e158c36e471f8e3e1ffa7b7c2b51de93db676085a09ed71afc36d4f6990de200e43088029ecf3c943c9484f90a2213a3a1c74301751fe643087f89ecb03ec7954f6383de0dda7b0c61f1cf93d7e16d835f06753c860798f209ebb00d4010822e8e931d2442d87269eb7129c06c4f598966164a79ac0f11e693bf606080c71df93c0e03581f31e053d5e17a81c69eab0ca41bb478180ca1d043c080bb0cee08ea7a9c25d1ea302ec38a87908f1f21643c74f4f841e17ac11d4f4d90921dfa7a5c7790e5321243944f4980c6052a7a3c0f100f13d160ae82048f47018c3d147af90da1eba398c85b0e613a0635386f31d02210a7a1c86b0e053d0635b8ee310d71bcc740886a9e7f39a440c4f3d80aa02a23bec77d1e77216c3c84f3983a2067405d80931e6f1cec42c872e9e6b021402580a88e331f6c05d87190e893cce39f80ba9e6302ec1f6873f1e5f21243ea4f2d873e0fca38bc71701753cae02680789e53022c793c4a101b13c8e79180ba9e4b21243aa4f238e8218040a447a381761cfc388c7110eaa053a38bc74305a61c5c3d14f21810a06f477e4f1f90b21d42787c0631e1d3bfe05d8eff0e493c76160806d061a08fa78dc8310ecd3c660ec81489e2f216c3b147d190b21f4278ac48f00ce0774789c0bb0e7e1c443ea83ea8fc71d8c38ac85b0e791c360bb87630ece1c3438a873d0fc602ec00684369e2303ac10280bb1dfe1dd20c9c08703253c3e0858f0d81761cfc388875502953c2e08781548eaf1d5c41887809e131d4442c87249e0f081409687771e0b216c3a447838e2e1e0a781c30f02a93c0607a82d8832f021c08b81969dff216439d4efd80a602a277dc0c11df3030c1bb4ef780da0b0477ac211047d20f603682c10422090238ec71d10793bce35f87011cd61b62778c0f900f13bbe04381969cdf1afc7374eed87ae1eb62bd84f28e431c843d64eeb8436087435a4ecb8afe3b2a36ec4e90ffe1b7438fc71f10a93ba62b682010b413b9e04e84889dcb05c40d5472390961c8c4358ee38d7e1c0a769c2dd05ed168e37985a31da6217a770cea700753b7e391886b1db53b761098055045d3b6e36387029db3133c2be813d09e91e9643687a49daf167c76ac7f91da721844084ed18d6e1b72767c2390601211e42386a68edf1dbc3fdc8510ff51d7e38f875e9d9b0164117480190da200238dc71b0f520c0a765c209013a0722764c2bd04e93b1e3328577088a11fa762c6ff0d1e21ac43688369d87167c760c84f10a2204a75fc5e10df213ca75ec21504260d3a75dc5170a1e048275cc06901f601e275bc6f7041607a41c745258756149275ac0c1018a164a3dcc8590f713ace06280d50415000600480050002123c1f5814b1d631f5c300c8310ead17de2fb86010d693abe0f585929d5b032c068803a9d571ae42e98ea98de6207442888629d4f085410b86b49d4b1b343714ea389660362750c6a90d5e1482374c7070dd13a7e2c385a29d3b03e474dc1e704153a6607c8e9780d201e274ac10f02813a4e15c86808a4b022c254844a8a3f1494355851e9d1b022c1d28e8c9d2307ac747c4a50b253a3623384a108953a2e116822500753a2636185310db93a1e2bf86fa9d0b14fc741c6f310023a06436885c9cff086413a4e7d8d6e1b6c2e68e7b909a206e430881a9cf30a0473bc6f30f3a20fc4324e758d661aac0f681ef064539ce2b085409ce31adc35f86150c32186c3378e6f8db639b63808e6b909639a6436886a9ccf047c0c84e658d5e1aac30a8611058608fa731c6b70d861b72730c4d309aa00ea72fc2190576091a72ec6590ad6117a36cc6b70db1) (ReplayFast.packedGroup 6 0x40e67db81e7054601ac0ed833720660554151820f020a3e8c124903796d2067c5ac5033810230d465382790212067c12f8f8902e93ede0f38f0b80d63c2a3b1c2d30ec635046d48dd700fe076c19b82ad041e09843cb880d0ed237c47db90099ae21c44800c07f0212066c0ba4fb780d6079c0aa81051ba11d8e3bf87630f5b40d46d1479d8b8600ea3b3c83f0f391d8e3bf82d30ece1d8c816820f00ca0204151806b066e09843c8879710b6203439e8769206640040878155049207d4060810f00a6076c1518085172a2f7c075900901762f6c24d858d17aa05e42858513033205040558fb70f5940ce151820f02123e8c0cd8249172940061248b688ec70204151806b174a34ec6b180e703b60cdc7c28ca7021e055406081f51b9e40cc42d87630f22098479e8015200140ce030873d0b1202ea7c2c16303363e1410247678efe0b4c3b3820f03ce0a8c0358155020a3744816c249171140ae1c486fb0cd208ba6e8c0f31f46066410547678efe0b4c5d28d3b03ce01ac0aa8105004200d419b81db01e602041518085049e37446f3819902ea1d9c418879504be09dc056822f0cd217543284de781e6082a3bfc2d300d61dfc6a08da91bae01fc0ed8337055a083c1308797101a1da47a38c431efe404c6b8819d1f4604246f38cb2a02701ac0f381549eff01fc082810f02ea067c659477f85a60a8c3bf90131efe3d1c027806b00f2043c6f3cf7302a901e661e8d6d01d634fc03f80651962011412580791bda03f4209841f1bd2379c6f1848f08ae3ce2752c5371d49404e03282a300d602041078f7f1e8e404c60e8d3301c209e40ea825d0f22216c39e80bb0496355c02780791aab03f46a8c4131aaa123c6a8502381c209e40ce8fb8a0270a8c1078ff300d60554060804f00f13fce082810f1f463f467e8819d03362fe27e8cc2b033e32527dcc081066e09843cb880d0e6e3e8c00280909f4702040ed8337205605d23bfc2a31b4634ec04081db066e3dfc6b180eb1e8e30d413c819d04be1e5c40687370ed21dfa7c2c0810ef61ddc418885b0f2a1d8c7e84f47809601ac7a34f7f80d6079c7f947559efe097a169c2d30eaa36f46fa8d4d1bc2343c03282a100fe076410790031b1a03ac8028c4f04f2067412e87910f2e216c406873d0e6e02ec04880471de338ac20c84071c5e123c7164d5980963bc23aac7551a8236a46eb8cf700fe076c19b810b00ca0ab410782fd20711d5615190051f0a01943aa8d3f19e630f4070804f200635b40ce8d5902be3e5e6f58f8b80fe01a403c80fd083a10446f48de31bce115c023848f1e7135660ed87bd1f1608123aac2a30102083c3aa8ccf181a076c19b80e104f209843cb880d0e6e1da48018cd7033a1dfe048800502e91d56107808100ca0a8c0ef82fd20063e5c60e8d3301c209e412e87930f22212442d87550efe1cf4809823b0176320c2f1848b0cee01346ac8e9701861a027cbc2fd03be083c04082a3066e09843c8885b0f763ee27c2c2a300d2368c69d8ce9186a02040ed8337021609e412f8797101a1da40ba819d033e358c7c28ca68f7b076c03282fd1f2d0b4e16990328f4301fc81642d385a61e846d48da3174a34ec6748081066e076c08587bd20323e8c0bd8175204640dc6b150238332020415180f31e7a408c25c8dcea0471e4442d873d20453cf6040808504be09dc79e4fa38216076c073833701020a8c3b287630ece212442d88310e961ddc3ca826104be001c13b8fa31ac6057410290378336408617a8ca69f47015404280f31e4202a4653819902b204b23dec10b03b6039c19b808105463e8c0bd81750332407c6e787bd02ba358c07984b88f7b076c03082a31f2e1d5442487bd1f71407e2c687a29f47018404087650ece212441887550f2a3e5c12f815d02b209dc6b18f21194d1e8680f903720411c4617a8cb2897307ac10542d3a0663e8c29d8711203e36a46d18ba51a7630d41518081066e018407381db007e09e412f87910f2e216c406873d0f421cdc05d8fcf012206746b190231b9e0a8c16984b91d22372a811c0e700c20a8c2c680ba8e23408c819807f03b640dc6d48da3174a33a461a82a3066e018408582790e22097a81bc1db00fe019415690371bae33dc19b820f021640e613087118e221e4a81bc2ad00ca076c03f9035066e083c130879310921d541248b7d0216053a81ac249175940ce6de90319bea40be1248bcc9f473e8c811cd3b20432e241248d409f47408c03f81db2042076c03f82ad1f46375c67b8337041e042c816c17b20573e241304fa3855a09240ed807f175a2df419b8fb902163e8c0bd50298b26409e26b855aa04b199c14d5023a04634ec17e8ccea04701fc0ed901f204336a46d18ce9186a0a8c19b810b04f205ec12f8f899f121d9a80fc2fd19ee09245be47c1901a1f0280ecdf1203709245de50199b62405e17e8d008fcb1f0c3f250158e5e1d8642c8760a027041c0ab8148a023021c0f88ff8a01f079c06c500d842208ba805c3fd0a453d467a88260a01303bc24880ba8e831d0405d500780963a62802c04b00d23d1a801c04f1d3140060cc81749fff013c75c4ffd80963ae27d7c0651f5d3fee08184a301b13fe60818ff7894a03627facf3701293fce0aa80211de13f06096874d90621d3239fc0610176018439f88490eaa)) (q (ReplayFast.packedGroup 6 0x40061bd900720393fee16f834e9feb0bd46244f8982ea3e2413040bb81ce02ea733ce6702a93fae17a8bbc9fcf013c74b4fd3891e36427e7c5e91f7b0e641f94fb988f602b27d2c1f31e153e7e6158fd11f3e32527d1cb59206e2da47cfc04501213e6e8028b949f0b195c4154f7d815a15fc0e34f478cca1bea733c11905ed37d63348e869b970b1406c486d80f237d46b1886d174a36c46e581631e8d372e4368ba51b6221648104dc38e8e04b2436cdb101d6074414f9005186a09e40278f7d1d2e03f46e58e67194e3e9c674806302be373420e84111b8637140238457091e21b2733c15702ca33a46e6841d0a0e10446e18dcf1b8a0e647334f7d853e03ac8028c3504f2067402781d101023df47d38e9719d203f40318dcb1f020244003804704ba370c79d84071f42123c6e24f8183a21cd47bfc77b04093df60758c3504f206746538109008a02447bcc7330e9604b27a7c8010b0a14fa7a3cca702ba3e9c6744f2b81ee11dc0564ec981223df412e4e7f87520e9c35a447d80aa0a6423e80ac9beb01e41bd8db081771a2424984c080f302ec17c8e7f00f237d46a08dd71c6b0aa419b81db041e3b241304e2b9f0e0bd480e4d51809a3a5a3ddc19f064d01e63dd8e7f1e56354403c8dda9bcf217c40a859e80f340d41508069009e0bd403c4d519e5639fc15087bb00ca02041078de71f5209241258e2b1a9a34cc60e8b891aae037c0ea84251aa21d0a715ce7f01760be410782a10f76379c12582491f521cdc3ca87bf1e5638d47158e5f1c1138d68118bcc9c573d1c07082791e9e363471a819d0122011c20f8e2a9e9f038413c8e5d05ea3f427a3ce5f189d379e12e8de704f23072795ce7f1e563cf6124900317593ce617a8cb09e5739fc3dd80bb05f23cb410782a11bce1e543df82491cbe3caa796d00320593cae8018bcc9bcf098412e833704f2313a3ddce7f01761eec6fa8d411bae0aa419b820f04c21e5478d8df11bce35c43cb87109ab305746ac4de785f2375c1078df50552350479581e71bce32cc6e8c1091ba13cae0ed8dd7066e0aa410782610f263c9467b8f198216053a3ddd0051cfe1eec81a4de7837a379a3ddce7f200a02ec817820f05420be41248b89066e397c1308f3b0f753c5636a83209de33c940a743278212219218fc31f0d5a0c9a73fcd3b1b7a368c6d483370552076c73f8f15206539fe69d8dbd1b460aa419b8da901760be48028ba501ce3bc46b18e7f194e3c5617a8db09de334ec0ed83371de23c540de8ca69e2b34ec19b81db1de2066415481091f493bc607982a91e7a3b263ca87bf06cd1cfe036873e9d6f078c80f4e7f83a23e12386c0830e19399e03f8f149cbb0aa47dc486d80fa3fd23c0c2af0f0121a606f8f3890cf12547f5486585523e8a12dc08104b5218e0418fe690c30ab47e9485d80ce3d3a42dc4971e5921660848f9e90a301f47cd48498afa3ada423c06f1ff5052e0e9814a87db123c1f6483f80fa3f3a03bc06100ed173e35c85ce8ba31ae42e8417580fe05d204ac07d01290976040825c82ef01fc0bb417b80fe05ea1f7c06707dd024603e80908873020c21c43eb80ce0faa1f9c06707e50fc603383f082f301fc0bc423b80ca08ea0a7c063029d0536031814c8293018c0a44437810610da049c07d0125025e03e8096906b12f472e44ed8d7613b2275c6bb09d513a635d84e884c30204130443b810610ea36dc6b70db51b7e35b86de89cf1aec273425f8102097a2e9c6b90ba5172e35c85ca8b9b1ae42e6483380d63caa416c851108d20a642888288f5321443d4478b90a21e2a3aec8510eb92076428881c9057218442e47e990c21fa23cdc8610f351db6430876c8e1f2124387474b90921d2a40bc8591f791c2642c87088fbb216441647c590b21f723d9c7c50f651e7e3e2879e8ee71f143b94815902e2052404c81710111ffe40b87fe8fdb205c3f64771902e1dc2412c83f10551fae41f87ea903f20fc40f46a790da1a9a406c86d10491f0e3e188348feb1f0c3fa47cf8f861f3a389c80d0e2520c6406883286b320c41ac477b90621dea385c85b0e151f2642d87c88de721a4379485f90ce1bca42ec85f0de5210e42e86f28f6f219437947b590c61bca353c8430d4d0d663da83588e271edc1ac401b8e26006a387c70f00351c2e385801a8e131c2400d4e5f866e076c15483669ab3042c0318f188f2f0744800479180da3de23bfc0891d91112e045844a8163021405840ad810a02b211fc06d047d091e0368246848701b4121424180da0902122c06d048909d604482748eab022473f415580d60552055c085015502a604280a8815f0214057473d810e399a0c8c0870321063e043818e832b021c0ca42d380da397a05dc2d30eaa36f46fa8d4d1bc20194150807f041e1dfc6c681d101d635646278279033a09743c8879710b6203439e87370176024401f80471de22f326accdf51e8e40ba3bfcde1041e353403f8df505423edc65e877f189e038413c8045033e3e023bfd0310ec701ac6ac475585a61dfc3b187551a8236a46eb8c4300fe076c1568337041e09843cb880d0ed23dfc6f8901320111d5681c903b0eaa40f481a503f8b720ed281ec20f0492408e1518b9520462d623aac07f0546368c5d28d63186a0cdc073819d007e09e43aa50398f5a40e481dd02d1a75) (q (ReplayFast.packedGroup 6 0xcdc1308dc30f29315e62b8f871979315e153820f066e09843ca87bf070a355c65c4be3800e0a9c107808100ca000462b8da31bc633dc5e68b59066e3ebc042826116fa1e5479d806b1e363e840bc848b0b0a2f7c0fa851701b22f5415c849d17c533de003820f19ee35526f5c4931f95368e62b8007054e083c0008da3179a0cdc43282610212375e3ca8dc316d1368e62b8007041e401c6aacc4f10ca3ebc0848c0d10662fe262cce09041e21940848cb898af000400382a7041e02040328c5718b2378c6aa8bcd16b20cdc0428da904c20a5c3c98f3b1e4a3e843de848b16fa01ac06c81f517be127c6598be29aab0a9c1078ffd1bae313a62ccc57000e0a9c107808100ca31645e68b59066e076c04282610f263cec7928fa10f7a122c5be8c6180d6403a62cc007054e083c040806500d2401c627833703b609843c98f3b1e4a3e843de848b181a079c06c834d1129315e0cc800700020ae46d18c5716b237ac6d44c579bc60ae4153820f0102019462c8df1189e318419b82611e763e8424e840d18ad316615c82a7041e01946f88d5518b137c615c81991e6a37ae14b864e9bc7076c0e88d8c9baf3f4419b883304c230343c98dcb9e4a1ef26d4c1991e6a02a45ca805303362da26d1c00105aa0e146248f35177935560408c4f18c20cdc0ed84931ea1001e0008d55000d30d61558f32800f34945d28da31b7a001c61a80dd1b5200fc69d8d410e4a01da6e1c7bf1aad36a669d8007186a00040ce8d631ae30e146d84d57870a397c17c8fb72031001e00080071aab0de46d840079aaa368c69d8dbd000e34ec6d18dbd1aaa36c481081091a82370a6aac00103323dea1c0c3810df5001e002800710c9350619b82a90ec21e3c0ba801504c105d619b81db02e934967ff800099ef3ff40004cf386da0362667c2b703ee3fe2663c1f710d932ce3408c5f8b7a194262ec533099e3bb203cc39907d5000600080791be11dde398877680f3000403c8dda976712cc7cf486d858a3a8a3d6c5b70ca11d463a587328e2316f430a4079800235143d6820f054201e413c825d1f5203840408065000238ac0e8819d1b961d0c39b8047177a383420c8e1b091e101c7094079800231243d68001200a406a000c0790ea200046a08dd706f635c443687111765314e3b081769887037c7bf872a90db0bd46218da9054e35046b8819d009e01fc0328cb3008a21b40b28e971c0203f420e84111bfe37e46fe8457091e21a2436cda9054e074410781091f120cc40278dc31e3e21b47a48cf703e63be474b486d85f20c3c0a48cf690b33c947a44737807e037476440018ea201e43d680650542216407580011a7e3074040820f04f2097479d873719063e9c66781d31f4240b41508d3f183a083c39b8c83009a092c74b8d551aad1cde07581a3008a21b2000c24901d60a840328001187a2eb439b8c5319e63e9c7818cb1004205947cb4c5382ae057c6588deb009a3e2a39bc001187a2eb439b80471bc6107c1258dec8e6f000461e8bad01d6092c6f684251bd2067420f8f811bc6025e22b80928003000439b8c531f36025c0228047049631747d38d25083e344a62eccc7083e32fa04bc097181a05947d38bf898a71cdc0ab902302be025c023824b18a6109c20f8e3698a7393420e8e388e6f083c0e8807f01d60a840328dcb16b21cdc6068fa71e062fe4082816518b6141c2858c5d18ae126c799870f0732107462947378542083c6e5815f012f316c125842718bd000610781d100fe03ac150806504963eac0008f9b1e5a09e40ce8045008e097479d8fa91f421cdc04b84b71e7a3e9c68984191a3d3cf66618425198d3cb662f8c0d1f4e4002000c0650542083c1258fab01d63cf479681d118be109462c84130002315a800cbf90092107c6294fab83a201fc0758dcb16b2317c2128c592002303478181051f5540062128c5903a201fc0858fab883e104c6298fab18ad3e6e5ac8b7d008a3e9c5b44f5581fa3a5a79ec0eb16b23cb613c819d1f3609726e5c0eb033a21b613c8ec890b31eb442c8f2d1a6521663d68e2b1e7a35b23d6cd3b10da368a3a8c079200a1eb46a08bb306f635c4388c71102c605746598fa719ed1c4607281d10e2233dc7d3885919651c46085875100821c425f0c2ef0d691eb680287ad200a01e48048065041e372c124824b17122f84715900105ea3d5223cc2990df5070e07b81c308f202aa7aac0eb1712074402a829f01022da47aa816502ae2f745be8f03006a046c08c85070a1a142c35a8bdf17aa175424d901d045d3d5614f8b8916d2066c075805501ee3e6c7aa825ca05f1ebc4214f5584ee02a40568479038d372e804820f200a01e46e580c3018203cc1248b89172a3d54811c2f516d13d560e8829f033604247c483311ea9372e804820f00ca0a7c0409005010a01e41248b8917b6015471581d101de372c3a18fa904ba09dc16780ad089a3f2a80fcea7045d407613b8f52a01321b469d4fcb902e3f2a7d1c4e5025d3e7e16286809b97122c248848f09262f7c5ea8be303ee01bc6e54f9b83a23dfc3ca4e2b90da083c14f80791f3638ac6158d7f04f2038412e8fa90e6e0bd47cf4e2b849609241078e2b053e407412e8fa90e6e3e8c07780e120122d642128c5e9f47400c7d1501d84f2400c5ac5009a0062f6a7cdc2491f36) (ReplayFast.packedGroup 6 0x55417c87a11c6a38bc6c685991c651e866f185070a2e1e840868d8d02d238c23d0cbe302d2391c2478e3c875f378c153820f00ca02045c48337021a2ef41d7810b02ba0bf43d08eb71b312ef61078b891bc601940868bbd0f2b05a40ae8d211a3e123c3ca4bbd9b2a335c24781611b22140c6cb4b899b1a057468747958a06345a0bcc2a7041e01940bc458d9b2a12446cc4179988630741bc8de318562e2419b810d10ca098406981f50f2a3c6c61e848b0206378c6628bbd0b1a05e465986670cca06640578fd0988732e40b18d7e971330746f18c2b066e043443281f5171230f608481630f4216346cc4b899712330a615ccbd02c63632432c06b066e0434130848b0f2a1efc72f82f902aa00bc01081051fe6219407a819901b20b540544c1d983a335c0b18c6e983b05640ae8c948f770004621800104fa1eec153820f06fe0e1467b8e0897bf02140e54bbd997a332466281db093e04323ddc37f070a083c70487bb070a382410782a7066e09843ca87bf03b60d9c80b8cb903ce37425c4c49119890ebe68f84911a4505d613e820f00020ebc6928b891fd605d25d2c57d0df50c9e17e8e5e82eb05d46fe83268fc7042c17e8eb70f410ebe1d78f871fd50ebe0008385177a00041c28d45000209f41c2900506fe355213ec007000234ec6928ba500c21f8c6b180e502c605a40ae8db1194e37346748fa70a0e36f46e7827d0936142c6e243ad875e0eb435a427d9ac6074408680150f7a06647bd827c8e6f3c8402982970e6d2f3604082a9021a1d1400c87db07d51f8e6b880008f7b020415487e2821b020415483371ea1001e000810d01b6001c3de8bad01ca03a406e8d6d1bd230f47bd805516fa2e523dec007021a00048018d6d01be3ff461e4007821a00043de80dd000e355c60e473783862da2003c10d0f7a0374072800700021cdc6158ff5179a0dfc6274bcd841e3cf239bc10d0f7a03940008bcd0e6e2f761498f20979b04343de800117ba2f3239bc7371afd2f760728d4c97ab0de46bf4bcd800e083c08680b3016a000439b8e0919720cdc0848f7b03323e225cac1c116d30e2c37d47bd821a00043de8b891ffa307406f90031a651ef6086800116d21ef25bec2971f712da65b4837906fe312406f8d7e96d340146fe47bd821a00045b48c570f7a3d945ac80df17291ef662b8b7d16d2001c08680b7016a00047fe8b95041e2f3419b82610f2a1efc3c98f2f10ca005c3de810f1cbe0be411c815503ea2f7c1f98bd50a16165c5ee4c5796d200041c28f8717792df65b48123000e043406d800118ae375c5be8f6516b12df60008007021a2da40918c5718b22ef405a80db0246315c6eb819910662df262cc0db1b520a5c0298f65172a03b45ed81c3070f0e1c37d4c5798ae0e145de4b69800e083c08680b5000234fc1938b691ffa31626e5c04b1ef60a4c7be4c5998b204244328c4f01be363262ccc9501be2fe25b4c0070002043405a8d3f16d231626aace09041e1eea5b4c38500010c9e5e6832716d134fe69f8fd11ffa05d269fc1991aaa0e145be8c490ec62ef25bec20f1a7e1ef61078bcd16fa0cdc3de8f6704c134fe6248f3504ee09743c98e091b9634020bacb6903362e52086c001021a05d41bc8dda9963132c29f4175821a376c0868de102ea000417a8d3f03b634fc39b8c3d1962067c1c28f4f1ad91cde07a8f2c82eb00040868fff175904360038001021a05d4700873703a235361bc837f1afd1cde153820f010201946a6824d06f23124710803f0e6e03fc0818d7f1c3606747ab8e0d1c563ccc39480769c57123c2028e128e6f0adc1bf8d7f033a3f1c39b4d4d81ea0adc7d84175800205d46a68e2b03aa310c6994e2b821a05d40008d57188634cc6a28c1d007e01dc395877b040a068c6414d5781ea310c7158d4499070bd46414c43870a35120bac10d000e00046ab80f501fe378c0ba8c4f188636327abc03f08ae3a8e03b8dff9f32024a621c19d007e310c03b4175854e083c19b82610f261e543948f1b02e909f613e8fd09aaf00046ab81db1bc60e147044d57821a001c0008ea31aae382462783851b1a37fc0ce8f4f807e04247834d578002001c0868ea3054e083c19b82610f261e543948f1b1aae05d67a7817504fb0bd413e8c489e9f3f440ba4d57800e0a9c107833704c21e543df8001021a3a8c6ab8f3d870a1eee3dd8c489d473a8c7048f2d9ef60a4c02a80ad0afe0e147ab4ea3854e083c19b82610f261e543948f1b1d453be60fa81549d473dec0cc817582ea397600280769c73199432847bb8f7632e2715cf7b05260154056857f1ead37fe17a8cbc821b00046ff810c9c030de46a24dff9ffe37f61bc8bbc9bf33f1c12e4df180423a5a6e1c01f1d2d2f8e7e98d94966f16dc2f0427d833a35fa086c007054e083c04080650002043407d80f501fe040c5c48bcd172a2d646f18bdb066e06747c482611a82001479d872f1f4212dc049410d800204347ff8b88821b001c153820f010201940008be31b86378c6eb8fff166e2f3419b88651cba35041308005021a09ec13e872f0f2a3cec049856b1e363e844218f4f02f1375e04682a7041e06747e88b951b1a0cdc13087931e4a1ef44198cd69b870a9c1079003179a0cdc3dd8dd704c1368e15c82d89aab0234153820f033e315c5e6903719ef)))) (q (q (ReplayFast.packedGroup 6 0x133c27c83b7106a0f5c4aa41a59152262c314865710061fa40d486bf0d6e01fc04185690a56329c4158cc90db225e449d895510aa111447a8665102a348c1db8ec71a4e12d4466859f0b4e160c0d28c3f0aa9348e3fc881b0b961a842734d0f89a213e2454cd23109a200c3f481a91b2225ac45489551b3215a468748a98106348c426880300fe06a46c8896b194e25e42bb88a9127608a447a4d27814e349a49dc35706a6233449d82df030a0bdc0e3837b069522a6691884d100606a46c8896b0ad21adc41588a911ea196c4cb48a98106348c426880300fe06a46c8896b194e25e42bb85690cc6215440a87f90f621db404088a9119a029c6e88d3312761a9419e48a98ad201fc03e88a9035937462bb80a71b9f06140e54d8d8aee1afc2db84450aaa36343254d9180fe020c6e78d911b2a25e42ba83dd09f1373e2af85610ad625e44aa84d107c613e26e6c6d50a4d371636a83229a471afc69181a90d7e3b44295896b1b7b0f746d4c4cf09ed366632c89969b1b19bc2c186fe9aff133c27a41a9835235fc2b4896a9aff04f4466856d035135be16f8d6384d60d3a6a7c5830aad31562db864a92330d6c1a541a9923225ac29581231026048c0d4891912d614ac61f8d7f12f2020c03e859f0b063154426876d0f621fa43fc84e90d4a353c377846112aa35562bb84450aa9353e03f807d010206bc19e88cd1276316e2bc8c1098ab24646b1896a98a31dc442f4c3f9afe135c4bc4c379022167a48cc919027a2334454c201115130460c28556923306a435f88a90a62169c7608ed0835306a429888a891070f7475f41a99aaa25ac35f88830db2213442a88150352363448c41a99aaa25ac3b6812300fe01f42cc81a9123304f446648839aaa25ac441807b00fa020462d8d4f12f236642c1859918aa15d426885570aaa016c27883a5022200ec6b78c3f185a087c110821904fa1ad461b83450daa314448c8fb705fa30426b7c11100b606e423980ab018203cc0c782731add3156441807b00fe020c03e80811b5214cc62a4d998d7e36647684d4f8d7e01fc0418587198a150a62acde51c6e31546a784f300a604440dc85531cc21cf40ca82671df936a603f807d09de15d42bd857d18aa353c02980ab022203040c84c5b8c3635544b584b5010601f41db8da9086610a402684cf09e63bb42ba857d0a4a316c07880aa9b533554299896a9b33212c73486ff0d0a265a6cbc9791b2b161c2a14d9180fe020c26484d10a8a25e26aac1230a5635fc6aa89789b1b3ba44544d7f80fe020c65384cb1ae320146b6c7fb09d13556091852b0d7e355425a87f909da0edc6b68ec712a935b625e89969ac714ac6abc6bf1da135564268ed09027204440987f91a9b213c274869d1da134fe25e865908c116ee2dd85b9007534ee25a859e9a6714ac27484e702460edc693c1cd091207ec25a85a6994f158c6534d25909e398a691c5291da13486135864c9a2f15dc4aa8d0f9992265a680cf750db133de135834899d309ac66bc2df06913326041807d097a1182662c805197b213c7684cb985b60d7c19f4ca78996151264ac2bd068a3d8a641c0830932205a637c08501e6036262cc57f1d96036404281c898af15dc2ad4777840a1ddc0484c4f80ae02aa621c7310fa5216e031885b1d62053a61ec2a306cd30ae2de864a97ab0a8c3a187c106cd2ef602183f3175b3fb403b4b89809602aa432c58f09ae15523f1c66d090d1eee06285bd1f3d1eb634285e50cf51e8615b82d88f2b07b40aa458d83be0bf40a443af8bba0f9c20d857509e909f608881e50366063a0fcc22f05c20bda0bcc2a7041e3b220bac0e3008e115c04a410d8cc61eb2003c18f0326047c2aa40018002001c0868fff175a05d46b681631e72376a0bac3851bb50436003810d00ea05d2086c00702ea1eec0868d331a8a058c641410d8f7605d413e82a7041e01940408007000205e41d78103021a0adc0fc858d1f4e387c6bf8bd50a16075c709849b177907e60fb8794821b0004003827d02ea1eec1d78179054e083c03280811bc61e843f180d303f221940b4810d1c6238cc5c487431f52097413b8be382060b62086c3af02f21f8c0fc886502d2378c1078065021a2f8c2858c2b187a127c24d8e40987b38fc24e8e4e9857040c06a80d31966307633382d897c7162472548659bc6083c0328d8d021a16246cc47e39bc6083c03287e3021e055417c886502d22f8c08682f51c112f8e71a8e311c662e26285849b1c591f8e6f1820f00ca2e2408687e302d205746908d230936102468b47e3866e0a9c107808119ae1f8c6cc47a18f76378c000800704fa05d41d7820f00ca12943ca80d303ea2e2408687a102d2057469085050a06345c24e8d270d021084388479d8b8a1e72432cde3054e083c03288651b191e5625281030b2640a42bb84c6875f0ebc0bc87950b1a3e9c70f8d7f0b32386a3cac3af02f21e547d3850717ab35fc0b48e1c8f2b0ebc2c6cbd502ba0de468043af82f20a9c10780650102378c1d780d301821e540fa858d1c5e38cc2488bbd8e863ea46fc458d841e0194086858d02d22ef42858be30922126c71d4be39c92123c71f4bbd9c8e1244725479582f20ebc6f1820f00ca2e240fc810d0f2a1e8610782a7066e09843c98f2519ae042c17e814e875f083c03283af021e) (ReplayFast.packedGroup 6 0x2134425882b1cd2195432f864f1eea3016337870091d7406c4a681291121239641588db909a1b7a459c3530d6e215442f8e632035223645288db111a22ca468c45709d922ce4728c05116615c41aa82db0d862342471cc8d18fa06745f848d18d6e022c044852b1da22134415865511a2238c4758c15108923ae04580870992132c62b88ea980b1b0c60284cb183215e44754c058a5615a40458085010e3b4442688550ff2205460284e909ce07ec09185a7039615fc47188bb88ae113c624488d914a34bc47588bb0afa223245dcd2f11d622ec446c8b302e222cc44680c7017a021c5c3c20b040234b245dc085010e4102452d009065e2e1c45d88a5184d306604580870992132c2ad88ea91a3022c04488d0980b021404381c9038a15e40918fd111d5234632e810d11dd229660388d1114a08a448a8657208e22dc1aa8c050ae2159c4858d2f121d301635f8c22914b301c46880c9006208fc1c283790452411c33386c30116022417a88a5109a206c60288c90c52195c2e68c158b521942468c0c9006208fc4908379070a0bd40428087038a2344602cc1518320cdc6024c07810a022481248a59da21b6c29486290c4622944c6852f207a259a45dcccd11ba250c17a9009065e2e1c481904711761b0c0648085011200c4043823f0c5e40dc429878d0cce0a6c1638379070a094460c8c0505fa31940cd819f180d411e17a80850112021c0e281cb070a1be414d5045810a021c821c57d208304f40e5503d899e402e368900aa077022c044865f021a24da81cc08b011204326e1c0bd1b8539be35b835f1cdd3dd61af8914980b02140438c051831246e36186c11235322665e87b498471adc7ba4c1581123054611819d033e3222611cc15010a02245f6819b18453dd67ba90378c5e1b6a4a6c569129935363da884f1aad349669287b4929b1adc295885f0f6a1ffc6a6489d8d6e22744858f751d1122661a986b7010a021c44c89071d12213c4a887b50abe15a40e5813d1299254604580890cbe2542819c52d1fa3132c2744d2f8116021c2ba903298cb31945f2819d18cd2e1e80480c9018e02f40458085003e00c44a48b871a5e235c0b88989207215d42bb8971206e257c4588e97041608fc094852d04023f4464c8c8717d22d84228824d192e108464e5039929240245c38d2f11ae05c480e8988a06f00bc00f81409a5f34bc0428089010e1be466688ff05360e1417a81c4a06713442ad4d2f810a021c17a81ca999b09dc613c08b003e02240188c26970f022c00f808900622e1c13b8c26999704344ca4b87924e23fc1af8b86980b40cc17e8c651996068c6024b87817a021400f8089010e22c48128379070a333474b8d2f02ba2e1a81ac5f50d6940ce04280871a5231e40d18c129a571edc38e868e98f71edc40f85ca982b02140448087182a34ac0d18c7aa0630c0c42b86daa047032c064808b011232ce659864e90d721ac38050018116022432c865712a304344a84c27821a08ba60cc085010e309c60c4c8f8d86408a613d001191e067c613471b8e3621c260ccc191a5d40b660e8b68a0470c0c76888578e42215a80dc08b0112197c80d4f418b060d7c7a050218b0e150280ec08b010e409a7ccc03f00ee3e6441f501b821a245280cc52b12c5405e295890aa01f19bc327471f8e3e13a2804c02f018e0552803c82d10e135b638e87b69a0335b43da48f591ea139a63fc6b71a01306663f81a3183140060cd819d17e530b60cf8c2c9ffb0aec10c82409feb3ed47f9cf0902913fae15a8fb09fa7015c0564221843e088435a4fc7900620442d04fb981020a7c3a14fb1842209027d7c4991f570e7c7d3c5eb07e53e8e2f583f09f3715dc6994f978106125c40b4f8b849e36e27c4c2ad03c63cca7c0c0531eff03d414680ac9efb07bc1a2818e9ecf1b143804f6581fe3d8e0f480d89ea303fc7a7c1eb01b13cf6159828b1e73084c13a4f358cae376a796c6290ba639ec36d4f2187ee00ea34fc06b0d3d304626b8c109e1b11442278bf49ddb1a44764c71d10a52eb65d683ea9d7f2ff40b08be49d6f194c332844a9c9f09245f5469f80de147a183c10101e62fea17fc2ff0d3e0c1a725c03f08a2024a724c53d086d1e663e187989c8f18341234e41902a217a71fc0e9091a38ba71ec0491f4538ee04482bd01b138de332864c9c6b3a345fc474989ca1d2403b4e33820e042c5f347498e9204ba718c47b098d38be0318f0c9c5b017401d4e2b8b7e1b4c35a4e1f85ae19b404f829a9c3b12742f283f298db31cc63a850318d9384e07a80ac9c130e440df86fa9c030da417283489bfb0d7c7318e6b0e0537e62bf80a7039937a62598e929bcb19c431286909bc739a437f4de183f616826edc5ab0b99375e3388dba9ba317bc40688189b3316846cbc81510e936463fd88709a67135c2ab4c3f8222063a0d2c1a5187d267627986af0bc106960d285371339349e2688eec9a2f13442794ca781ee131a61fc1a5133a1c1c0d2899d132f0cbc373c6cd0dcd19ae33586fa9317199c37d497991ea13b24b5c7071e8d255638386fa92771edc38e869491eb1ffc42f48cd8b0e15842d048a98aea134427a41a5834a21347b588a90c5a262a0d4c1851ff5069640187e91152262c03f8083132e195c0d2855f1a2e365a0d2c9970fd206a404181a512d6)) (q (ReplayFast.packedGroup 6 0x19c42f6506180de01ac35786a90a4d417e35986ad0a4d2f6e3918f6a96b72f6c22a8b5aa0bb158c7e84de38db2378c42546a78db21a9c42550498fae3cbc3008f33001e3d226bdc6af0d52148a434c07f10d134c62d585ca8c2f1b4482446138c2e1aa43094cfd8af635fa614ccfd02ba35ea3a8c1a30ea1306e60d8d31033e30a260dc1a30336306a636c16302ba31b25f0c5d917c1416e35f86fea0b3111432550578aa2164a82ac66d014e1222829c39f086d3c3e0ec8f0e8ea3024c3a8812ea0a312f4455504f808601dc1e387c90e4d413632f85d296cf01ac0348b66a09715847a14c438a6e265a372c147028a1c52367cc4301250cb6367832d0dc9265e3838996977b0e645de4c6b81a20334037806b18d6164a824c06f00d6133c291504792d208e4484504382ba405a820c7c90789405e80b888e991b14dc34f80d1019a01bc03585930d9a31ae26b852297832f040af8b7896cf31ac6468b6700d601a40ab8b78991b01ac6358069171d31ae646815d02c631aa646cc8d02b2335281ec23b0eae053a81dcb7f02ae2daa72dc15d1b093916035806917062e6c0ab8b6e9c87396c72185e71c89396e2f485eb1cb5406e6f1880ea03315e40c281c698e305740b18c70a02f08e44535015990e0bf46334f759ab63d065c5824b1719356e126824f1ab53c662bc86fa9b0301b40348c9d190e09345b04cb5996a2d941268c9e9afb01bc035806919fe2eec681c15d1af92efe03580691a062efc0ae8d809d0316d430a4dd58e561f5c1f5800900ed30f60ea8c3c98fb038c0ee819f0a7a025c80a8c7c9a9315e40e64d258f961f8268ac6051f6133d66bb82491ad533362398ccb874a112a63ec109033e05da632c2a501c23cca62fc54f1ddd3166775823e9883076478c4c2786f60d2260ac4d907661ad2607c5510a49302e153823a970f016c1f384f1086126660dc8c3e931b077c0a749658aee10f443248c792ca04a4463497180da090401880d892bf213440d85ca92a31b0436c494d899e250e36a86b48ba307a471d44e38d42138c2e8493d8392071c02980ac926f1114243490f8b6a243a497c7ed1041248636a851c923715842c3853e922b19b4053829a920f0f3c1f0803a9207015c05846e78116022462f46cb8d961c1c45286e68d9709ec36588dd845218da365c6cb019200c411f88a511ba2484481899891bb241c48d86cb04f6237436d884d1036022c044810d0cce19444c685a90cae173246ec6cb019200c411f827b114a022c0448903021a237432b891491bb2374045808501120434333891505360b1c3488f351217207441d48dd8116022433788dc920f1b2c0648031047e22944cf8927120708e46dc48dd8cce193a365c8a50c361b2c46e86e5120618bc312899e9207266431389a691bb1b2c46e89990c4e1b344d348dd8c5e1b2c30d8625133e1c1c75246cb8116022446e86cb120618bc3158cca9207022c04489a70c5a04344c848dd8c3609ec45286e511ba269c31682291321237631788a50c361b9413d862b0452265244cc8a51286226430d86250c5e24f44a488c98d961b9638386e4913309ec4a189030116022411489370cae199c32786510cde16a42de85cd127a20643648239101a17ba444c5a91cf909ee44488c91292250c45289030d8640dc44c86b711ba40ec426882b1286237406480bd010a022416c82cf188209ec6ea48eb99ea369417e8dee913315a42b0892f1a5e24ca444c8891192229444c88eb1a5e262447f8085010e241c82188d6920f257c0428087011e05c460b48eb811602142bd866507ae121a44cc889119223fc1a9889905b625c435d856911d6241c4d3865b1215243e31885e09217022c04486650ca216a42de8e810d92267a483c08b010e13242658c57131123ae06580bd098e229444488c9134e257c4b8808b0066007c04484bd021a26541f383bd1c1d232638388a50192031c05e837705b20e3a460c08b010e15e42ac48b7916e303c2278c0a916f114422a8d14916712f46f348999112229444c892691431acc17b489d9c82168244cc7070dcf14dc37348919cd21c02446c7ff09cd222644688a51142224444c8d2f06a61adc0458089208a231444485611d122134415865f021a232244cc8a5112222dc44c855f0ad2158480e896291330d4c44c889d0a5622ca44ec08b0112227432f810d12cd22ce0fd83530d6e022c04288b3102a169c25a8e63109a20ac32a866112a222ee2bf848491330d4c06580c9018e009c0428087038a316409188990cc2253444e48b7914a224446085690a560d4c35b808b01120434464865f1a4922461a986b7203622dc8229017121615a442f87ff102a22442b48085010e22ec0fd81c9038a15e447548bb8ad2022c04285a70b42160c5c3857f0af2241c48784cb1176139a5c3c5690116021404381cb0ab223ae0919033121d228645288eb1142242c697890f02e2066406380bd010e2e1c44848a191d615b444683530d6e229460a865f0de620ac3d9884d1142398c613901902e23d7a613c08b010e135c7a0855c9143229444688eb0d6e15b41a98c150cbe20ac4268e890de61ecc16d8d2f06be0cec0b888a098331a043294c158116022408680cb018e021c4b38d2f12ea164c0b885871a9123ae2b6888d06a61adc04580890a5640e447586c31da2) (q (ReplayFast.packedGroup 6 0x1fec84651c1902a21028dfc587162546f61db908ca3771bd41ca4fd590563f528dcc583182125468c48ec912a146de25a85830b3d46d62da91aea30b05bc8c251ab8da246aa8d9c2c3047d46c61fe8430a35f0ff485651ad8b06416a8d5c3fd0c2946962b491a4986f30dc48d4ec39d863b428d4c4cb1ce5469e0e381cb01e602b28d2c56b0ac22bc2810c4cb2041468e32d8c7ea3431b1c380519f859e462a140c2cf0501467636885930a1e12cc30c50ab8d8e42aa8cdc4a5087a11fa886c5692219395e7298d9d0b32395a8ccc2eb0691465e2b08b14a32b04047734c898d6e32227ddc57d099e3eea8c9c06900de02fc06884c7085946461a5834d01120baa8c7c08701120d32175c2eb05da00ea5efc08717bd38fe0418e3ea31b0d2432286b4916715ac459518b9dda3daa8c4c6710c461a3a894c6692251461e0b78544a30b07ec0e35183897a023c230518184022272898c4cf226145fe0aa8526a2fb08040d5517b8ad6158457d51318a6a44c28bcc5610ad62c028bbc6d30b821ad28bac5610ada290a8b9c6b106913db67b68ed0a2e315b44694d4d8d6e35328b7c6d10d6945b62b6856b146145ae2b5856d145524662c3880510e23654771816f123145a62b08aaaa2cf158453d4a338ac215b451951659d861b7a8b1c65f1055223644688209dcf15fc773516190621f628afc4cb11e945761de8d22a287450c410515b8ade1eda8acc80d10953d862d586c11ec1455e3698324a11f0edc84748f58d7623d28aac16f0355454e36883fd0a39454602a80b0a1d715e4875514f85ca0da41a5514d9cee0a1a231c08f10be1fb4231514b8ad215b42b58a26a29301540555147947615cc57c5145858e0a6a73dce7b0dbd450e3ff84ec91b7348c46d50cfa19e0c028a0c4df031a155a89fc42900a210c2754cea90b9944f6052829aa1bb437428f513b8da2186289cc65712bd30de4018c36a26f131406c513589b200ea899c17d039144c6366851ca25f1ffc4104cc58d7e14ac6629118a25b188c88d9105a20a21c24a8c62312a144ae35786a90a3944a61ec890ea24f19c43118ef2a24b0c8c891c1ed022e0642890c6290d21447e0b7834a98a331440d8511d8b0e44647b4911b8d8a19c437f51198996246a88bc03b05da445626d86b4a227161c5ed511181de3f2a887c801101d443629584ec9d833b0436f510b8e463b42884c4c5220f0f6c2445105909e3daa881c6711ecd44060f280d8a1ff20ac4268f6aa1fb17a46f150fb8cae1bca87cc6bf1cf943de42686d8a1eb0d7c7af8f8f0e0137f61ad839298db05a46364dd58d8e37f21d7c05d075d36363328d8c8f7b076c3de4dcb81ea372a098c0490261374630e8dd092bf187c4af45ed8d8a17b26adc0e91ba933d66ad8cf498cb01f46324f8980ca3e2242dc1e110b51eb624e87ac90cf03a4433486d810a21b2772c3551dc941c603290708e17019438550338ac640ca49bc577126d38c607b8e309f4712747d1409781c6025a7b2c2b71ec936562b08d94999319646644f5781c63d5a12dc2a904b543ce24c843aa1e31254431485d85562172428c03f10a13a7e2b08e9ea1db15e487650bf80ba42fa85bc48d216d42ce0f890b2a1df07c48445077808a41da82ac57f20a93cd630e8f349c8f0b0c7234c118af230423cac1170f292df607b8b7c907f037441f4e898d6e3a2262ac66318a9317e0f88c5ea15317e485441c380a6070a3aac2bb0ea943b60c28558a1d706142ab86b3069d43a625990e7857e0362872c4bd0b3d438e333866311d94386108823e850b39dc14250df85ca0c8286ec9211f6d436e29984f2a1b3188432f8ddaa1af0ad412247898c42197c1298ddb10361e22098c4e502611cee39d800300262eb286ac2110485434e40b801307d5434632b85caa19f1a942734eb79d6e1932866c6951d921b7a865c6b30649432616f834a87df0e641f74d35896607dc2c94c0b841e302a616c5630ae215bc5144c1f983e30b469a50c7963e0ef458550c58cae174c861c90b0d21317e08f8c5e90db01a4078886c971303c45c450c193fa280c1de89fea17f0a2c2ee90bd842608ba85dc4d10aad30fe0f88c3e9dcb159c77250b98b8200ea6f1c6bf1bc542de1cd844f086d42d61a78376a16712ac82b50b1822e3c0a857c6650b86110c3254c1585ba3052856c6d10c2142ae338870110e21ea441483010d4617ba6e8c5ab1e6a19c46e850a98d521abc77590a7856a09027d6cfad02f5429602b80a8a147115c023848f073201e43e987c90a5a0f12850c07f0216076438a509f8732123c0ba8733213b3cbc1f5509b8cba172a4afc6c10b56257c36d50998cba39f284bc52b191a22b284ac57f0399424e0da80aaa1233d243a98f050261423e26484e6a11b158c26584e6a117195c3474e6b8dfe39ac768502b8cda40aa720ce410b4d42262a88190a10f074c84347778346037c3bb4c1f8346066c60f508781d638ba842c35b17b5420e0f08f48a10315dc242507f8e62024283ec229114541de0d19076a0f702fc00e9079852202a2385c081041e1c2a83bc0df012531f60248c7ca0eb11540494751808a037c3a850738af6133c27c507180fa0a840708744a0df01bc03686d10c2941b63688526a0d701ac03481d703c22dca834c7d320cf1f7c21c506597d6418e1248bee8bdb) (ReplayFast.packedGroup 6 0x221a985c15717e14c263e787389d1f07d4747530784320aec11f5305821e3dcc0aa5303a1c2013c0618e96a6032c5c2958b30a5ff403497ec2dd0652016417b52fb88b20a228b0d1610cf54be624f84930b3d42ee33190baa5ef111462b46738ce6162437f52f585860912979c5a925e31b441fe8618a5df1234260489d8ada2272976c571025213b2975c13d1da54ba63ca8526a00f401c38152e78956112a972c5310a5626e2971ca830a5a270a970c6710c4639ba96fce6109e54b761ad823106414b6e2248554a5b3136c29152d7a52a440a96ac3291da54b4e1aa882aa5a31adc1aa857321fd4b3e02e8b80994f11b465352cd80d6464408b803aa59717ac2f38e168e371b1c38d8edaa59319947434f2783ca021c0808f26a58f03bc7f852c583720642938c0410212066c072817724e201da961c1e124994b0624d8078a57f123c03c4ff781fa01a40fb8ff6a57b125495dc39f07d54ae608481d102ed3a8e22a8ea2a56f045c877474980821d2295ac3830df54ace0f0814ea5630e6427283c498d3058c0ae8c68a17716dc3264e458aea42ea66ec72b00ed326e2de8d2098eb01ac7228cdd1936057463a4cdd82b2058c66e52af830a1acc1a552ad855a0d9a7a5c56b1055396e7a58db49a0f341c72d8bc2a55710d432552a98cda241448f90e58ad64392461c5610ada230a953c91f097a2412952c2db060143f63378e6a9e9717ac87e4d1181ca08147a580769a1b01bc036806b1a22338c2f58d0ca5471ec419c4f6d8ad214ac7b64ec99d921b6a950c15902ae2e7294fc06d00d61ac43548324a53b2e7c2f58bba8e3f01ac0348c77049a2d7a36cc71f0db14a6e0738716a5330d6c67452978dca0c1294ac86f10363cd2949c329063d4a46690826b22e54a3e31782cf0cb6462a690c6671a414a3630692369ba31b146e84d5b891e356a929c157251948862bc92528fc7029c3f152158af24852519c569146521b60fb886c926f199449b4cc98ad63322824c5792441345e2ba8d168dcb018c372485982b621625e6c1db17993c8e0318f2297ab07545ea448380c64122240c4830df21202946c1d324992eb60ae8d5b0c02052c00b800517594a2e03f8f0ea2c71ae48b152898b3e365c3814ee585ae0b5406c42e385c60bda3b7c567099604a4274876f1dc94a1e15c8f508e471c8c36f52858b0e3b6a941c64d0eaa1862940c0850116121a93fc0870116156a93ec153064949ee173923ca4f31aac3568120a4ef0274242527581e202b2914c5792451457e2b1915e96ef058c0ab8b76a4e71ac43548322a4e33c5c393526f8c161ad2914d2290ab621940f880d8a4db1b4c30a526b83ca3bba934c2e91ddd37be6f78bb7049236aa933c03b030246428e8c6d523a149061169240a387470c88c5261839a07240999260a4cb0b74715526387aa134c27c51158da24452930c0870075497e0438089069d49762b4856b15f12e060458b80a4b7164c859925983ee0d2a92bc1810266072a92ac2e71285494e0998183039548860c192209287135c4a1525185660ae43264097808e025a927c2df05ed31ce1bd90c897030e9401d4b6d970232645b6815d18e549360838f4899b714ac4e74b8197322e040b18cda9733055c0ac8b98a4970ec422551dda48e48f48ee48e58d6e2392924c2dd1e29491e16e8942a48b0d4c7af417f82fe155a920ce8b1b824902921c6d305ce1ad2920c13305ed48fe3308288a47b1b5488a523b826600ea6e0c2e105c600ea173c2e71b813cae02b8f2a86170c2c35a52398a1a140435a4df789ae48a26e0c2e900752f3e6fb8bcf0492370291bc2c3048139b635f8e6c9cd71afc73552358d3a139a919c1830ab548c636a84db05d21ad26f9cbc51be609246dc522f8afa398401d813509e93d9e2c191048e0b1c147b38587165547962c391e49177029c45d473b80ce1cea916c57902fe156a915c7a910e1487e08981150d692ebe90f8da5049a2eba3f1c57f0fc548a62bc8554a44f245c3138922a44b04642914c378b0e30da911c09b0391488626f8556a43f092c1278b9ea43b19646115105a20a416a679c36b19e5486e0be834ca433026c16b829aa42f148c77c851ca27f10c489f8e96a42b06142ad51c7a38e210a909c57d09e9484636886b5217316fc85c511f86b6447c2a05177a2ee00ea907c35b241b06141a5510b8d7e442a73dce7b0b99482e2998d7ea41318ac596520780ba407a902c35b1db5480e26c85bf22dd480626c8e2a9ed315a42c390211ed23b6a8ffc58713dd3b7e76f87f6a25f44bc84651fd8f8a1cba8fdc71f0dbd22464488836a3f31e2c12a5095814642528fbc81d1e6947d60b781c6a3e714d46bf4d999b321c0a8f8c69d1ce5390625e8e40a3df0b3c3158690a037406c2d051678ad2459a411c79f104547b62b48561162547ae2b48561161d47a64858694a3cf08e42f75137898644da8f2d1c32351478e1de908d23c344bc2e951df85863162736ce6d1da1477626c8e8aa38347042cf51db8e3a201a8ecc0d5098d467e32d86230ce2467a8ebc4d907ee0ed261bc561186d475612b8282a3a70b3c34851d189b21ad2866c4bd0c5e3b8e16790cc997b161c2b486bf0a5632f4402887120423b8c8e7c16f239b0d6c86451cb9e0a1f4a8e4c32b1da5471e4008540a38b3b5c84651c3900a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6c3008bf50fb61cac716807709be00241f683f317f6125471a53e1969e4f7e1278bee8e7f2d3c0728bf30e7e2f9c0f89386a7bb034c3068fb0a7b703940e780c101a6126c39d82a305522fbc5f693d785160b6239fd3d7169e4f6c5fb849d04221cfa9edc21102164f5c5a7873f09262fec0e780d3169e438417c8ff508022fd239fc10b00fe073c069873ea7af0aac15882a517da2fcc9eb8beea7b30be411f53d79ede0dd479e53d59d2e2d3a9e9c2a305622fbc6018103094e3f6a9e8c4ab17fd4f3e5f883111edd4f36246839b08714f2e24787f327933cbc03c53c78dfa300a9e2c24b17dd40f60ef806305fa004479987a31e9a005411d4011801e004481e53c38bc60ff45fb80671f7d4f0614e82b5056e2fac5f9820f05fa08ec3ab8c40a2231a2488853bf83a607545f2831b17e54ee60818bfb091e12449dc8bf6a77b2ecc60153bb82ba05545f253b98a2e2ffa9dbc40b276b2d3c9d9c24f18014ec678e8bf0a75f01a407d80d8a75b0cc49d5c199031d4ea60ea82a3102d4e9e04082a91e653f8615082a717de3f845f653a597e20c445f54e2d9cfe38b29d1cbf106222f9298bc0ef00ce123404187f31e66311498b868d18014e862ce8bfca73f1a04601539d818603143405317853a0a7c15082a517da2fac98b8c02a7270de45f84ff789363fdc5ff4fb99ffe2fba418c38517e120be9c98beb042203bc4178f2f1062127403393990bc63ff47d88bed05823ee45f981df17ca090c9cdc31117e14e6624e83f08f330aac12e87990cf54e5e1868bf0a72b092c1248c01169e4e4c2128bfaa7271eb46008249169e4e46213938fa0062ff49c6c59d17d13fde24a848f17f22fec0458ff69c3b092c60047c3a7162fc23d6c2a501de123c033824f04962d3c5f88beb20063c745f48bf303aa4e3470e80130e8a1f0c3d6538d854a1f6441887aca7174e2c5f49013022e2f9c0ed837b17e54e2e0e8879517cd4e2628b93878dfa2ffa81ac5fb20694e164d6852b1361305e76988e380b20502382c7010d7e1c12284cc1711c513fe28484ff0d69145628785151dd5360e6c18b8f02c233529c1c16102ce05a46334f4581ca3d12971d2e525c53c3636a852082ff15e40bf4c298afe11fa5dccc29177133067868cc099874e0c661845517f54e0e22b844f17f14bbe1cc8e1ca0cf01741f34f9981ba3e623f8c7f109813e0e2278c450fe3419c3f84c45889e4bba61ccf83098130c6717848316bb005c1f54b55869e07bc1a44b5396ba30c45aa824b16a530c6126824f18612d766228c3916b937ce5d78df29e8307c42a4819299eb33d47a08b9c9b231ac432290b49ae3132c6b8853e996b164c80e80d896c732d45b18b71049232b264fc11d031d2d8e64f824b16c5151e6c8908c88df11bc2a39318a6eb15c42b98af49c83133c8b74c858ad639024c8c4bd0b4d009e81c802713224dd260fcc1f190949861ee90da932318bc4c840278c5a4dd200fcd2f004e0214019802f003e00c40a0857924c1327e126824f193d4e0633386e6a6ff19b4743537d8d5a1ac43084d798cae40e44ca4cfb9af2057467d4cb782b232da9bad37d26e9328e0ac8ca2a6fb186c1968ffb114a23243655375a0724dd298ed31d0e654dee33483d9250132060cf8c209837306c64053798d52306606580c90116022460c53779e5e0fca9bad37513293fee04480871ff54dd631589a68abb135c2ae53738cd217829b8c56d0ad2286a5bbc03709ba315c5bb8554a6df15a451d536d8ada15a451a536ba6d2099c8cc5369807606348c85367a49e01649a3536586ae15b441551218cae44829b1cfff07294d86162864ca6bf12b47cf535d897a27829adc43f0c954d6698392f09e5b195c796492f8cba119449785d29fdb3fb495e535788ee313a367c0e3257a1144367535583be493263dc5ab18f54d4e0748fb493cb14c44f2535196362c8430e8b1ea69f188c3148b168c3f2c6430f8b1ca5630124958534d8d8e0d7c1aa886aa697199c9a4c5bd0c994d1e1358273045d479e36491e6a68b36e468482fd1c1548969129216a687487c01d534198ae4cfe61f8554a67b348c87b43158d6a186477582c1062a08fa99dc05301614ce607c820a89e715ec1f184f2a4f749ec01d528789664a1a8f4d1e90ba543b622290ec90af0d7c3618627254a215c7b55337896612ac615525983e2496299ac4d724954a9611c92a4a667161c82d52df8afa4b7a692c39b087234941e35275809649d2996c05b09e50ce61af82db06714c9e3619036982f4cb49938c16a66315f427c50db899e436a997c61d0ce21b14762532d8346305a609c1a30336304a995c1d501da1d128f8c5871cd220048f886fea65315ec27d4c998d7615c44154c8199022fda63ccc7917d51c463888680990b2ff4642819d19313206649819d190131e663c819d190d305e612819b182d4c9e0cf8d2ca6474c949914ec99d921a52992c6270c5a18bc59753239a0a2ccc3128b309a0b18843158b349873092461c4bc1978205a40ae8d04a64300fc048531f82163d2298ecf2f257908861108274a63707bc1a28006a63312ac6655317843217fc12053158a760642989c5f90d692e8e17a839486cf2e8c5e582ad05fa0d9a988c39f092a0fca987c03f00ed31a616d833a96ef07c40c74b6598d22ddc5b2530d96ce) (ReplayFast.packedGroup 6 0x4e263078beb00ca045c5f3807f0efe076c9c494152836122c25884b3095a1d145fb8bff17f21f94431c53d10c5506e9c4860f17d6046c08c802f283640d4600941d846e092c1268bef275e2d3aa0dc681271150665f7941784922d3aa0ac029005e08dc06d928d01b2129c5fd5389805200bc11b8c032712036c94680d917f612949c353899806045c5f381db0c1e2fac032807f0efe504c7998f2f27123e8c5fb54138232045c24f849d17fe3aec5fb460fa736504a304c6090c1e1ad29f0cbfb020603f49f0523d806a0902723c0351c8e190c918477f8efe505477a82e905620aa46018bed0c8a48f2a0ac77f053a504e01a823ea4df216c5f246078c0e49ba3bfcbeb054e2fb41568bf30efe0d1401b802f0052008417582af180600d4322941317fe136c88b85190241504e5f582ad17e60a845f7802f282600a47b28be91fc216645fd477f97d60a845f78237005e0a74a0982ad17e600a406c82a717da00d416b877ea82700a45f58fe117f60a845f782ad17e60abc60184b317fe0dfca08c59917d13f861578c03046e129c7f0540f83c64e2c1878bf2a73f09349cf540b97ea10149d9421d8a2a2ffc10d821d09fe50262ca8bfca7d712a432953ab8c6e4c8c60048478926127424c8bfb17ee2fe40458846a6ef077c0ae937727561c9478f8fb2a7574a3403b537783be018c9468003001200140a4875b1e4a3fac3ed85e307da2fdc3068c031f4f124c1588f329f2b01945f680810e4a205c5f8870b97e607549f1425b8e4a1f4439383790816105c2108bf317ee2fd45fe82ad07324ddc5f6820f0e16041412d82b9180612747d3425ba6ee2fb41bc8bf30e561dec392878f046e2f8c1c2827717d23e5412d816903aa0cc45f393ab04094dde15993eaa66f2fd45fb8399091e019c045928d046e12aca058c0310622fa499b806901f64ebc7ed8fdd056e2fac5f68bf30bd607549bb93a6a66f022ca058c0310622fa45fb8bf5096a2d3c21594090bc64cdaa04c48f251a5022a05c4ab17ee2fd425a823705724ebc215940b281b20c45f4540b846e12ac15c93af169e123c946940b0bc65026a048bbca817123c033928d0c8e2ecc5f68bf3010207541548f330e523ed4a04c15d0a0e2f92a03c41318013d6e15c8f5aa80b092c2128c00a8030e6424e85e307e61f6c396804327f62fa4a008beb1062500e9ca8beea803010c1cc849d0bc60fcc3ed872d1e5e019c294940117de039c03b8ebf1e3a0c445f9930727164e9c5f6540180864f8c9fdc0e502d201da7dfcfbf03c643c69c98bf29f7f1274155808121e23efc99bc5eb273d3efe04082ab093a019c9468fbea1e3019c94687450fb60d862f183f082e70ad416c82770cde42a41f484ab1bd22fe47e687d31e761f7c9fd8603266e2fb415590f110ce097c198836102e62fcc5f38c5f06294cde15a827709562fe47e687d31e764fec1479336a7f73ff41208bed041a4fde155825c9bd3178c6f4939f9fd62faa6f4c5e30bd637a4601448389060faa3c0c78318151cfe7da8bf4846f1e045fd823709222ffc9cf8bf70e7e140c5fe473f8f022fec11b849117fe07ac9c642378f022fec9fd8be927ee1e045fd928d046e4fec5f4873f17ca07d49fa473f8e7e2fac3c08bfb251a0ab481e53ff82be2ff29fdc73f17d6400c5a7824917e20e145f7528d81d203b49464237a73e2fdc3c08bfb046e2d3c8018be908224e829edc64717d908de9ed873f046e2faa9edd39f17ee1cfc5f593fb27b64ff65fa840527e54f6e9ed873f17d601940e78fb50e4a08e478f881700fe003c5f3814903da2f929fdd39f17ee1cfc5f593f9881e4fce1268c00a7db02040418bed0c8e2fe29cfc78117f6123c9f68be503da2f9c03f81cf0e7e2fac03281e717d203b40f98bf3055a3ccc79780d501a60fc47d185e3273d3f3e213841d18023f3c5fa53ed8f022fec9f98be927da4fde5f981f727eb16645ff53ed8f022fec9f98be9091e03b45d68b4f27da2ff439f8beb055a40f42f4842718014fce3c08bfb091e1cfc9f98beaa7db1e045fd848f0e7e2fac9f68be927e7400c0f281e9169e2f9c5f980e910c14fb63c0859d17f51e063c08b4f1f724fb4600873f27e3092c5f553ed8f0210945a747818e7e2fac3c08bf327d32fc41bc90628f034fa4600878117ca07d40f38bff27da2fa29f7c40b17ed4fb62cb842117f91e069f48c010f0210849ed47818e7e2fac17e81cf029a1cfc5f582fd039e035406987590c021e0c1248bef17e22f8c1c2828b17d22fb40728081041e302c3c085e31d26300a9f5c28b17c54fa639f93e7849a2faa9eec0eb01ce4a365f49003169d3bd69cb8bf29c6b1814120473f8e7e2f940698bf10622438239fc0d31dea0be49ee8b4f0e7e38d40ae8c0317d207940f582111f6238cc5ff928d0bc62fdc959849b27c93fd624e8c028e7f034c7d8873f180217fc6018ff50e7e30042ff8c030c0a2fdc24e8ef517ee178c0e782f9029a4f963ad87db07e11cfe5a780d3049e2fc45f790e106220c345f2873f27c70e145f453dd81823f9a9edcbfd1d7e05a40f38be89c6b38d40ae8ff597ca07cc5f981f5270d38d65f481e917e607ac9c3473f969e03945f981cf01a60334063873f18064f845f8821121c23fac9ee831306120be42f1860717ee1ad49ed8bff03e22f9c7198d591fea)) (q (ReplayFast.packedGroup 6 0x16349ca8bf6864f1cfc5f9885b17de0c9c1a88beb0b1a2fdc6f8873f17e600bc42d8bef064e00a411b811b02de00dc010861105f20ddc175860e8c2301fc08d8be503b2216c5f793dd0c211cfe42d873f17dd216e42d8c0302362f9403f858d17ee1dfc014802f046e0ae4a0a8e3f01b24ebc07f8103169e2fa45fd815d091e3c3a71fc85b1806046c5f281d900fe16345fb80630efe122c256874517f21f6c95d4df19fee505a39fc32727ba0d445f5811b17ca21842c68bf7005200bc11b848b091e03645fd80fd282d0c9e9ee885b18060d445f5811b17ca07642c68bf7020a08dc16282bf17e62fb417e8337064e1cfc0bd849b0a763d645ff485b86a22fac2c68bf72806216c2c68bf706a22fac2f5811b17ca0acc9e08bec90b716345fb835117d617ac08d8be510b64f742fb8df117dd216e2c68bf706a22faca01811b17ca0d445f5885b1be32fc466ec2fd06f22fca607cfcd17f1216e2c68c0f17ed17de2c68bf702362f940828029005e08dc06d928d01b22fec25284a117fe216c5fc4351806a17dc1a893dd214e2fba1a8c16f0bee337401a83510e7d33762c68bf7023600d424e8c030586091c174860f89b604822fbc0350bee0b049cb823e8bef046c0b79279006a17dc600860f251a4f745fd8bef0f2210941748323169e0e140728be88c1f2fcc2fb8c010bf217fc307858d17ee300c607c49d0e7f046c5f2807f03b21846082877f0f45183e2c68bf71806127408d8be503b201fc031877f020a00dc01a82f90c1e2fbc9ee823f260e3e8406b8bed1e2e0cdc0bd853b1d6d17de0b7858d17ee046c014802f046e186c30882c30bee122c24793e101b117de08d858d02de186c30882c3282a2f940ec807f00c61dfc3a086010bee3102308d27926fa184435781208b1b0ff42c6460982362f94014802f046e38fa2c6c11b17ca04146078bfb081210345a78ebf0b1a02e405b8f491e121cfa2c6c609181e2fec2068b4f0236102c6008be5005200bc11b858d17fe078466e80db01ce03645f782b527cd16366078bfb0c12163408d8be5005200bc11b8df117de38fe667810317e63f6c17e8bea9be3303c5fd840d276d303e304811b17ca00a401784b5251a41945ff850327122d3c75f8df10172074c0ef81d917d22fcc5f38f6517de4ed42028bf51f6a1cb43fa8e3f098211346078cc29c7f1a249de4df1a0ca2ffc281811b27122d3c75f928d17ca1dfc0828f4919ba38fc3008bf90e5637c47da93fd17d54e268328bff0a064e3a989d00327194196946811b17ca07842488cdd169e400ca084cdd82362f943bf810520ca3d2466e8e2ea0cb163417c811b1d7e103c60093e7006a090a304c58d05f2046c5f2877f020a00d406b848b095e12a4251824717fe2fe45fd8beb03c2020c94686091c5d3bc60ae8be88c132f947788b4f27f23afa2c6c11b17ca1dfc082858d091612bc25484a317fe2fe45fd81e101064a343d1458d82361824300872b08222d3c8328beb0b1a2fbc7238ebf081e4eca723d3dd1f6a502a39fc40908021cfa6f8c4931c8e300a2c6c035046e163415a8df0a0cb10445a786090c021cac124906517de02dc2c64411a00610342088be927422fea832c11b049a300420784050e7f3afc39f460982362f948328bf3262602e40e9858d17d22fbc8018b4f1c9e0b043045313a0ca2fcc08d8be5020a00a401781491de22d3c75f815d081e2fa46008f6527bd419608d8be5020a2632778d00308224ffc5f4458d82362f94031877f020a419415c82b5056e0acc6018beb17e62fb40ef80811de23ccc9468bfb0812102c60085e718161e0c2068759169e3afc2c647578eae302a832c11b17ca1dfc0828029005e08dc06c93af01b603fc5a78be902ba074c0a48f2319bb18040018cdc8c13046c5f2803503c207645ff8be70a1e047430482409be3211c601860d0481183e15a85f7806a4f6221dc7a306a30be412143278ed21f04193411b8876046c60182c317d6008406182b917de09249ea411b8c1e10ec08b8be700fe046c08c877f1be22fbc15a8beb20ca0d447ff8b4f049a300498985f717ed4c4e5f58065093a3e8475dc0e528190d46832843b1be22fbc15a8beb00ca045c5f382b717e60acc5f6833702320d44307807f0efe504c7d08ebb17ee17ac7ff8b4f00ea275275dc43b1be22fbc08b82b717e6046475d9386a0cb045c5f3843b1be22fbc15b8bf305662fb419b82b517d6083c3bf8f3b04c137c68328beb1be22d3c01a81190236093c6008bf10622090c30193129be310ec0618df0a0cb09249ca824b169e501c5fb460f8876035c08b8be7005200bc0e881db17d22fcc8018f65058241945a7443b805e10ec9c48bf30c1e2faca0e8c0127162fdc20993e9a7d22d3a9c5d38917e6183c5f5938b27e6300a9c5c02f0c1e2fac21d941d1802046c08c90350d0110ee21d938917e6183c5f5928d282a2fec60184a3283510ee9c48bf308762fc4431c30f271510ee245938917e6183c5f58065022e2f9c03f877f0e8a1f944318c03087612a4a0dcbf727e74e547d5d39317dd10ee08b8be700fe1dfc245860f17d601943a287e510c62fe4601848b00fe1dfc03287450fca3ccc797843b0a7a2ffc2578fab17ed10ee245843b073e0e6c5fb8bf5080e10149f98b4e90c7122c25884b3095a2fdc5ff886317f1) (q (ReplayFast.packedGroup 6 0x4e4c5f981e31ea50aee600825b180617ac9f742958bc63faa002c0050bc60aea002c2b5169e001403693e6800b009c15a8b4f002208dc002824d17d62fc47ed8f6f04220c4c78e848b06120a547168bf50b7e2fdc5de85f727c516fe5f98c03095e4e1a208ceeb0481001601382370572036400282bb856a4e7c5a74005846e009c0a58bfb056a2d3c2568bf909622fdc7e687db0e5a12cc5ff928d05762fac3058005279e01dc5f28bf1070a3bc2002c2b5169e0044002804317ea3dbc1088e2d05f20c6493742bb856a09345a742b588220aec15a8bee857710442df8c030c1e30040138069046e0aec5fd84a70efd0aee20885bf1806183c600802700d208dc4b882c305760362208c7810bc610445fb85bf1806183c600802720062fa40348011018603ec07e8bef17f6123c3d68beb0c162fc402790e104220c249df803b0c0e38b41cb83b117ea0fcc5fc8f2f262d1eb63078c01018a030c013941c8f03183c60080270f022fac3d680c3018a50724b8cbeb0c1e38723d6c60f18021e045f593c5056b16fc601860f1802009c8018be900d208dc0a582b917f60ad406c47a380a23a5a3c0c5bf18060b0c7d8477f81b20b0c9f845bf8c1e30040138069002216fc2f385e517d62fdc2068bfb251a124c342804f042200ec1cb83a307562fd47c18bf88b7f10445fb85bf17d64e547dc475b97de184615993d68b7f16fc0d2841117ee12743088bfb08322fd41cc83f30fb6019c8018be91ffa2fb415590d5277e1d149ee8feb17dd16fe208860f180219bc01380690022184c0278211007616fc856475785b209dc9fb4611a6262ff42088bf70c1e30043d68bef0d0a4a348018be9083a2fd428a85991e5e2ffc3f993370c211cfe9e88bf88c2331145fc46098c12063a307c42527222fea28ac48f1f790aee8018be9056b12cc9fa421d843a38d20a6c237095e053415a843b12e105362818bef0a2e14545f28ebf1c8e1c9478f814c84874a3416082bb05862fcc5f68c0303be02047d3414d8486090417c82c1029a077c5f94609866230f22fbc15d274510ee21d90d68b1b3be45ff443b81fe2fa40818bfb061b2fc417c8311061a2f949bb8bf286a3127415293dd06a22fb4040843b1e3a43545f9831117ca3afc0ef8c3086a33ff421d4327820616f406b84a105b230ac147865286170554280850d0615096e19380fd169e096c5f78c01094e393c06185ff0d010c9e12d8bef1802129c11b831d17d60924a028b4e863b0b0c2ff897084b7300418e85ff17d610945a78421082e2ff45fa804317e20e145f480e504b64fea18ec4a71d250a569ee8ebb17dd053e0eb8f968297040c7ad411b969e046c0a58bef00de2fdc24a8bf917e2033c05f848b05b20a541c38469098d046e0a7823702360ae47fc414f8116009c5fc8c01092a4fba0a5c06d1c9d046e5a78bef04922fac0a58bf3063a0be45f48b4f023602e424582370b26053c5f38fb30eb21f0472f8bed0c8a250c1848bf0863b2d3c08d90e082972fa45a7824917d6046c0a5814fa1662fe424a8bf70c1a1454120414b846e046c7198be702960cc49cb8376829702e469a853b1f5a052a08dc2c31c9d00462c68bf7064e2f9c008849b092a2ffc8598bf880230c9c5f3811b17ca1dfc0828029005e08dc0088bff029e17dc60193ed0966036418e8bfb060e404407e8be917de2d3c0ae9086863b17dc601835117d600445ff8029005e0c745f49003250e506218ec14f0bee300c9f6801117fe0c741a88beb0b1a2fdc08d8be500c61dfc08281d3175a38bc7998b4f02be3cbc30745f780222ffc0a7831d064e2f9c2c68bf702362f9401080290bee2fbc8088bfb0c122fa45d68eb9169d18260a7801117fe17dc5f7811b17ca0d445f5831d0efe16345fb85eb207a1cfa2fbc58d17ee0d4421dd39517d5053e1a88beb0b1a2fdc08d8be50efe053c21d8c030bd640f45f982b72805053e06b835117d600445ff858d17ee046c5f2810501664a349ee8bfb17de182415c82b3029e300c5f687590bd61e0221dc35117d6046c5f2877f020a0b1415f8bf317da077c17e8fee86a30d4421d82bb17da02043bf82b517de4f7408d8be505822fcc0ef93c288770d4415d8bed01021dfc15a8bef27ba046c5f282c117e6077c082803508750d462c68bf702362f940828035247a178c1f887d70c0208fc17c898d1de90c76014802f046e036c94680d9094a2fea008c03500222fac1a882c127b200445f583510582046c5f281e10b1a2fdc1938be7023e04743bf8105006a4acc3ad87db0bee1e8c040808300262fb45fc83f30bc6091c324831d0d6917de01a85f686a300445f5803506a218449ee8bef056a17de2fb85e3048118465f9810502362f941a881e10efe1e8c9f693c686a300445f582f9023616342c1832717ce047c01a906d0485004608d8be500220bf466e8bf280230d445f7858d17ee184460185eb0eae046c5f281e10efe04142fb80110f4533761a88faa8eaf046c5f2810505660adc5f68bf305fa1d5c959461186a22fbc08d8be503c21dfc08282b9282a4fb43d1861105fa216e5f4873f86fe2fca308c35117de0ae4a0a811b17ca07843bf81051c5e1e8c66e930a86a3046c5f281e10b1a2fdc031877f020a4f741248b4f20062fa41a88c0327da38bc3a2815f0fb6183e7e78bfc86a3) (ReplayFast.packedGroup 6 0x8745f582950102020c5f68bf90432000c9678bf480070a54007800305f205cc5f281df000a036c15a8b4f02922fbc07f8be902ba3fcc03b4149852a01fc5f3808317f202045f6800f05f205cc5f281df000a0ad45a78011046e0aec1838be902ba05247c6875903321f0430442bb85761f4400280c3056a2d3c1278c011ffa345418742bb856a2d3c00280c50fde093c6008ffd17e217fc2fc86d30612300c35a92c70aa61134925429585f205cc5f281df000a036c06182b5169e018440b8f330eea3cbc792830b052a0aec5f78bf5049e300468a8fb1061f2fdc2f18514861705cc5f281df000a036c15a8b4f00c2004411b8bfb060e040c5f48bef1ab22f545f393ad1e890aee00280bf017a00445f88309062608447164295800a0ad45a780ff0575087617c817317ca2fcc0ef800501b60ad45a78061043a09341248c0117de096e12d88171e461c9472e425b800a05cc5f280db056a2d3c040800f17da052485f860117ea090e3958fb4843b05cc5f28005056a2d3c0ae8be901fe418a0b9c00501b60ad45a78061002208dc0b980ff17d208743e8830b04864eec0b485f717e22ff45f5830f0a162fcc5fb81d5055a434a121c25b17d6090c185821d000a05cc07f8be901b60ad45a7806117e20c3c5f981d5055a205c0408bed052a3cf2185c005277205ca14ac25b17d6090c17c821d0f7200140b980ff17d20cc41b48bf303aa4ab212dd39b048705cc00282b5169e096c5f5843b0da2090a12dc00502e603fc5f4825b17ee040c5fd850b2741096e10e87d1000a05cc07f8be902062fec06d82b5169e00442478fa3257a300c5fc864717da0a9c39d81d70b19090e10e87d1000a05cc06182b5169e10ec2f18c590a262fdc9dc83f0843b00140b982b5169e08745f5843b0da2090c5fe85011dd61e4410e93a48487001415a8b4f02e608745f5843b0da21c9407f8be901b602fc05e801102d23ed45fa8f6f04220c64716421d8e4a00140b980ff17d2040c5fd80db056a2d3c1268c0117e208745fe81691f6a2fd485f8bed080a0a9c5fb848f0e76218c385421d802208dc370830b0baa16f49d5417397de0874008823727360552002c00502e608765f582b5282d05ce15a8b4f000a05cc108829517f603240368011049e30045f8831117ee090c12d860304390c4615a8b4f0c0a1dfc0a68bfe84872fd415a8b4f000a2fc41278c0102e60b0c601829517f6124c03083e9073210ac18e90d506222f9484e8242863b0ad45a78061002208dc2f185f907da0c2c797824317c90a560b982c31806001415a8b4f049e30045f8840b0842105c5fb8bfd17ea50041a8425b80da00445f8821121aa0c4c10ec2ef1c5905ce036800527ba0ad45a78061046e05cc5fd8f2917f2020c10e8bf7092a0e7c127825b17e2300c7d88f1d21c20c4415285e317e62f940ef8f30843b05cc5fd806d046e128c06c8027081630020b9c005056a2d3c9d98005043a2fdc2478fb10bc617fc60182a50d1220bc33d400597de00146008173052a2fac3028fea852b0c745fd8bef02e601bc11b83f3052a124c2468c0317f20ae404580d8852b122c1f9875b17da0a9c04082b5169e2fc418e8bfb251a2fbc0b9806f052a018411b8f331e9a302c17c832718060ae406c88a506f2463a193cbef052a1d6c5f682a7063a2fec94682b5169e018424580811e663d3460587431f52083c19382b704c20d7c5f9448b97e22fbc1bc870a87e71d6c5f6820f054e0ad45a78bf1063a2fec9468bef02e6018406b848b095e12c45ff8c03064e503c0f08be4864f02043a18fa90ead0c765f780051802102c0b9c295000a30045fb817304b6300c20b8bf507320ad45a7841717ea010c2108bfd093a0fcc3ed872d0b7d05ce0b98bf7052a08dc5fd832717f20c745f680891fba3f6c5f5806b17ca0ad45a7860f10ce0ab4878460f83a6077c42d431d97ee0a5415a8b4f17f60c9c5fc8fcd0fb21e0c18e8beb054e302c307886705f21f0c5f2431d84ae0c9c0b98005180208dc854831d0ca50c9e5fd8173046e022c7ed8beb17ee0a541938c03057203640358be527b6183e24782b5169e4a340308bf106f22fcc38582fd274e3d346054327891e0ad45a7928d052a01840088237055e2fc41c2837917d22fcc0ea861117da3e549d38f2f1e9a0fcc42e800905f24eec03b417397ee3f5c2458295000a0ad45a7817317d620c45f480e50c1e2fec39f8c03096612b41938bff17f23cbc0418f8921e11cfe15a8b4f055e2fc4145837917da1c2c7df88670e7d183e15a8b4f10622fa4072848b01ae03440658061046e096c7fc84a11fc2300c5ff8bf903ae020c7998f2f1f5d0c9e15a8b4f04b612b46078bfa82e700146008feb0bfe300c0b9832717f505ce0028c01056a2d3c0b98bff1f7e2fb4983883105770c345f44295852a2fac0028c01056a2d3c15d8da305b2300c14e82b7056617ac5fb840517ea010c0028c01056a2d3c205840f17f62ff494684931f2a16fe9fd940c85770a545f5800518020ad45a78061046e0b5415d8bfb251a16fc5fb806f080a2fd4021860f17da0a9c107877f17fe12bc06c808701162f9c5fc8517091a0e6c8508be48eff103ca04460f80de08dc1fd8fdc8b7f001414a8beb05762fec13b848f1bd216fc1458bec8b7f2ffc94682b5169e018404082a7041e)))) (q (q (ReplayFast.packedGroup 6 0x1b6a7facf1f24a53fce256844a96bf057c5af4fef959e19745734feb8cae19645654fe18cfe30aa7edc66f0c953f5e33887809fa3327466fd2a119bd3f3e35884109f9b14ac5634fc78a5a2c824eec58302861c6a156c9dd0cae277a154c2ad055236827e0cab110ae2c720c7c18f0ab53efe1af8eda9c9f19747274bf383a22fca6b8c5631ae12dde2208b769f7b195c9974d058c5a34127dcc493258d3e2e1248f8a9f6b12548294fb3889e4f3276ec2911db93ebe06e930e994f1284653415b82b64b0a7d6c19b257136f62998dbc921706f44854971836625c259bc663166d065e0f681969f5703dc9ab4c158daa30527d4c4d7233921660838858979b019c5e64fa38956496a7cbc4d724513e562b691829f2319848664f8d80c642827c4c65d23c52e660ad8b989a7f15ac69f4f838aee466a7b1c56320413d6e04c91088963192c32884b121cd3d4e0798c4e9e9f03cc8494ee180b23b827a2c1d9263d3c061498f009e4709e49904f218d56432a122c2c104893b062b583bd0a564cf229fc5311d823ba2229c85f22be2024229853e9e3b167c29f8f0f896a10d461449918ad62642786c6cd0a6a1b8a77ac7a906011b2636492a49de319b41a3913d05d53bb62c392889dd70b0c87048c98286149a319c63311913afe7e087409d7719bc88247818cb21e0275bc6a306013a0694a911a9a031aec6804e778ace05c48e34e5f9dda1b6a2a0c4cb1fa2150409191f49cbb19c47f14e4f8ade4572304c6bb0c1139261fe86d1099e147236cc1290db1391e35b90fe9c7f16ac8f34e3586ae196c3da4d89825205aa140c65b050133ee67d8bb69a173624685815d178d38ce78a81549c3b075c0ea87229be348a422380d902ff16440bf4de986ae023c2b98e7705111e4616787909bc715e40c291a69b074cd435a4d598cc24d926a7c4452682137c0a0805b00a624da69ac6510c96345615f8680912322443474d138ce20fca66ec5b522dd31fe291810f242d3166983824505820d22208c323064a0b042084c519aba33840ae8b9e987b368419b8daa981f161c7744c038ada27fa600c35f14d9211616d884497ff135c6aa4bfd907620a641491e697f7310c9714bf7891e13025fac047078a4c2404947bb8b521a6c602864c8f5b0c1c35792f68e2314c46ab45f580ce1eb22a7c2c503ee2fdc0e4854f06ee061469a454f8a9e2fd45fb81c906d2317c5d986d30f760b7435a454f858a07dc5fb81c90e223d642a7818506ee2ecc2fa92468e2301bc03682c509662ecc368871097f3123c5d64bf78af234d25fac1f7198e021c0e485791eb12fce0b1927097e31344222934109f10aee2db8307126e015414882ba97a717fc97a49219e1a24840a98f2092f30d5c1aa8a6c832b1aec4bc418f831e06540f8855497a32f4c2288bd097df22dc6894bed827204cc85c4beb81e602ba229c44f08a6379a5f4c1090e912f9e24b8e4897cb072402981c697ab016402a81ca9783045489a4b4f8cce25524f2c2dd24ca45da4edd33f204d2636088819092e304440f28190921703cc45dc0530155219e26f84dd1d15218e6e086b490bb186430a866f0c36378a42dc5872035211e5808661151520c62d0910f0a7d20be2b085871f8e15023f2c66520b11f6601c8275057e42ba3e1c52b18fd1ee62e283068f5b4bbc24e87188f2318ac32d8671218643623c1c35519111e0625e868e8eff18bc81b8f9104a51dae1de909a8eb716f401280230c3208fc98380d71d6d1d6637b84888eaf0b746e2822702a600ea39fc2dd23b91cd634e85711a011c2e36f816b0ebe2152370c5730cb21ed2307ce0b1bba0cdc6a5460d87fa3a02304c57102523402301ca97097a29e22fbc52b13c916fe04584ab1e9d163657f865d1649154e32c865715f513ce0f2933889170b94934446393b614ac4f0443b967231421f9c6570c3a16ac347890b0b950d465e08d82864f133c279431d86ae1984231431986ae1984047857322990c4e33790ba8623198c1398907166d0c3e922835f02de353c885430d804204cc8d3430b8cce09ac3284307888a38e215dc0a901ee3b1a15ac56d26dd0a8605f919502024b3c24242958ad2465a12dc6f70dea11fc24380f70151090633688ba846f1ac43548320843b12440f1881684330b147b1417382224b120a6c49101c6114429e81770ed63c6c3f28735086e002404941498dee073208dc681095a1942008c43f001f1994615400588e63f4a001c003000a2fac15082ad21e22fba002c00f17d2000c00280bd056a2d3c11b93b117e60a8c9e98bef17f60c347b7400f800a03fc5f7800305462fcc15080108007003c001811b17ee001406280c3017a08dc081884717f6300c0a48beb283a30042fe8e92801f000c0078beb056a50620a4c11b17ee0ad45a7849109262ffc601860d0299046e0b98be5000a0ad4247849d09362fec1838c0302362ffa007c211000a030c15a8b4f0482003c5f7824f180234542ff8ff517ed003e00280c3046e040c4238bfb1806123c3068bf68007000c0078011a7622faa007c003056a4fa2001c17317ca001406d82b5169e01845f981df001e2fbc07f8be902ba000c5f582fd049a096c6004003801e2fbc0018f6e801f000c15a8b4f0492003c1088bea801f001406182b5169e092411f8bea80072fcc00280bf0022) (q (ReplayFast.packedGroup 6 0x160c8858dd506b6465c44941ff819e02fc036806903fe37cc1f78c1d07010fbe035806d00d2314467d934505fa2de20ffc06b00da01a46288233047208d46be852903320344066805f0c36106c2108bb9177e0e641f7848f0fa63cbc3988097122e080c0ff85991e66341c44285930e4637541ad919710fd245e5b3806b00d233545c78c2500ea01cc0dc8f8d1a592406036806b19de1664675454180de01b40358069175633c40ae8d9289fb46545d385291b8e13f4178806f00d61c4442688530ff2200c38e89011212150448684d70a4e1b4491389171aaa24147eb891e8a8315a42c3854092031c4442a881510a61c7442687f90f621afc830830f11ce31d47358ebb024624a42b088cd1d864be410189012066411a480c06f00da01ac0348900925339ac35f806f00da01ac034896112ee15a47b682390cee3b0c101890199de37245d68ba891cf1c4442587a510a620943c6884d0ff21afc2c389610ad2236449882df11ce25dc11c8627120213a435086a523ce1bf4180490180da01ac129815902c63342473c06f00da1b4430c8e710cde0d6c4bf928f069209ac47348d980de01b442b835f12ee1b44738430fa0c201bc03584d7182237dc699852702de1b4418789390c4e11144948fd7127d0c3e16d885706be0c3c19f8e6d11e6095c3dfc66f0e33199c32642f1819e0334037806d00d601a4491896d05e2161c4c284d71822149c1bb89450da20d7c4cd82391abe338c0ae8ba085e3248c3638c7502460bc438c898520661fdc73488010e0646a41ad835f02de0d2c4a247199246033c066806f00da01ac26b8c110a4e0ddc4a286d106be266c11c8dbe89fb46545d385291b8e034406780cd00de01a402f85830b2613f463683770f7e2214491896d128a15a416d835f0d8e3b6c944871b10de21c443a81470ff21ea440a835d0b42080c0ae8bcb091e1c641d047bf8d7e1c4473587bf10aa242448088150ad23db47618e150caa4aa4644835311b138560358069070e247c34491de98db0b7c0c29215069e465c3208b7b86fa1bea1aec2db046a0d7418047bf9cc6215440a884d0ff21b0c02f8dd5221639ac1ad836306ca465c496887f0ad23db476192f904064cac3a087db0f7e0d9e1b383a1a57e471c1d084e686cf01bc036806b00d20bd4636836716f5371e456889b111e15a4731884d0ff231ac09182f109d24044264889f19da160c6ea910b241e224a676c06f00d6149c60886d11126215c4534c6b9cc62134401806f00d6071c0b78f63113e406426b889310ae3754453858320d92e9e03580690d3e160c63586d1174e0d44456889b114e425c70a4ba78d3e31ac36886bd0b0601bc0368069249622b444d888f114e405c2b49097221639ac1b1867706ca33b46e38ba7229a3b0a925d2010a6214b44b651958652465291ecbdb115948a60a092d4a4473c8494f9246a40301ac03482f516d92de61268b78a337466c45348c78ee206c2451c8c7114547d63108d30a3c7160c7744d0f8aea343a8efc2f516c9337e035806919bd477667a81a316a5471e24783eaa36f14ec225519d914e04a44b4519b80de01ac34f8d7b0b063aea68dc13d222133b6037806d00d6346c676519387ce464a784c0b300ed3b067848f449cb719747604e1580de01b472d8e14a32f0b7c9064dcd80de01b40358f211b99228609e88a12661465694f806b00da460e7909246977301ac0348bb8a2ef048c82e515da68e335a8a6c0e90025346e2f58d1aa28f1f943578d549d7701bc036906f2276186c75d461d8b5618742e551438412488a89ec35306aa282289ac6b10d5a1acc30a91df26f9267602e81f88443192c32882bf04411b8e1ec93728a7318d41ee85390dc61bd437b899ca22315f427d46ab8d521aac29c8882987f30fc090510188a220fa703c6850d1a381a618c0872201120e2c38b26802730c40098482a21f1544245454d8a9a12ac925448b89160d247774e75810e39d4606898ca2134f947a450ff8daa148c6bd86b31e6141fe35c86bb16353cc68e8927a9a3f019c24e8f30981b1ad41d8c4df09ba00ea184c3b124c90136981804d0612013c74b80c31f6202f41088069240200ec2de923097df18ac3168b0c916f22dc5f78d1f18190136981804f1d2e030c7d882dd1da648040264d1f88ae347a026d303009e3a5c0618fb10da602f410885bd0099367e83f87d29b27367c6c985eb1ad543c62c190e4a03718d480d50e98b6e439e7f08d34854f0c2c2568d2084bb083c153825ca1af199c2e282690c9932de65b8bb6a1a709ac81250cd8ad615b45174f778d6e3dda865c18d09be048264fc08921d107be0f78343193d430e76391b71aa9366e8618d9b0b2a395a026c069009a4d0a861c5971cad42fe26b8520a15b38a49658db8a153451c2b8856f1461390e2e184490ca5374e7218dd2a14f0d5c5314e5589264442701ce550d0e380a852c0cb088e15642ad8cc70d5e194a850c081053e3cca7efcfb51fbe4af262fc56f077a450c3b54c3f98be30fc7a084f4a13b1214852847ea127424c58386611521424e32f865d14f1421e2568ccaa0cb111400750638d8a161c381476f840214b43b750598d72195c96950538f62200c19d86a51ce540f60f88192a04312f434a501b87b22cda808c52b20b93fe6173803b0b8a25327fbc6c10c4e) (ReplayFast.packedGroup 6 0xae0368069171601ac5b9806f1726007401582fd04722e441f8837d06f21f6c37d8cf5171a41c42ed8b51053208ba124c88f04724422067c06f00da01ac034859901da31d45ec8b83175221e4447848f03a6041c11a8e2e80bf01d4016830f00de01ac34f887f005200740a0836505ee14a4020838701d2017c2cc81630b3622b4443889b111e01dc0fe8e630e4a21343e88f1f0ff249341d08d1c80bf00b4187887f005200740a0836505ee01d41c380bf019a082c036805f0e8635a202fc02d061e01ac43f869f005200740a0836505ee01d41c380e90a5202fc066820b20c2033c12682490e3e017c0ac836719a5017e126804100be22b443c88871136223c80b80770dbe049c11986310e4a213438488a310360eec2d685ce8e8701bc036806b19a235840f0810702b23d242c2c6011ab50e1e05f80cd0416418434f806d070e1d0c2c28d688e87033c05f824d04921c7c21083671ae51c7e8378cdf202d1616037806d00d635946688d61084207840838159093644246b5862711590e1e020869f0a524184037806b00da03940b188ad110e223c03b856d03fa1b0c39287291d861f4478f924d070e24046738415093601e46724387911e21e4037806b00be405c11a906f1e66108424d8d1880eb00b4187806b0d3e21fc014801d02820d9417b80bf019a082c0368069070e16142d2807504921b4480b8c750e3e1664638471f819e02fc1b38c8a8b4b32ac6438599195116165b08b6f0b322daa1c3c0cf017e01b4034842116c60d9e60e838680eb01bc035852709ae230c264869f005200740a08529017e03341059061049a0d9c20d85a518ea01d4039871f110a234c4918985040208d411985851926319c64883990dc91c7e26b88c309921b7c42687f909d2161c4b045a5915a47ec44d4367849a01bc0368c9d0e3e1854821436580de01ac82f430f805a00a400e9229061e0344066859309ae160c01680bf00da01ac014801d0416050416f8ba70a52141435a836511a622b44b6892322e2080409486c7202a36621b2c029003a050492783310b06017c2d2888710fa22f445a85690d86398c8858e6b1d863db4426835b06ca0d8c24980ed0ff21d0c3a287c10fb60d9a2d2c029003a050492785830ada1694100853f0c36189c3168d81233a16d445145a58b0600a444786c72216355c761835b10aa12d48648cd7102a43bc83d85a507261bd484088ab21ca225a2d2c63f070d0c3e0668583005a033c1bb830f105e00a4016801d028202fc066820b174e0e1c294930d16ce19ac2d2482f8b06033401680bf00da01a41058ba70a520fbc2d2866b04023dd429f466b9126375444745a58ada22b44a28923040213f6363835f1b310fbe46988b51baa22e2187c0cf019a02fc37a866705b2082c1c941ff86aa39da016c1ff061e00b40fd80d1019a0fbc2c18593030a453c484866b12450fbe608906107de24244918cbd12190fbe036806b0652460a016c30f03fe07ec36384fd005a25b42b4852d07de30444c28587099636648e7882e87df1b1c06880cd0b06164c6cc835b232d00b60ff81fb061e13f47448531109621547348815005a1b1c0fd80d1019a01b4035805f0b06164c7b685a10e0616947358185110215ac1ad836306ca31cc4a58e550cca2da4475402d83fe07ec18784fd0a623a2442a8815119a21343fc80d1019e01bc036806b182225842b488f30a4e1b444bb8239005a0e243408dd712fd00b6016801d0df64b2433183ee91e7007426486b309d2048c9278389184e1bec331934689fb1b1c456889b1eda160c2c38c11113d0c3e0ff81fb061e13f444d866b0b06161c479888f113e135c676466b8d7e3db227ec30f00da01ac298866b125a13f48858dd506b64a4c48444fd8cd60c3c29881ff03f61c4442a8815119a258442687b1125a160c47989091a6613f416d835f02de1bc419d466b861e14c40ff81fb00de01ac00e802b0ad219ac35f87111eda21542c18587102a169c479890d09ae34cc293827d0d5a0bdc1c486fb20564a9a479c58310ff0ca46e6481382464b52335c569061e07fc0fd86c31eda13f6187853103fe07ec7318855102a169c248884b0f4a214c412878d0b061b0c037806b0b0e13f41af83630dfa24c443f84d70a4e1b4449c82390c4e479c7c982530d4616c42d980ef00e64a5a27ec5870b06033c06682f906ee0c3c29881ff00de01b40348e6d0cde13f44988d3320c209f489d8939047234346518ba089fb0c3c29885871cc6212c3d28583019e033417c83770d8607fc03482db060613f465b827d20c234cc46c44fd861e14c4731884b0f4a1b0c9528e6d0cde07fc2c183890df619546a6835300de01b4016801d20c244ec479866b26fe0fbe31b9192861f07fc0fd806f00d622b44b689450a5a15a4187832912461b1c1af8d990b06161c4c284d70a4e1b444d1899b070308e431290aa861f07fc036806b061e488c491430f928a033c06680bf00da01ac03482f906be0ddc6d58bb7049240b447541ffa32a033c0668ba70a5213f40ff8923111e24245b385690d7e1c44091884d10261b743fc890d221a135c1db830f06b60ddc8dc910a861f1afc2b480cf017e0e3416c891f045218bc4888e5b218624120ffc4fd232a2e9c29481ff115a226c7318c6b109a214c09187b10ff21c74808889f061e))) (q (ReplayFast.packedGroup 6 0xec446843d78af60f5c5f84b9397260b745c0932497272e4c317936d15ce291c58c8a8f0d7e14ac3c18d5725aa1984426885502462c143fc881509d2404488684c9164a0edc8614b93804e0b7497e92d5264a088c2de8b9191e645ba5c7c4d911cd2e2e088814097070d6c3dd4b818b7a39025bfc44906152de67f1843f201d2dbe2988b6b840226425b3c2011b0d2d6e442889e8db314bc36c45a58afe16922e4c2df044e358c0c085c896b30d541af92850b0e05c4829886e96af135c97b4b51844e00ea4f2c35722c50c4e265831293470d4c8b1499b8892192a4c2c0a70afe07224bbc35f1cd21ebc76d858312ee31a24bfc587209525de0b78e4492db4c1c4b4c66f25e11eb63d88f5f067205bc12b87ac92c316f471b43ef8afe0fba4adc67d0cfe03624a9c56d1eed252e26788e6928b13e426a84d3044e088c01d493f8a7a3f7a49cc939127e11442278c46927f383422b8c48805b00b45ad844f08ae2d6249ccc4b1c361154707493182ba074c0218d1082f3313401f80dd02f106467ae8190925b03d405749298cde479a491c6211bb5007600e8c9e92430074618491f803a43fa48bc01d1ce9244600e8c0c876300741d8490d803a3cc2484c01d1ff1241e00e8ee0920b007485244b1803a12c2481c01d1be1240600e8ef0862300741884867803a219a2dfc01d0b7d1d5e00e875691e700745e048eb803a42e2473c01d2421236600e8bec91a700744904863803a218a468c01d13c9232e00e8f289187007471648bd803a4b3a0a5c01d0295086600e8218917300749b548b5803a490a456c01d26d116ee00e85ba9157007465a48a7803a445a451c01d25bd227e00e9198913700747724897803a4a1a449c01d24cd223e00e8f96911b00745c0488b803a4952443c01d24811cfe00e873e910b00746794881803a48ba43fc01d1b810b9e00e82e690fb007489b42eb803a0baa43cc01d2321211600e89068ba300742e8482f803a3f723e0c01d1ea11e7600e8e3a8e8700747b2471f803a31ba388c01d198d1c2600e8cce8d3f007474540d9803a036201dc01d007519ae00e8e608c2f007473245c980ea3482003c0070ab1169600e80a71bf241543f18f270395166e47a869d1911152633689548a8315bc1de8e5b0d361a74446909a89df393c87b43ef814e1f8c0e58435230d0e1e2de928286cf15fc4b5436584ae1932189c8450b924232187c1191e050bf6135917306150bc61398348816302c4481805309f10a66957921484cf06ec1a292f6849312cc81441bb8cca1114183864f0b7a2eca093cd5521da1abc2bb8445060e4c6c2ac40d1897a0ef41f940cf803a0ec496d803a819b01d435a40bf9a5e01d600e879c80db089c036406f84ae0c4a036c01d21d6316c13383b080d7007409c923a80d3007433390d304d60c2c32786b116aa052a016cbd116ad0076646801c8057160c84240298dee0e5200ec02b019a02fc037806b00d200a400e802d115a01b44c285750aee15e44b680ab12b6082c0a088d30a5a2db410081290006324c6c0808f0842106c64b909f192101b68ca802d12461b1c456802b0abe0344066853b0b0e164c34f83650a5214cc036807503f606dc0df8d9905ee0d7c639894480eb00b4456858701a2033429d85930d3e14cc036919500d601a41788d0680db033405f8029003a082c0a08c74805b4654015855f00520074016806d00ea14c4388910b109a21541ad87f9102a168477481fb019e15d42bc814107de31d42a490c8819f07ec29880d1019a164c63a80cf09de4802067c123005200740a081bb2192033c80889091baa24b2067c90d1baa24c203ac0d1019a01d444f85930d3e14a4299866b197a226a03ac6bf0abe15d42bb889b112e425c8288ec280db00b435f86b7005601bc03585830b0e01d4036889f0d3e15d42bb84d70af214a444d88970a4e221c76886d1109a229c6ac86271116393c83e40758b0e160c8ca802b019a02fc10581b70af231cc486893120c22362036d19500561c4442a8815109a1fe429885830abe1bdc05f806f00d600a400e869f0a6601d42bb84d70af202ac29381410da2049c0368909116a0a64067890480db189c38888530f1a08e41288253058e37f4388884b0f4a14c40368e6d0cde150417f842102b21692093c01d017e02ac4b4895311960804067c1290b4e234400140758b061a7c29990610a62161c03a402da32a00ac014801d005a160c2c3869f20c20d94294853305ee05042bc81bf113e01d6473890c805b1afc015855f0dee00b403a839106b6442c91e85290c4e466a03ac0cd017e07ec1058f6d0afa226a016c5310e22442c42a835b102a37841c8402b805600b429992610c2e18da02fc3571eed00b6015853301a202fc0378069085e10c41eb84c6805700b406680bf00de01ac0348029003a0c3c34f906104160504294887f06ca0bdc03a805f019e00ac14c82fd115a221c44d86c31cc6049c429878d06ce186c210825317ae2dfc124856d1d8509260eb849b04910d9e036806920de405c453862717550bf6036806b00d208040ab8b7516fe08e4210906f11950a6645a8201111d00ae830869f00de01a45cd8b93172e41ac24d8421005641bc9138b9c819f00a400e814100de01b40358069019e2e6c5c98b73171612448358107049200ac45a81291211) (q (ReplayFast.packedGroup 6 0x27e42968b1e9f8f3f1c4fd4865888e2192828ca3706ae29fa825c3bd1641385670a92851621361e0be904694ef1bdc1c581c882bb2f146c3815d1a1129ce53b865b0cb2195c5394a7794ee2a3c3308b0494ef197432f8a76a08f0db48645043a02a2702817c655023540b632d865f166540ae35686b3201d3dc635686b31ee1405e1ab83531355405632d865f13e5403e290840f0a4d3fe628083249fbb199408d4ca38446089c6514fd186a640bc9224a1b939e080450d4fc38dce3e324bcd13d12f228927d4c2231f190eb617983ac87ff0ffc89a4f9786ae023c91f494b827e252a7cac0d301aa32ca63bcfd102c6057463b4f8d8b7a2e3a3ccd1dd16c5185627f8614841f083c3cc4b8fa22a2e3c01d4f75999634d2660c107212132fe6618cc1197d2e169508b849edf347472349e58ae62792778d30717a642ea13dcffb04f52f8e15b8be29c3321fc77841619b6a058467045e99ede179c2f48e189edf36bc2f28dba9ecb42f4798411b823619327aac2bf04e93d4608d8f318c9a193c0458074871f3dbc77b838e9e5300dc01281409e4f37243da4f238186034c1054f1d86aa26d272ccfc304153816020803f000522961948ffb114935866b08e591c0a1a247294f118d620ed2778cb9105ed3b962b8856314853b868e086949d8739a490242e382aa3c2c1714ebb8202131a751c2f71d17016474a4e299c3236ec2f48e2897fb2ff43c04e89a2b21b6a73bc9ff0ae629ba2b2ce770ae615945004e7793fa159c53848eb91d62c3c2b38a349ceb0b945bb82e69ccb15a452a4e618a562ab272dc35f220539560c6834e86271fe41894e4f897a19643c0899121ca1a5497c82a503ae3c421f7d05d211a048c1f74d0d8c623432724c57524c139162b58ac6933b0d3c5aa898c87ab0f544ce48a182c609521eac8a1208a0f544434e3b87960f6c1118ca29c5b3bdc9838cd69c3741544468240933b04f44ce88a09c2b2abc8318aaa9c271ab46544dfd8d5a32a41fb887e9453158451448c181ba37f22e4cffb0b9101b6460806c8a8314ac2a04e0f81ba3c8a5fcc0e517f1383631891b48c1b18c430644d5a08a135230ec6570c39373e2bc8dce8d5718d43554b778aee2dda703c6b720fd36462b08f1c854302741504d4f8aee353a418c56110610c762b9831c8e6b1a5c39a485b8ac2216a3e1c5690f850b161628d909c070a9472a4dfd808e3a8a6f8c6af1f51240e26b8902862302241884be982ce2fa26f4c0eb275105360ee814c915b463c456474982ce1d226ebd18f259937363308f949173463c45c489fa31e227a6e4cdc906aa429a6e4ca1b06a627fa6c9c6d10d62364c43f4dc79cfe016c1f34dc18da20ff42678533242d36fe2b48ab09b270ffc30c4d818ac215b451e4d7d8ad22ab26b9c56914f935ae2b491689ad30ff436884cf18fe36a2214c42f1eaa10a26b2d00326c5319e3178c669ac3381c7014d5f896a09021f7c3b707dd3566517835714ed34a651c83571501347668e8a1f06ae299a68ec35306aa280a68cd05d119a1e5c7b14d119a22288c1a98a069a230d541ab8a6a9a1b18348d991b499cb15f46724cfb8526384a441c627161113de1ee84f7110616e45c84cf387d210a2678c5331c9133b6013861b18dd32163178cec98eb32142b98c7499d7135c67549c58a5614c44e24cdf8a562ac2640c5690ada28da60eccdf26ea307262bcc57190133be5528573142133b63138a4a99d70ff436892e90ab9339e2b4856d1471320657b8573147131e62998da889f70f7c02c84fa9837432466b817d04e203620c5c18b1836156435992589837062c2ad4c13983617a463c8c13190234a2672c13d2415338e52283571519337e9ba8a3699ab3354502835514d133561ab8353144133462958aae999f0bb48654bf18a622fc265bc57d196d331e1ef83cd10fd32de36883fd0a66133c63f920a954315ac2b48aa0996b05fc26b904922fd32a63599224994701ac43f82f6993f15a42b68a0c993b0bdc7ae88e299270db466b460d8da2183227ac66f266513562be813d24c613d426a869e992332345178565148132362b9856715fd321e951886e990b28f42b28a2a98eb159c57d4a9d94ba0d4c54e4c578ae215bc51741898762062462b4c6fa26a0ffc43f4c6d821e49ca04fc09f090931ae02a8059039931a632d865914e9311e2b4856b15ed175e295853113cd08f611e8c47004e175c39f4c47847a08b41128c4698cf189c5494c4b9b7a04dc6124c479896311a27ccb9109f1316e6128c4b8b6e48c2623c0270c3621142dd85e09863452414d4c258d3e16e439f4c1d8ade28b2606c5690ad62bd25f8c52b13c522061e6888097db00e4012822e97b314cc1fd913e97af14cc26790db2416100486e417f89ae05fa5e8c6270bed276e16e832925fe0c821bac4d10aea276a1b9c37306ea03625e5c58321f92e4609f8b90813315dc840855501320ec25e0c06b03992efe99684f497731afc2b085871d8508f6316823c976f12cc15c80d8975b0b941b49125229d2eae19492ea975319846f44b91826e00ea475c5710ac628f211ec6d7264623ac1fe92d505ba009c30d813911b22e4411e926c974f15f49054b9d8ad615a45794b938cb23212475cb93004e4c94194924f00b21b4c1728369229e380419181110426448c47589109737) (ReplayFast.packedGroup 6 0x212c73486bf213216bc2d686a3137241644d6914b1ed6215440a88bf25a226424d6c66705be33dc1358b829323273c2988990917f3dac42a881510961e94429871d0d7e1b5c51c88bf135a46bc87b87812042439433a82d10dfa1b9418149b98cba3d8435f8f6b2132213440d85d3077a26e445b83b70ad6391c66a8a0d23ba4d9c17a8c78941b15d486d49b99ed616a4427884d0d6e452c79391251c5a41445068d291ed6215440a928306ae26e49728b6a9417284c51f923f144125b67b5884b1cd216a45058a1906be39bc4b687baa52728b49698acca51b10444db528794ea0d5c51652838d8627fc4b491dea0c3493c9b382df1339416611386670cba1afc7b59099109a212c40d8e690ba60ef482c826b17064182506ca5506ae283293dc43504ae194293cc3bd09d549de11e8e46916b16f445a4e3f8ce238fa82cc6f120b22a628f1c81123c545762b68a2ca1d3197432b906e9cef39dc2b7857113f933ce25a8cf2a0c308a48ae4e3f8c4238fa514c56b145133b616e8cec9c270b747094189804206225ecc66321d11aae2e190608a731aac29c49178d66245a459c65911651b660628bd8813302f404c44118ae21b62150c57f054106260638188819f1044067426784ce049a874c0d721d1241606289049b37160c6cd4901810e24027f7c6571fdd49ce1678ba8a4e34ccc3418bb891930d7c6ea90310b062322866cf6b109639a442686b7219a46749698a15247e29028cecae10b0e4672567ca2f25a62b3a937c66704d634845aa895b023548d63378e6e80db160c8bf402b85be01b4015920ca29b45347bb44ef8ade0ef491a84ee951f18b43178a8ea4db0b3c810513ba60e44ea934c66f24cf08c49785263877a174a92dc3b721b549661228cd6a4ab206c92a8c0d14ea268c5665255a1b2489c5304a6794b2215c5334411810e022c2ac415382a61042925c66f255548f63308afe9f9f1abc7e7431f9c02453c7fe9123063d24ee2b5893a954f48f4553524586fa224a921c25721754906540908d151148fe1af9284a46f214c38e884d0fd248da91ec65b0cb2294a91dc4b318a9001e22287e50aee0c2c69a84b301aa001a453c6d1114d427622287e51a6a4e74253909ca46f20d43c0843516b719bc62a426d84da2d6a918c857152548be33891dea4530d5c82683bd1431489e42b8a528c2714943095225a176315413a80d7199546d68da8a610cb229aa8ecc0c123b1488e43e8488a423199c7e1520f8a52402a902c87d086148067c38430a3f740e434f51f78ae2139a3bed0051ffe0a6a12ec77d04b9181e3039236a3eb10fc06c42838cb60b3c14151df8cb6397a8eec2df069e2d540c851a797aa469a186c57903060c328e7c56b0ad229ba8e3cb1b0c562c8267dc05519f5336e2988cdaa3832b9c6ed8aeaa37346e457b8661150146e632d865914dd46d6330865b159d135629984d499a323946688f76a3672be429689e0a35f14c49c2519d944614fc4eb50318d860b6c8184541959e2b9c2a08ad8954f29743308aa69a5f2bbc3158ae8915334bc68b8cbb1151461e8fa9187103141665568a0d20b22ac250dc6af0c9526465638ad9143626428cdc87d0901466632e8657154d465611382231c31464e7c393628f5705ac3af87aaa32329c42778a7aa30f1e943644f659eba3d9272fc2cf1cbd460e30d8b36a27344e453c8659152d45fe36883fd196945ce135899ca2e315b45245097a3ee1ed2825d09713f53d4631c8f50a077412c58643b5876a00ea638cc71207545be2968b1aa2d3193432785c3089544e6330865b1619148601d88f3021e1482669c4430796475a645c43307f6131a5c6c5f717e244e42eb4b6596ca322c5c6815919a50ed61d883b48fb301d43ec803a93373cc40448075133600ea1bac3751721456696b92dd1ba1453634d9090a27f12cc69a513d965e196c54651378cae197c54950fda1fa15c42b38a7aa24b29cc8a5882aa22f197c52e51098cae197c2958a80a207440c32b865f14d5440e533865b15cd334636086c319a143fe31484ef14321b644e650fd93fe158c50050438ad22b6280ad01520851a9e35b852f09961a9a87bd2f90b1239aa5abc16f16ad43be2de91aea1d715fc2229277120531ee35c8c7aa1bb15b44d84d8b92ca111469a4c1d983a19c462b4cbf8b0619bc8a342858ae6023c1424ca98d5a0ff465448b78da214cc1fe8ca9170100b665f802d02b222da65dc3cd17212f2665d8bc902c6362a63bd02d152e195c5484b8598ee2e145b846398b8a18e280ad0150cae26f2865c5bd1fc23ce43284a078cae197c503463980ea18e40448f30a1732bf47b08afaa12f19c44fc4f11830a15e426e84490ab523d63598f1089c7425c8538b32832b1edc0ca88f5103e138a855c5c30fb31f64830463980ea191431c80c920d53bd636387011dea21c21dac44907690fd61d583f51a69429e32b865d16193b967728b150ace28ea30fc61f164142963328e391eaa192a84dc9fb13f24b5c4fa50978cb2195c58342ad855a196432e89f2a0f70b7c43f87d920f5424635c8ea8a10b1e547d2834aa0ff17fc326507d8ba6376c1de8b0886eb11241ba507b8d62418443f5071952e0d5c527506f8a562bda836c2750235390e747842a9767390c5d980cea0d7170c7988ead0d0141862218e38a0a7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xccc2de8a9b0d4e1c4c1fe86d1070e19bc88293330b0645fc52b47138b7a1afc50346a78d7e15a43e188db0e260edc3b48d1914ca135c86143339036171c1999103113e215c89b43339ad6171c1998a9314ba215c8e043338d7e362452d89b314a216ac4af8951224e1f0c19986a7076e12d47638a269b1338fc534835f0dce4a145434d6b94aa298c6ea835f0b0e1b9c53d4d59891219bc04691d50c9934a62628ee69a4f2dec1ba4d0f8ad2268a66fc665087e129c6144c198cca362a1fac3f907e92efe7ec8e9296f3256c567447f884a11fa5b5c44524292b3e3328e370c9609c48fa42498cca164c7ac935a831715fc22287e521da06140c58248958f0d4c4d188991ad52a6e2e386ef2206226444f4a2fa4322212231c6d70a62118a511c855102a214c38e884d0fd233247274a0d8d7e161c8c84a0b8afa133c7dd8533177e0f341bac375112527063ca815505da0d2a4dcc35b25ad264632f9090929705c47b1489f8cae445a391c35f0dcf3bcc65f872286eb09cc44f40998c5a02620c4c5bd0cca15dc09380a5088a2ddc7f0800f060e09a401d818912b621f404f4335826e252a04ccf6b109a206c04c86ef145e026419a835506ea1bbc4dc89c10cca3dac4258e6913221b9c0dd919d141a199437381bb06aa1bbc5058f6b10aa1d7c429871d0d7e441434785830b2a166462e86d115a6288c7b881431b122742511c6b5099210444e8499181320cd41aa83750dde26e44e08f6b109639a44298825183206ec8ce89912666161c338853f13a9264654d8e3f15bd06ee16f81ba866b02643778f6b109a206c517837501321bbc4dc89c10cca3dac4258e6910a620944268803066a28343738990941b4ccc505c66f26b24d2a4c8cf6b10961e9435f8a41141e26445038a1c866b0dd433286bf141a4ccc2c3866f0e06192c6908435141636543388335144528365208a0f1c7e28fa503ce6f06be0b6c3379267060127067b5884d103615dc80e80a5145e0c1c45b82690761029605283db126d26e61ba80990cca3dac4258e69109a200c4278a0d13720d5c1aa89c10b7a281c2de86bf14ca0b7c4dd8c5d0da229ec35a84c9082127067b58099141a26e41ab884b1cd2214c4128a272666161c29f89bf0ce22702513ca57151238fc54349b986ea19947b5884b1cd22134401884f137216f450385bd1ed6214c3c68a4114024a3c510c2cf144126e6377884b1cd22134401881b109e0dd44dc8a27145f16a42e64a278cca281e62e8a06944349a41284a0d86ea02643788f6b10aa2054426881b0dae3174510835714324b8c5064a2198ba3dac42a8815109a206c50c86d7235e2832503d3330cde25b432584cb086a372416f89189373280486c8a3e932309ac355866503763484175866f014a45148c5496da666492c48d41bb84d633dc1538e1f110902661ba81bb0132317451943d78ada26e204cc55f0dda0dd43328f6b10a61c744128445203a31746738c9f1c7e32042de800f060e22643379371220a1a3c0c582730b0602620ddc3750cca3dac42691631c8e195c0dd83d71322281c8ce8ffb12d9281e7b5884b0f4a39a435f835f05b6226494283010b7a08e459449918cae171c5038a890b0e14fc80a496d84d633a470f835b16f222121ebce470cae26420ddce470cae0dd44b68a21024e0f5c72386571ed621348b181bb1cde0d7c4fe849f17b506ee7b58855102a213440d8ad90a56283450c412784d633a40dd812694430dd47b58855102a213440d8a190b8a283429488a919bd286626b88b6941b1abc2d490c3076e173a4b6c3750aee407472386571ed621348b185c712da28342948d27221128362bb84451c8e19947b58855102a43dc4fe91030316099c84e8307116e1f9413983b11eb6256a133c6af0b861714861826707b622b24fecf6b10961e9442687b10d7e39bc1af833905b6215c107830093bf15842b68a40937315845074991957228542c3853f139125b67b5884d22c625b204cc4b50132256a4b6ce470cae29724abd0111ec6066c46648b78fca35543378f6691333dac42687b11cde0ce4385c66f04ae38da1bac62d06e90f060c6803a86eb0f0438586ef1ec21bc42e383750d721afc7b58e7d109a212c73489ad252622dc35c85c706ea1c2c7b5884d07821bbc35f8e7d109639a44d686f11ec24a4c56786a10cce25b49698ac71f9a43fa385c5c707820dd4385914d0d7e22647b586671cfa212c73489ad0ada25b2385c5c707820dd44ab88b70cae28bc113822320de277c57b8129040214fc38585832422050c7b849579ed6214c412878d0cae0f0413b85c706ea2c248cc8a2f12b2255c15682390b56479c29f825104a619dc33c858b25350f0631685c71eba0f046e08990917f22fc5308357143126462e383c10b7a0dd4539914b229a356435f8f6b1cfa3cb4426884f0d42206c4c88e2d137229bc1ab8a2693731afc6ac89b906ae4a324dcd0c112d24a3a4c8c8bf22961ae4793922914c122fe1a9835513f90f061ba83c114e622667238f6122b90f063778f61250d0dd631689b9078219747b5884d1036174c1db8855102a212c73486bf213216a41118f61135a22fc968889906ea433445b8adf13aa12f41008e9e917f3dac4258e69044622dc60c8a0b06eb0dd468743c18cba452c7238f6b109a206c2e983bd0782) (ReplayFast.packedGroup 6 0x200c734896c96bb0384850449b9e3e1f4424d8b5d21052d7e5b6938316be2e640b28b7296bf4e0c5af8b60990f4c1c92c4c1996ca2e145b18cf5049e092c0ab8b74972f325c5cb815919b12eee03080671775305e25386809593198c5644849909200a2603cdaf093636da601c23d1fc52ece6bc89a68b733b4c02c82250b721cfa5d6c4d70a2614040cb8bad1b8e10a25d6cecb1d2e48123b4c6d5099e3a9c3b443b587ea0ed25c6c6a91f9d2e0e9ae89fa96ff0b9c48645b98d5e16e40a9c6d505ce054c01d4b6b8b0e3b5c82e4b11919a3b5482e42e98daa0ba244fc5b7113d2bd6643870095a70f6415d422189ae0882564c5b70235063e2bb8445031d08862db8220958f132c8af8de71d0a0edc7874aaf8cde2aae2db87e494df196c312867114dd2a6e32d8a6f9ada474a52ec59f1b2e446a52ad1bd166d12c625484b094a716f43aa907e94a342a475590910b56431a514c5c31451288684886a10b562882514cb7f22e5289e2e38c77214e17fe2ff8ca29443414c6808b1e863f0c7c3698bac941b15a45904a07a0aa09041db8435238527f63dc8a72832b1ae40ca49b78cca43aa4d9c5a91c6d26a62de895b01b24fac30c4963976600ea174c2e924f9254621f8c28923f0f2c3f148df87b6028c49b48db8ad62c2a464c66518324bdc0c1863891473cfc30e4221888a088244fc6651aaa11142164899a02e3c744d448818ad2300a41ec56d14511f0e49b8edd060d1d5e4ad8e368c0b3cc432884ad043117fe1e5802a87a3088c1e88e188bf30f2c3558443052209948cd43238112021414d43158da60b7460b8ea3022a455c19185ff0c0a17e418a43258daa0b741118ed31e523a8c3ab883d06491da629988a9099e016470c8cbb11a60fdc75a891f1d2e390a389c1331c350f462bd86ab07a2110c14884868e0b1acc48646a786d2437a2f6c8811145172e3328443079630a22d7c0750fc916b62bf80a3220d150678890aa89df1abc03a818325ed10b689f864a86b3110c01d424983023cc20c5cb6b0d5e062a015c6650afe4a043f184431945006e316809919ca092400d8227044600ac29490e91ec217dc654921080571b5c00d82270446026436f884b1cd20d6401585c905be33a4337921106b61c121acc2490dbe215440a801b04ee171c1ac86ef0dda195c8cc8fef21ee27f21acc01b0cce089c11180991cf616a41ac81250b064414337864d13360a449104359849239ec35085a90036199c36f884b1cd2213440187f9044e088c2e3842d09de25b44a78ac915460d6485c442d9cf61a842d48f610036199c36f884b1cd221344018227044625b44b18ad315562c441acc3fd0da23e3435988c8824b15e482480ce8037171c04c824914e63d8400d8ce50a52171c04c86d71eba4b8c2fb8f6b07fa1b44426921709ae46944d18cdb1b0e38b40aa8df10a3d006e04c8ce50492171c53986df109a206c2e987f91cf616bc2d686a10d3616a47b0809904f60d6410382090b960f0c00d81250ad241f44d1895b25e238b42a043598492171c04c8a730dbe213440d85d30ff239ec2d785ad0d421a6c7b085cb09de0f0c00d81250ad2268c2748541024632f480c8afe824b09242e38a730dae3d8473d869b0d4216b42d786df109a1fe42e5881b0ba60f0c00d84ef076e214c3c685a91dc6397c16784b50cde0954128807104624bc431b9255086610b416f84fe803713bc04c8199136e29d452988df11c2473c3e183fd0da213a4092801b06b2375446484d71419172e12485c70dbe21345398e7b0b523d842e58a81163a311c1fe86d113462b6416f8e2d0d6a217426b91be8b9709242e38a731ec239ec2d4869b0dbe214c3c68855102a172c4128f9101321a9c872858322fe28322e5caf714de2bd45108e5e849302642bf8249014e3d1c199808714ee301a199c5cb0afe3d1c19982671945172e22183cb0b86475a199c13302720bd403a8cd31945099e1c48df88493317436b8f6b10a61c7441285c704ce14a488485d725c6092431b85f7171a16ac8c485ed076e33ca124c0990a523dac42685bd19520ff436891150d6a135c5638cdb1b0e0554124851e84cf19947b5884b1cd2213440d827b013215fc133865f0666361c3b4889916f2030c04e84c51eb61214911925708860edc44683750e26172a44cc0990316197c3328f6b109639a442688030f36206c2bf90d9209a0edc73d88990d4225b459447698b5239ea199c2670cbe3dac4258e69109a200c3cd881b013215fc19985bd0ed241341db8e7b11321a84687866512da286457047698cbe02642bf904d076e2264558876915b122663328ee3059e4a3c25a8d588ed30d4c44c433384ce197c36b8f6b109a206c2e3863706661da468791c08ed3197c3328f6b10a61e34426881b04f602642bf8ee3059e413425a8255076e39ec24480710b52028c219842d20f613fa199cf6b109639a4426881b06663f0456c43338cbe4364771904d155e2b5c25a83b706be3b1c70a42678cca3dac42a8815109639a44298825109a1fe440d827b013215fc1998d8704ce16f45bc818b018602742628f5b090a488c92b8443076e22341ba924121a21c4e1398b8284cf1a9c04c8569197a289c133818a8d4f2a0452a8e3f14fd0cce3328f6b10aa205442587a51cd2214c412884d10061fe404c81991ad6)) (q (ReplayFast.packedGroup 6 0x9ac111818120d6046a122c3d115da0b7c3498cf706d209143dd88c916620f445768d050c6e27e446d837b06f227e41b4824507a22bb416f869305ea358c13590b10efa306246dc2df249e464c8428df306fe0572464ca4d1662341431b887706fa0e0c5b389f890ef0f4457682df19ee1a4a3ddc2290d251da61008c0087a31a4c11483d08e07158477643d18e060f44595836915860b6c1af928510ea205443787f90b0e27e438d8ce5163e414c819815711991c0e52683d116560da45ac8ac287a32cc435c836915861c0c58f8b350cae0f4452683550ed10f461e887038d26199c59883691586267c27086c706be15a459a93230e06293411387bb04460ec446447bb8cae199c58590c7097a224433790d7125e266c04692208e07195c2b4835f0d8e1ae41aa8c99269a1edc3818f4310de19bc40f87b30b060ce48a3825716161eec3b5470390ee1bcc38087030ade19bc2c191471615231e363835f12fd1da62b68b59108625dc5954693966a1a4c5858a950ed2293404789f9059e08049398b411f8a24b43ea8b3890c71ae4939469398ba1da4526856d152a0d5c1b48ac3163e1aec3638b350cb61edc3f5871d0d262c2c43183d90cd229342b686bb10be20242db82bb100e2caa431cb35059e196c1ab8b31264642442d48d0e8d270b3c32d84bd1b9a49b4349843516b64c8a409c85f0252080446348078b0e44649258fd48ed30da456186c70ed2236c5858a95133e201c5768ce5163e414c4098b310cc6218c5958579232e3c445bd888690c7218c0b790c906b63bb425e8b3490c7161c7b188031022439459a481385be236c5858b1f218e414c409835b241a0d2c595816f23c9204e1b48ac30d8e151c5958c110b062cd425e92888a8f151c942480786d22b0c585866106a6201c59886b90f6e207c672932310c5201e1af86c709aa198c2db8b1f0d76210c43587af0cde0d9419c4769952a0da45618769166a196c4038aed06a6204c35c86bb1662135458f4807966a19941b48ac3133e062c6c38b2b100e2884598822d1a020f64221843f1a5222141ba4a219a0a2882403c2df100e21cc942835b19ca0d2c58f816f1ec5288632d8665103e1c7482685cd1ace0edc2d4866f1a522b3a409c6c706be25fc7a18b2b0b0611146fb47698ad20f466728b1e86d30f4458f881313f20da482985690ed22cac819858709962dac3fe87f70ff212d440f88011022288437a8b3521ca2c2c6c88a0707b20edc54a8b3126464132510c3d1163e204c4fc8769165640cc3fb8e690ffa207c8298b1103f6161c1b492d502660ca44cf839106b61c0c612869b16624c8c51385cc8ed30da496a813325fa0b744cf86d509ae03321e8cbab06d30da4585832115da29341aa899f25aa0ca41e8822916621974991876914a10f4696a832906d22c2c5268a952676023c59e8da686d30c845768a4d06aa19941b48b310d724bf42b683d1152a42f41178f650cbe1ee43378843165605c48f843d1a5aa048c52686650ada4bf4194836916620c845768355133e0f4459a93230cae28821b4c99f18b50c8636a8e0105ca0da41948ffd0641369e9398b3496e300fc0228b709b3b15449734d97873611545f391fd0125048635786b10241362e100856d0b4d30d60408c349b1301e41f88e110bd636b26bcc20901b135d670082e524be0ca462d9366863f0da4194831e9adb1bc497d4d6b83ee1e726b3c65b23a531be59b805d0cc608946378fc2980719bc6014d598d8e0c049158eda980314b458846c986be1b225e7c65f23dd2ec631791de849735d46ce824b1acd2dce7028076938b2dcc4e2852d15652e866008a5e9117222c0aa424f86be276208ec6b51d4e047445e424d979e2e84127824d1b4d2e865d8824b174132f60338083092a3cca5bbce7f120d1d6637a8758924f0bd40a448a38a46147c26b8eb4913f3c0c8644187830e411a431cddb218e174a40ecb2b04722aea30ecbd521790fce32b9096868f15a4559418f958a0d1c0c78a1703162a7c1f9889f14bd0fce65e861d076e0d1c0c78a17158211143328927048212d41f98ac31fc2135c916887c8c3b0d1c0c78a17088a1f8c52f818b113e2a7a1a3c4451a01063e5628ac1088a066426b881d25ee35546ac8583076e228c30e8c95158616f400786d1031e0d1c8c6418f924e2ddc0c7802110c5207632b86b90ada207c40e87b71c6a0d5452f8127153d228e0868e39158216f456188a32235356697b8d5503e2160c2228665124e3e0c15d8ec7126e2b0425a80f701b23f847de8ac2800f15dc33280072139346611682251f85343e32d83571a1e1c2e3858e7897d7358c358830a97b304345ec8f3896832d045f58b3a9a1f0d5c54d4d0187b216dc89486691a6a043462a80c50986337c240805520f133ce35d915a99b34d2c669c5bd26b1227e1a98ac50cb632f444f8ac10c561e448e98ac3107216f43cd830704ae0a0244fc9272252219c44f4cbd8cde19c48328ac2995316f43ab4c978c4216ac2f848d387fa1b4463f401f8a52135c64b89c50daa08f435f8f6b109639a497e832925aa0b74753801f11a6160c381835b06420e3411882c71f25325e17c801b17e2089468685f70c4e0be400d8bf10bee1b5c11492e30bae2e66361922e96e727144e54b6d8a2214647534b61a6ce3cf24b6c84d1096) (q (ReplayFast.packedGroup 6 0xf4c6dd80fd173e03dc61981011aba040c6d280db018222042a08daf11b2105c6d692c11b6e24b470788b8925b06640ce8d370222422246cc7270e621ca45cf8061085e3a343238da12142383c603819d0aa234da464cf9904f222e63238da08a8303f40818540910303f40818db11fda36bc2a0c40b1be50c560808d5d062a10246d787251e3e12641e98dbb01fa2e7c03080f71866040c6d28541092a301c6d8850719c23d142d7d0b31a6d150639287d10e522d746d092bd0c8e36c224cc0fd173e04046ae81031b4a05a46da84211f150f4e07e8b9f01ee30cc01f810101b615046da83d31b6e126403b849d8a0e314224cc5af1b5e12741e98db70206369415280fd173e018407b8c3300fa04046ae80db0e4a126440b81d11a6d16be2a08db507a6140c6db43d38a8236d41e981031b4a19bc07e8b9f00c203dc61981011aba127c0eb8c651e5e1ca42d747ad99421c1e0d182048b5f2e7c7d78c510a1636246d745418206369415280fd173e018407b8c33007e01f40808d5d01b64fec39285411b6e127c0eb88168a83036c07e80f7186604046ae8b9f007e4fec395877b02d2126469b819d03a2081224cc7270e621c941e98dad0206369415280fd173e018407b8c33007e01f40808d5d01b612646f488171b56074c6708117012a11546d88551256e065c0cc8e0f068a368204ac095012609e40cc8f7d1b41126624c8db10aa23ad21e9c1031b4a0a9407e8b9f00c203dc619803f00fa04046ae80db080236bc24e84151b6a4fec3928de9102e36ac0eb81d103a636dc69b8ce1068f045c05e8ef90daa0c5c5b688c2862b075c0e982bb9b6e0a562838ce084b735745cf8c5102c63c2c65042598d72195c421422b888a1994378835f057619bc8a3864f0b06095c76d8f8f067108861108c47068e096c378822b00362a845ce86c317624c9c337884d0f36490c140422b8442311c12d82cf068e18bc36b822b03321bb437882f91aea23241e9884d10a61e6c3c6871d0502095414482511ace1a54155825901d200fc6b680930e663d34338823a8443088418a855f052a4074115832905ba3b4c46c894287cb11145ec4315852a0884115825b04ee062c18a86f5088a432a18ac3470036088411582951bea35f418a866f20c90c56115829503160aec3d64221844208ac14a825b068e157c947901d0cde152446f85ae84430884115829504b609dc0c583470abe0c5400d92fd203a3d74480422184560a540c583e5208608ac14a83e50cd2096c13b818b068e15a458e88571b7e1b5411043e5852a2abc1a3928f04b50d1e621854106520d1c2af8295203a49741f2822b0cca11142a488df00ea3f6c15d45418abe0a54621901d24ba28341f2833104b609dc1158541048a44a47ae88df120115062af901d24ba096c13b822b0f2222e42a0888687cb0a54621822b24ba062c4404295a34a19942af83e512aa0a5431791ec87cb469412d822b0dda1bc41f291eb0e0e0a547b586bf109a1e6c8f68e5f00df01bc14047078e0e37d21f2c55f07ca255414a43e58b8e096c13b801b25fa3dac429871d1eca47b41b3c66f179d096e11583e506ce096c114892d12be0a548f583290d7e47b479683b70055257e115892d07ca096c053866d0abe11142a48937048240744a284a712be0c1c69a826900ba2e6a496c3e504b608ac2af892d10ef111480e80a7126e15244af830704d201741e5887692bf1ac435485c51185251605389370a921f9486b86b10d52230a496c25b04520d9c14a801b23d51eb62b48ad484b70d9c1f2822b22ce1eb40c5825b125a399400d8d73155619bc15d492d865208ac8b383e50316157c80e8ed325fa04cc480c7d904261ee2319c32f0c650d9e1f2836704550f968e7855f169e49741f291a50456157c376901d04524bf496a8b9d044604cc7b08b9b18190f9600d83e491933dac92e48b98ad22c6a440c56915b521de1d8923300751f0e11e8bda8f5b15a454145498306137c97b43e584522e721e9c5691c890c562b48b18856b0edc862425b8ad2298a115c22b04b64db404c82b50abe25ac8a542bb8d8e1bc41af87010f5a21ba12dd14b0cd2157c12d89550569096e8a58a33155e157c1158c9f0a920d7c9b88ce7062a28cc80e905b0b06450412d80250d3d096e15d855f1466452c1158c9f0a920d7c9b8866919ce0c5482d858322821bec80e82290d3e110412d42bb9466452c1158c9f0a920d7c9b88ce706b61b1c1e983e511722ec444040cfa2820aec2db830704e60f94067454999ce08ac64f86c7229628cc18a8edb197e1c0218ac22b193e21c44279326845708ac18a887726d90c568a5822b1902339c3768315056a08f436086db10a61c748c484b51466257c1db8ec684570c5415a823d19ce452c51986ed04564db435f8f2d1cfa0edc2d487c284570c5415a823d19ce452c519855f0cd24dec2da8549059e22041158e75128521de8a58a330b6e001a2a4d14b14661bb48c5866f088a30aa18ac32d065621dc673936d0a920c548e44549a296157c4648549110123263c88c8090ef157c8a5866912a91eee1738f148d2715f409e894485fb33dc135929105fa1aac1a684ad1d2624021e8c66704d64a4417e84ad273a3a4c61843698cce33dc13586b102350916349866707a22bb443b836b0d26091411382df1ac6) (ReplayFast.packedGroup 6 0x47608792390a021b5469b8db701ca07ec01f819d023a023469b813925d6057c0e480330116009c2bf8db11b72365c2ea83e71b59057e753890711860ecc6d68d971b6104762998ea2822701c40fd81691b6a127460380f902c63284628810f01ca01440f687951c6604746198201022504760438999037205cc1b989651175044e2808795021e00fc36a80871b5e3a9c02c8c251186407c6d682771b3e01e207fc07d04ea191c13b8dbb01220ac479b40fd9b5600fc03e806100a201e43e98f2f0e623ccc04882a304ee0b646d240f982c60bca028c05101fd03ce2cc8db2812b16646db4051812a36cc0288dad01e603e45cf93530e4a1f4478f87c5257e36bc28185171b6a338414f8f451b5634dc9aa8ca10b3a35744b8853b0aa242dc6d840f9812a36cc07c80fd1aba36bc281825e81e703cc07c8d5d01fa36bc28185171b6a057c67040fd80a236b40788c33008e02546d98457257e1f4c3ef873101f903ce0288dad012a36cc5cf80bb1b5e044c2838db5214603cc619411380a236b404a8db3173e02ec6d792bf0fa61cc406280c10186314438f8c3308ae25aa05dc5030a2e0582028c0951b6602ec2478daf080a140c6da8051022603ec07c838c8227031406180bd12aa35743e08df280a302546d980bb091e36bc28b85031b6a01445cf8161053d02ee05d80951b66047410a8db50a06141c6d78ce1022610745cf81a11ab6357430081ee8227107405d8b9f093a0564650811300b613c41048140842b047405d852900a22e7c10a816902c2059c6ae83171f6e3282028c52901761ab435980bd00a20ebc29183a305d60b9c77d43af81761ab435983170232145c90b4215823a02546d98b9f042a1eb214fc21512aa357210ac0bb018a0304061871f18663ebc3928f1f042a33840f7cf451a6e08240f7421581760c5c08c8ef8823b02ec35886ad0d66031406180bd1b5603cc619829f1aba03e43e08b9f1b4a0a8c10a8db5075e076c0ef8d3719c2145c6d784271f5e1c943e892bd023a36c2213c1670f2a3284172827c875f2e7c030807d0176036c40b87251f5e059c179c2f3194108566d580bd018a030c14f8d5d0f82369415180f3186603e45cf806100fa02ec06d85030a0e36bc67081df00261d140ac87db19424af410a8113117a36c214fc1fb053e2e7c07d838c853f025414f8db281e702546d980f101e62e7c6ae829f8342097e2ce8db48343140c45c8dae817702546d984271b6a02ec61980f30f5902ee4408b9f084e36d407f80951b66097c6d680bb02c2428c2a040bb84be36b40d080bd018a03fc061895f1aba1f046d28881173e02546d98faf1f321c9439682790f8a1fd46d080bb1b76191c7d98db084bf068405e80c501fe030c4af8d5d0f8236944408b9f04be3e6413b82791b42017485e85dd1f15097e05e80ff11022e7c2138db502c2059c650810f0a3214445bb41a1817a031407f80c312be35743e08da511022e7c03e80610b0602546d980db168a1134228845908b6115c6d88dad074a4c646ce8d3704be36ec24982a50d120a7c7d787250fba205c33d81db0d8a3d0c13f81a110a10a7e4408b9f084e36d405e816102ce328402d897f021e01d212fc44d01fe02546d984511b62115c6d683a51b3a34dc98c854d08de02f406280c312be35743e08da511022e7c21386470c8618ec6d0829f04f225dc12f87930e523e2c7d78161075e25fe06080bd00b6043c4454977866e4ad46d5495f884e36d44aac095125b16746d94881884e36d404a8db301f21eb62ce8d5c8a9f145c6704439880e36ba07ec0f1186603e46ae90771942036c060809301fa06640ce853b131a34da213c0951b66036c21c8daf110230cc2a780fb1b4a1eb46d68457084e36e4346895e8f5b10742a7c881186610e46d780ff018a030c05e8b9f125a35743e08da50f5a3e2c2a78d5d012a36cc4b589550e6525ae05e80c501861f046d280951b66036c41f82cf12bf4f2c5fb49559e5e4afa3d6c0bd018a03fc06184391b5e22044968d5d0f8236945cf8c33012a1eb46d9492d973e025445c8db281fb036c060907701263ed407e488181fe10e407880f3093a22046d680f511b3106c6f948b98a0e2fe4670488181e22e7c6d780db008601dc39280951b661fbe3e892be8873140c07fc0951b6636dc2cc85951aba36d407c80ff173e369421c8daf081e3e2a21cc0c10186031404a8db31b6e16646ae871f186603e45cf80ff1b4a16546da84390f5b115c6d6841b1f1510e621c8db10182030c06280951b6616646ae871f186601f407c8b9f00c203fc6d287ad04f236843238dbb0b16380a3d6c0c10186031404a8db30b32357438f8c3301f22e7c07f8da50b2a36d441f87331e5e3e2c95f854f883636b221cc0951b6616646ae80ff1b4a030406180c50e3e30cc07c8b9f09220e7c21c931d220110e604a8db308a2036c21c87c50fde0b3c26044999e5e4e621e9c6471b750d1e2038b9e862b142c6da40fd994224b46d840f78dfa36aa04ac0db01ee03f46198b9f007e126404a8076820742f46d040958e4e1cc41e98dbb01fa2e7c07b8c33007e04046ae81031b4a036c18a81d703aa07440e98db71b5634dc670854f022e4adc04a8db108aa0d1c6d645418a2e36ba18ac72b0ef612640808d5d01ee30cc06d87ad062a1c9c39887250fa2)))) (q (q (ReplayFast.packedGroup 6 0xaa43088da483bf02ec6d984151b5a10246d78399084236e401380f91aba03dc619810b173e037403e80511f1636941bf81df0c22081c6d58d370552052c0d98dbb194217d40ac81e30575077e0138daf01ee30cc0858b9f01ba01f405d8db301f235741bf82071b56052c0ed8dbb0bd20ac468f410b81f203fe8018d5c81ef02ec6d980f91aba03fc0de8ca101ee113423684771b6236b41cd810b173e108c2068db51b5e125495887c70fa20faa085c0bb1b6603dc2368db108f6113407c8d5d01fe06d469b81bd194204240e0819902b2059c6708db504b6141c95a8b691b6e36ac6d284970a7a0a8c073870c81ef03e46ae80ff037a32840858b9f02b233840b38db5017636cc2838db703ce02140ef814b06fe03dc6dd41df817636cc07c8d5d01fe06f4650810b173e059c6da84211be5042e07c8d5d01fe06f405d8db300a210642118425222236d46dc8fff1b4a131c10a84a70d0e36ea07fc0f91aba01441059005173e018405d8db31f5636b407c8d5d039e07940f581e903ce34dc6db8dab19c201fc0ac8ca10e6e242c6d2844d08da039c1518db10736125c7f48be6817702ec80280ff1b5e03e46ae80510216082c0f38ce103ca34dc03f81e91b56073c7598f23091e019c05d8b9f01d20564650890b17ba11346d28e03054636ec79986811e5e0d82085c0ff1b5e123c03380bb01f235740cc81bd036a07046508d370212042c5cf80e902b2059c6708db503ce096c0ef8dad0732141c6db828f1b560fac03f87d31e5e3c5c7998fa702ee0a746dd853d0e3e12b46d8428f83824ad41bf83830a1a14046f980550bb611e480f425b83ba141c6db41df973e03a40ef92b516d236ac3de8da11be6177476e41df80a211f2085d005017503fe05d9005017603e46ae80ff194206f40288e9b017603e46ae80ff194206f45cf8161081e3dec6f940ff973e05640b3831519c102ee05d8dad01fe0a3c5cf8161080630cc07c8d5d0216079469b81eb1b6e36bc0ef8db103d236ac12d80c701fa038c0a68dab1a6e191c5e68da0851f02ec6d6827580a21e8a0efc451127d042e07f8ce104b602ec6d68c3301f235740858db502c22e7c20f8db9080e077c1bf8daa83bf36bc013806301c601f40ef85951b6e225c6dd85e909323e9a0a6c6fd1b75042e12d80f91aba0e2c07f8ce100a202ec6d6841d173e0564650837f1b56077c0318c3301c6082c0cc81b31c1234dc08582751b6e12440a687bd1b6219046d0427581c601f402885031b5e123c3de8da1056600742df8dbb1b620ac479b8e4a81ff03e46ae81e7017636b413a8f0b194203fc2858db502ce0d1a07fcc3301f235740f382751e16328402287951a6e067c12d8155005e03f40718daf00ce0a3c07c8d5d03ce3c2c65080450f2a34dc0cf8155020a00dc010803506fe36ac0ed87bd1b420acc43c80fe853f0ae42568c6084eb0ba407c8d5d03ce096c1bf82dd1c65096e05d8dad186603e46ae80510f462e7c01f825b033209d46da816102ce32847db82e7053e37ca173cc15074636c43678dae853f03e46ae825b00a202ec6d687a3173e09d46da8167194205847db86d500b6043c0cc8c33007e10146d786cf1b62022c3dd829f0d5e133c2ee8ca320ce42f42388604853f022c483428f8d9e36c213ac051017636b43d188d884b7014405d8dad0f462e7c07c8d5d04b636e420d8e9b02c1096e02880bb1b5a1e8c5d742158bae1ba47e341f38bae3f1a0f7c0e31872024a05dcc3308ae0edc25a80f91aba057c05d81f306fe07ba0f9c0f91aba03f45cf806101c601f41bf8dab03e609dc0ba8731042a1f540e78fa105160aa210ac2d501f235741c5827702ea1cbc6d580fd040e226c10a82a905620a3c6dd86fb1c12225c25681b7194236dc6d88c7d1a6d08566d580e300fa03e46ae8051102e08740ef81db1b6e338469b84ab022e1e544478e3305ca49aa0f9c0f91aba0dfc6d580fd173e0184071807d00a207cc0cc80970e5e1f1416c8fc5053a0acc40b821d03be076c6db8fb319c234dc6d88117221e1e520f9c0f91aba014472c41ef9b56021c044808b231e34dc6d08481066e24aa05dc15f173e30cc6d281ef0f96057c5cf8da5186607bc7c58f2f08ae011c05d808b1b620e6c95f83c51b5e14b42078db483df115c39987e10fe620fc7dc82791b76368432393cd1b6102ee6d28b9f01f235747978f8b03de328402c92bf1b5e07cc7db86d50176144c2858ea7075a14820f9c40f02c107be0b381591b6a067667092bf0a1636ba0afc04f02bd03f624984911b76225c6db40f980a203e45cf80fd19c2055c6a88ca082bf014474b411d88ae2fd207ec0f9173e03f465081651b6a141c6db842301e5044e8028c3281fb03e45cf8051106503e60fd807102d231446da850b01f201c40fd81691b6a12746db8163194231446d78c070226047407e8ea309e236b402181f31b5634dc03f81d701ca0184864815f1ef63f1479e8c3304ee0aa40ce8fc882bf0e6403f81d701ca01846d282a31e2503f60f980d3018e36dc0eb810f01ca0664280850d16ee36b46038daf021e140428680fd1866014c066411d822601c40fd81691b6a127460380f91b6e075c0b18ca118a2043c072806104b61b542809239023a30cc04280530b7602146d78ea71dba407c14988c31b4236946d693c92141) (ReplayFast.packedGroup 6 0x2e7a05bcda11c1e369202dc4191b59014e20c8db2807f02ec028803f00b636b402980bf033203f4226846d1866011c09a8b9f081a20cc6d78ce1016e024c399872f1e4a126c7a285af1b6d02de01f80bb017e066407e844d00a611b4619805b1b5a011c09a8b9f081a36bc028883319c202dc06f80791aba1f5c0d98601021504d67d780dd1bfd03f601f81e900a502fe029803f00a202fc23688ba817f01441478c33007e014c250805b1b5a014407e861b081636bc1cc84c700b202ec7d787270e62037402d8dad008e02fc1108b45089a3e64049904f04ee0d5c2e3865f217a368413c82510f161ed207ecc3301fa008401a80bb00b600fc02984a100a2131c2268f9904ee2cdc11740fd817e238a029c0bf026a043c471805b1b5a014409a8833173e010c6d880bb0332014c6198faf01ba11546ff4053826a014c6da85071b6e36c401f84091b5e12542108db900a220cc5cf805b1b5a02ec0e181bd0372357469b855901ca14f45de862513d9014e09d8c33017e04d402980fd00a204d4419805b0a5210bc09d8c33037a35742cb85171b6d014e0298e948277014405f81351066016c5cf8dad1b6202ec46081991d1503f6028813510662e7c6d8803f0176102c6d780fd1b6200fc2058daf092a016c6d68051026a20cc5cf804300c2020c042813b037a06e46ae8d3701ca4fec2cb81d10e4a36dc40b84a503ea0a7406c413b80a602fc74a81359b62016c6d6803f01760144670813b0842102c2128db51b5e2e7c021813501f24af461987d70fb622ec300872d089a3d149fd8fdf1a6e357429d81e502e504ee6708db1027636d402c8166827700fc05d842308122e7c6d780f9257a30cc3eb8df30c0204ec7bd416799c236c402d8dad007e02ec0b3840d1b5e4af43e987d70e6218047a28d37034206640d981b91aba30cc02380df20e9068605d803f081a36bc95e87d70c023d1469b80bf1715059e6708db1017e02ec5cf813502821c9478f8f45171634da0a0cb9f01763ebc6f98f7b186504d602d8dad008602ec0cc88c1186606f40dc8d5d1a6e3b049fd405b807e02ec20c8401173e36bc02d8ce1026a36c407c92bd18661f5c7d58601027706e40854135973e36bc09d81e880b700fc028805b08ce077a02dc03f080236bc20c8b9f017636c402d8135037203f209ac0bb1f5603f607c8c3280b7014405f803f082e36e4013805b1aba34dc0e884011b5e36c424a8419173e039420a8db50176165c6db84a503ea036414e873a80b7043c02d81e71d2a3edc0d986d505ba3c548a78c251cfe241c1b78bac807f02fc6d9803f1b6a05046d6805b034236dc2ce8d5d03d603f40878e951f6e06cc0df86d505ba2db473f88bd1d5a40a207ec1411b5a02ec07e80850116009c6198db11b72107c2028b9f01f236ba07ecce11b6600fc6da859d1aba06846db81411b5a02ec07e8daf04da107c5cf81351ab614ec3008f451a6e15446d88fdf01f211340b3426d99c200fc6da80fd1b6616749008d5c81fb36cc0a08dad007e36d42ce8d5d04da123c07e8daf080a101c6f9426d834236dc0f581411b5a016c6d980bb00a20e8c2028407095e36e45cf802701d2036414e928b1a6e044413e826d00750ace3e88f1f07d6005c7a442759b6a073e2ca8db2834336cc01f85951b69050601f8db51b6605040b0c5951b6d05060a08d5d1f0e01440a08d5d03d636cc5cf8161041505066d9803f04bd00266dc83e9173e02ec79787291f5e01dc61980091be60fb42f482b91e0100fe6d98051007e0a3c6ae8599034236da01fcdb3017e02ec02881cf1b5a016c20e840308362e7c6d7803f0972050474a8db7020a33842c29082807f36e40138db3173e03a405d8199037a30cc01f8faf0e4e1cc40498e4b089a36c41d28887170d073e0e78f87173d073e05d805126a61c9478f81610416079c0f2810b19c1058605d8199037a3d5c619413b817611dc2338c3301f236c209ac0bb1ab62fe43008d5d1e8a25c469b40bf84ea14cc6da81cf1b6602ec62e81611b5e0acc09d81351f76107c1e68b9f1ab618042ce85951aba36dc48581eb036630cc69b80f91e8a36c4670808b057602fc44542b3839e14cc6da8db300a216742ca8d5d097236da0b0cc5d1b66138405d8051082610145cf8dad1a2e3eec02193530a4a22ec3938db112721f240b042758a66073c15983dd04ea46c437493231b7109d629981cf04ea0aca15dc44b25ce03544848f0b0a3d0ace6da8db3086616742ca8d5d1b6e07ac7dd9338851f35445cf425ba6a6113c1cd90410e4d073e0e7825b1b6236b41cd84e10176436c0e18c33008e11541e287c70f9e1f4439692bd1f5e36bc2068b9e84b731740f4c05103bd073e62e8051039e077e25084c6839f10645cf8c5d00a210046d784f11b6a36c40e78db7094a131a0e7c0bb0b2e03e46ae8167921630ca0b0c39b0789042e7a28d3681f33fb47d740f7a516338205dc0f91aba042c5cf81cf02c236d40b38ca11f6e492407c8d5d02162e7c0e78db502ce3284028816103ce082c0d98d37037e06647db86d501ee30cc01f80dd017636cc1b78317256a232c8138db11d2236dc5eb8d971b5a11d42ef8dc6839f03dc619810b173e0374030807d017636cc07c8d5d00a2077c10584b9039e07a46d58409082a36bc6038dad07320fac7978f330546)) (q (ReplayFast.packedGroup 6 0x4afc6d78503037e36da02dc113008b006401f8ca1008a108c00b8199033e13cc69b4045811a00246d6801901762e7c06e80450a0636dc0df8601048501165cf80091b5a006401f8ca1017636bc5b987250fa23c7c03c80b9180e493414a4009803206f40048c328033024c0578019080e36b200cc0b3033202bc1d584a90126006469b805b1b6e077401f8ca1021201146198db5017638f43a38f1f0ec2056c0bb8ce10a76112c2368db30b3a038a059c0451866024c025805b1b6e36d402880ab08da073a057c0451866024c0258db5007e32840288daf015e02ac226846d08e636cc07e8dac815f016c6db8db51b5e00fc65080191a6e04240228c330176066409881bd1b59024e02d8db7086a024a02dc03f1942006469b8109008a30cc6da805100b611b42398db31b5a02bc05380b3173e03a405b87488167016c0228c3308e636b42368db3089a36d401f8ca1016636bc07ed2b10fde1f1a071c7631ab902ce02d8045186602bc053803f1942006469b80511ef6104c05980b7833612e46ae40b39b4a0114619805b08da36cc6dc868d015e029c01f8ca11b6a11cc6d684e5265228e2057c03f194236d40228c3300b611cc6d684e5009211b46d9844d003234dc08480bb00a202bc05481991c7a1d3c3e783c90b8e07e2057c03f194236d405d804b0215016e255803f1942006469b8109008a30cc6da80bb00a2016c6d680b7015e02b493a8199004a2e7c71e8be908961d1c059853b18a502de0228c3300aa016c6d6803f1942006469b8109008a30cc6da80bb00a202ac0cc8e3d0e8e02dc6ae81c101c502de01f8ca11b6a006469b8109017638f43a5859d1b6602dc0fa80fc81c7066469b803f00a2071c4c585bf04ca36846a083831b55016e02281bd1865006601f80e31b6e15440f880190332493c0c9401980b636cc6da80451866038c6db84ab0aa233346d6803f1942139402481f100a2022c06c80bb020633840838e3d0e8e1d3c3c787d10f9e4afc6d78525089a0f1400c811d207a06d43d6411d853a0cc413882611b41040e0718db70aa212ac0458051022e065c77c82e506e63c52071c27500b701440228c3308da452402880451866016c6db8db5036a165c6ae405b88da15440f88d9d006e00942e18eef015a3d646904045808a357407f8db70b5e01146ae80ff1b6e00fc65081a3002e36d407e81f5016e1d2c02d40b78ef20682022cdb5011600fc65080bb008a2e7c06e8faf01c634dc0cf8be9016e005c0b38dac81c710d40228093020636da022c045081a01142038dad095200fc6508db3002e115c0cc819f1a6e079474e8ce101c6415c6db40e381c612440b940459b6a00fc65080bb023a12d420c84251b5a36e4272804519c23a74374911113d208f400d8b3713c501166d78399007e328427281fb008a02ec5a28107029a058403c80b91981058627280450fa61f2478283c51c7a15ac22e81a70b4505360ad8eb1258104766da803f194236cc00b819f1a6e0584081c55109563aba07fc5971b69025e2068dae812736d46d881cf173e014425084c7007e328402080bb089a11b4234846b186604d40d18d5d16d24ad46d28dab1192053200bc097012637cc0498da5012e2e7c00b805d01761774428827704f2040a049c097173e005c02e803f1942024c0848d37010e041c670800b020a36cc07180450176014409a8faf089a11443948db1074a22346ce82131b6e368424885991aba0a7c1bf8dbb1b56078c61a4097802e01746d98e99083a097c6ae4093807e328402280bb01262e7c7ce8fae8127005c2038db3002e025c6da811d007e328402280bb012611340ce812f0e8e1d840b083a5007e32846ce93191a6e14ec7d680fe833b36cc04b80170126107c0ce41c39ffe36920cec4e11b6a12f410a40939b6636bc2478017012e36d408e80e3007e32840228051012607bc3998f2f0b3a16546ae8db707e216fc20f8db90d1a17a415c8da4823b005c05d803f194201146d98db108a204d45cf86cf0871025e6d980e3007e328402280bb012e2e7c08e8db11ef2392a08ec009002d025e20e80179b6636b404b87330e963cbc05d803f1942011400b8db5025a00fc65081070339005e04b87330e96038c2728e3d002e04720dfc03f194202ec28592c319c106f60288473189e022c1d28ca31fa500261d2808b0176014403e8403083a105420d8daf173e2eec6d98db901d23ebc24780090e4a1fcc3e883eb07e2005c2f481bd095a33842838db70b3235746308219053a08746d541bd8176356c300848f011600fc650805117f23d149aa90831aba34dc6d58db70b7e367438882b7089a36ec7f88da482e701f401f8ca10176014408381e11c5e493414e875312421cc483b8d5c816f00fc650819f02121c9439387610e6205dc01f8ca1033e01440ee81db1b6e36ac25585d10e8602da02dc03f1942066c08480bb1b6a05cc71e805b173d068602888cb094200fc65087650f2e06846d2882f056e30f20d0c1d1017604ea0b9c03f194216746d980e517d236b4746853b17e503f60e8803f1942042467080fd173e039442c8be90eca36b40bb81678a763a3207ec03f19c2328408480bb083236b471e80fd0e8d04ee075820482634b048e58e3c82172e7c9a987271e0a04c2021c04327f503e605d80f881fb3c7c7a240bf8832) (q (ReplayFast.packedGroup 6 0x1440f584af01b2145c14e80f6802f02ec0af8b9f007e32840208015003236b42008db301d201dc39687f5001236c424684051b72004c6da800b1aba13042ca8db703d6005a00cc0131b6a00fc650815f173e010400a800b1aba00246d880bb09ca096c6d984a3081600643938faf028230cc6f98e311729006601f8ca1002636d427280bb02be2e7c0048db1073601040058d5d00a21f2478283c5089a11546199149033206d404a8e3c8027057c5cf8015001236c405d8409081e100c6d98db91b5a03a49a9844f0736004a00ac0150032002c6ae81e7007e399a00cc03f25a900560048db11b5e005495e80091b620e7c24a9068802b00fc6508ce1001236c46d784950176113400a8db3003236b422a8c3300862e7c02480790fae1f6c300872d1e124932021c03f1942041c0048db1092a002c6ae80bb00962e247a78423033234dc6da81d91c7a0acc3a3401999c200546d98daf003230cc05f800901f236c200ccce1002a36cc0048db11b5e12540058d5d007e328405d8fab036a34dc0ec80191b4a10645cf804101ce01dc159872480333eac02b8b7d1729005622680091b62002c6ae805108a2113c6198dad00ae3d4c7e98f4f033234dc00c80ef002900660ec803f1942041c6d7800b1aba00246d880190ea63c9478b8cbd02ee0a7429e8db703d61c7c2598dbb054a0aac6d2828d1b4100660ec803f194202ec926401585263692005c00b01e6002c0eb80091b6200fc65080bb002a36b402480190086108c2048b9f1b5e039403b87291979010e6da85970015006605a8019173e00fc65080151b5a01240048db10016125c05d80770e4a1f4403c8daf081203fa00cc00b084603fa00ac0151a6e021c00c81ed017e00246d8800b007e328405d805100c2010407280770e4a1f440a7829d01b2128c95e8dae803300fc65080bb19c210645cf804101ca01dc7fa8724802b002c0048db1007e328429e8bf3017d002e0048db1007e32846db80191b6a002c24a8daf002a2e7c02093fb0e4a3c7c28b925319c100560048db1001612546d7848d012d002e0058dbb008a36ac0ea80191b6a36dc0048db1010600fc650805100a62e7c02080e527f6005439582a305521dec6d2801d008607c4619859d1a6e0a346d9819b17d23cac6d64053801636ec0228dab00b6019c02982a30385019e6db80671b5e018c2a7405b9b6e07ec01f80ed01be03ac6d98c331b4a02140a581f11b95014e0228dab03aa00646da80091b62020c01f8ca100a23ccc40b87cb0eea010c619804b00a60664055844d0b3a36cc20684191b5e4ac46d6405383aa00246d88083102e1dd40218c331e661f2c05d813b0b3a36946d9841900b636b2021c1d5007e328405d8706802b018400a400b808a36ac15881d5003236d40048db1010600fc650800b173e018402080e5002b3bfc9fd400b801636b400c8db50b3a014a005c0451b560ac40ea80191b6a00246d88083007e32842728043173e0054031800b00ce33846d78093089e025e2068db2812700246d8839b007e328402480bb078a1f1c3e687c50e9a10dc097853b0332066c8918d36802b00246d88083003236d40228dab03aa0ac40218b9f002a03b406f80eb1b6630cc6d284251b72016c3e387d125de025a02dc0091b620e6c01f8ca109ca01241e2844d19f500560048db1010607541588043173e0e6c01f8ca109ca012405d8f331f42320c3a587cb1e761dd41e2844d08aa30cc0258b8924ea066413b813b1c7a369400a8f7f27ee3682021c06101ca3bfc0214045803236d46db80091b6200fc650805103ee0114252879d1b42016c6d6804909ca0e6c0498b9f00c2039402187250e4e1ca43e287c9078a115461980850e2236ec61a90f303a2074c29d8d3719c2065c08b83731df1024e01f8ca1003236d402d8dad09ca36dc0048db1017601440498dbb10da1c44619808708aa1d4404ac1091a6d024e01f8ca100b636b40248db703ee014402284a50f3a36840fd80091b620aac0498709010e021469b81c50a1230cc43d845510d1024e2128da51b420aac6d68db90d0e025c97785e522c1016e02280bf01ca00fc65080411b6e07dc0288045094a1e746d080191b6a4fec393873100b630cc0d180911c1e09dc5f18da480b71c9c78287250f1e00fc650804103ee0144252879d1b4202ec0428f2b1f561c4413b81991b764fdc00a812c808b00644968db4803336dc2818daf001236c401f8ca10a0e4af40498ce0802f009c028868d0d0a36945db8dba8027413c39687f50c563112004c013186601146ae803f1942068c00b80091b5a012400c80bb03d211342118135173d004e02d846d1b6601146ae8095002636bc2818018802701146ae805b08da36cc01f8ca1001236b405d80131a6e01fc08481d1033602dc05980af0116014414e80d903ee36ac15883d3055102de247806701da012475f4013816602bc02d846d1b66123c0228d5d01da006404580bb00a207c406c829d0a0e33840e980128167016c2368db3008a02546ae40af80b611b46d980451aba12ac04a405b83d236cc0228d5d001236b400c803f1942016c28185071b5e3384247807901273ac4929405b808a35740f480951b65011602880451866016c250846d098d016e6d980091b5a02ec049872526a6016c5cf4093801236b400c87d11e3e) (ReplayFast.packedGroup 6 0xd4c08341d1822206cc47141cf94562bec5528b591595070e8228692838308e465641bf8d723e1202bcc4300ad068e29985ec80af275c4ec862f13ae06fc429871d0346273402b89d30f0219bc3388e0d13a906fe7b589d88347015c4e985b7034606f630d86e28347015c4e985b718ba273c33489d90452089485284451ed601444e8405793b2068c7b5884d103606f400d80571f76133c1db85cf0b52491a02bc9cf13b206fc00d81bd03463dac42687f9112a015c96a89d119b645da0dfc1bd13b2068c7b5884d139a06fc67289ce837f197440d9262837b27640d18f6b109a206c44a89ab01320b740de89cd0cba27944da8ddb0446089c7c689d4837b276404c82dd112a06f444c832925fa31747d48324837b27644d581a30d7e254c32b89d6834718a44eb41a18cde359a0cfc35f2341067611685ba8173497c05c419b8d862ec20cbc1290ed1064e2b79278831f18a484541778ac632c2008c67d002105d6375831282e718945fe416785ba37f20b0c65924d9057e32c902082b7118c8d941538a6245ba0a7c5c307e905362de8638829714cc6b441419ff6306a09dc52d0ed60ef48974135a3e61bdc7864131897a24ea097c23d1ed504b68068ff9203d04ae17e83d080971fe4401804a823b024c08bc31924f60c72089c3cf121d042e1f1857b0cd613e2084c0d70895041e32d885e8207486437c914281ff0b7419a92d481bb0d5c06e4077a1aa01da07ec5a90b9d03e63388623231503de31585d281e70f748c140e99eaa4892005c6350015038e6ba801a81c31a3c695883b0d3220a206fc56b144503762b986610f6902fe1b68392817717a485640b9910a0d2205bc5bd06c902d664a829a81670ff43688dc10a664b62057c3fd0da2149c7b886af171d02ae0c78aba812f256c64d409581be03846bb4093876e460a042c26306d60d3203bc2390011014e2a484450cca420412089b7014601d43ec826f060d012632b865b009229f432b865b0d7e40dc4258e69151e40542978a7311de014c02b92711509015e46f84ef1431014e32b865b14e61afc81b8855102a212c734884d0ff21db480a852f0dda1bbc501805702522d5c8be40498cb2195c37686ef00920ab4579852f0d7e40dc317884d10a6212c42a876d0f1a39a43af881500a628ac09486731b1608048be868b097e1a0c0b5825110c239b2029c6590cae18bc29790010caa01dc651805307520e9c1d292470616192c55292351fd501de113822306520bbc5528fc316064b84893835b19d22b2a029c6570cb21afc81b90010caa328c01c8037004a170c1da8afb00a3132c4b6404980920144029802b0cae259c71d80538afe262c1c482f51bf1014602480530dda355c42687f91006012c2bf865700a225d44c58077076e13b40918df9071217fa03bc57f131600ac133806785ea00aa028c84d0ff215fc3768051024613a427684c9076e49fc3f1844100b70bd46514051909a1fe405386ed126e423c2bf8bdf128a2f2c6aa404b89960fba024c04b00a2014c6ab884d109621543b687f91cd2205402480578cb2195c32d86ed0dde015c51e81291b16080488681b1008e05d439c87cf09d20e741e340578d7e1b74846812b00ad012632b8d57109639a442687f90cb227ac35f905d211a012402bc6731a4a3312029c65717e1014632b89e3161e28d45f886bf206e215440a8c0e8097195c028804b024e18bc56a8d4f17e21b9c1af92d51559014632b81270c5e274c6a7805117e21b9a028c35f25aa271a025c6ed0a5e01446ab884d0ff213a434e804a80a314bc32b8123025218bc09386e7143e0d7c96a8a10809714bc768884d0ff2195c37684c900960edc2768123025218bc0938d55116e1b9c50f85830b7a0d7c89692d51579012e264852f1da2215440a86ed218501163608e890bdd010e50a867114250106050829a807f170c0a9401fa53a2f1a00cd0d50011004e009860d207216e2009c013042200642f183fd1a1a0be45dd801f010e0224042808b004e31345e28ddd1c42385c6a580dd262212543eb8f2f0c023104684831b1c16076c9d3401f803216d4108873f1a19006686a8fb1019216e200ac6f523761e841c84013966e004c0278e97017a0f3c34f4013809e2cdc203841d07ba0f6420c804d0c1a002c8028e971ffe400c0098245002a0e341ad85f72216388c2cc824a802b1764122939d018a177c17a80151ee9005e75a851e802b007c6a48d61149627dc100824a802717640278e97273a03140619003200a177c26d8037005e00d40268f7500260bd46a4887f04521ad4836818d199e14640878015002e304c3128a4e802f366c6e94015803e307c6428e568027057c9658e28801714dc366800b0026008426d92d902321ad42ec84288027002c36685371d4a1bd400980151af6228c3d185e0802b14dc3748013009e3a5c060832b02a9004e00585370d9a004c21783d90862129426380bd114621142888ea68027002c29b842f079e1ba428f832b20121a7a005c5371d4a1bdc366800b002642fc699832d0f29004e75286f507f60ff459b85b720363dd2005c5370dd21b342878be1166d002600580091b6d002e00c8dad002a100400982748013002c6ae8017089a00646d68015080236cc0048db108a230cc02b80bb02be2e7c0748f4f1a6e10146dc8027091a))))) (q (q (q (ReplayFast.packedGroup 6 0x54611489c28097012c50388111a75020e458815109aa27d404180e482a304f42998cfc81cb270c0a885331a360edc072415193c227a41de80e593c219844fd8b83059e18ac8f440e38fc6029c2bf88b1088600ac7a380cf844602561c48bc08107089c11181a28103039404a8c2e80ff162433b910480fb1afc0fe858b1ed901ee332843f19be192a01fc07f00fa00fc0bf807b131d01fe01f817f044a3fdc0978d0d034901f60bf803f206e1afc0bf407b825e006a01fc84d10361db43cd8803007e033c03f808300f636544c0407b82fe263c00d92fd01c6250403d807d0102054401a8223120229cc47b8353050d05460bf898f00364b5409192fd00f601fc03e822f076206e437786ed0cba06bc4ac8151119d033e4258e69109e05fc35b807b0102033c11488f7035a26044338d8d12b20c64467830d03bf3c4434f41ad85be05fc0418918819f250442688030f621e6c03f808300fa020411488f706a60cf414386a50dda19842a2895907ca260201fc03f109a033c0bf801b0f6206b448981f103be24d20f8c07f010232e20efc84b1cd209ac0bf86c319d20d6c38083810cde4d2c0d241ad8452033e0bf801b035a23b4426880300fe020c0678d9511d1033e4258e69109a1fa40678cc911c1033e2db817f155615dc183866f057e3ce40c591ad019d00fe426881b007e195c0ef81b982fe08f403d807f010601f497e832905ba4b541118ddb0b9a06942d486d30d6a07946a28c490372245a0f2c6d3243e0c2401d41df8b8e05fc03f807d0102038c97e832925aa42f461d8d3d133206e477e403f909a01ec62d879b00fa020414192d505ba0ca497e807b11da438c111890d1f8623cc01f41ad909a1e6c03e8081050506a616f826b0cce358c67b854b06b63014327414d8d7243ea04dc5831bed007604d80a1029a192c3288269003a04920d3c2a70cce09ac517417f988622bc0bf8c43130e158403f808300fa36544058773034e25bc0178ce511fa23541ab82010359069e0bf8c43130e01fc0418d95101221d440287fb0b0e158403e86bb099614b427488310246055c0b192d5124a4a147df86c706b6251c37f8cd7219219bc9838795034e0bec11c882d25e606920d3cc09200a2dd20bfcc43034e2354041807d02fe25742b589a51a7e1fb442081df132613544b786bb045223f4186810702c2251c30d83110351077e0bf895d00fa069c46a89a5097a15ac3158ce512de0ef4497417f834e235403d85490316237c03a87e5060e0afc0bf887d00a5069e03d8083010206640d388fd03be269411489930c5611140c481a50c6e001c3388ded0c8a39420efc199034e23f40ef895d134a0794114899283cb020c03e8d3f0fda21043f5856d0d7218ac3db878106aa19bc3388947193606920efc1df12ba19644d241df934a195c5698992834f069c32d89a4834f0d5c2b6807f00fa069c4b786bb0de61dcc0d78129115d069e2b6807f00fa15d44578201035a1dcc37986b924c2264a0a8c07b00fa029c114823d0dae4bf496a8329026631344688636826b11343308c691525040609a801b1756054400d812f109a04d4080865f04ee1adc7b082dd1aea2e0466a8f4b1459054662e81358442197c13b85c7003608f436a92d506524bf44ed92ff02461a9c117835b042e04d47b0835319b61b7c73d884d0d421fe42748ad702970ff47384135847a088432f8e46824315fc3328c290912028c0fc41018332026411e83570cbe453487c82210abe026411e869b0db6213440d925b0ba503f63ca81de81a319c406840b5871a46ec05a40b398e22e5a034d32318f500be0f88069005e3fec6e086ca80d304046638b810a66088c45480b304d60994148828b03e2435408083cd1722482c37b86f919ca3174267883d07be00ec03483dd076e265c09a863726461b646658d350d5204840a883770b260e4c28e900307d2052c12284e30d8a079407e8c7b103220345b18b53192e08e40d38a1683cb2b0457481cf83c62cca0a5c01b0d7e1b6c426881b029607940e78531040907964e982ad03c908167268c6308a2394a0a5c9f1165e14c46b041358a66265c059810100d20f7431b86d91a2902ce1118101079a2e4490586f9099e0f7c01d85331152339462e81f7016604d43218f950d523d6428e939d07f6226c61841358a66088c454806902020f7462e91690c6e1b62059d20b0df20f3462e81f70a6604d42028d7b226205449738f590c9d01a629981010802384c6728fab07be0f3462e81f1099e088c4548e8d0296482c17b86f9114a00ec0598069040a44ac0fb864b04ca305a102ce8f187d02ce0598e8f19e1052e2998223020207c426788d318fe4de465d40179fce4c1400b4101a1b61be40a5832318f21bdc29982f5174646546b2884907ee0404215414b83e2052c2998c5d1ffe265c16b88dd191610ba075c03901d504867508f41024103ae33385c504d207da072c0e501d62ed20fcc08b06b107de3268ff30ca107c60f892d483eb3ff4303864e83e3133c92382270cce04dc0a641ef880e107496c41eb83d62c520f6c5ab0c4226420f5c52d13dd07a65d38bf083cf22141a541e59246271c0f189f283271dac350819283c70d7c1c041df869e0c3c1a641dd823244520edcfc5017d07661ad838083af0ef48f0819283a7187c9a79350820f) (ReplayFast.packedGroup 6 0x196c1eb8c22855b01f435f86b7016628f481b862f109e1b8457d8d811c8e317402442a39ff61afc0598229206e18bc42688530f361c740378a010c5e1afc81b884d0f36214c38e806f104a213c112822d04521adc3708a7122520544543810b0ce229ec8f389bb0d421042115c5f30be21bf475b407d8d6e02cc59282290cc616dc5448a4100fa2bfc646866101cb045c0498e4680fb25f4520822915120c7c55c8225045a16dc7fd844d225206f40a8810b13be2ca47b58b1300fe01f4295823910aa3e4c4f68815059203bc1158d8a8167039415182df18860ab41ab82b1164e2a1418f8ce904d641848b98d6306b60de41bd8ef7204a448c80289eb18322d945af861b08423f8c059868916490ac615180e520c20ac462182a3055a0c7c55d835715160b7c02b866719d209ac8b98d6306b60db41bd80fd0e7a2cb4904877d07022e1412282b3a06a326a158c2a301ca41841948098855b310c15180e5147a290c155c31f01310a8e15583550546310c57142a385560d540728add12660a8c37786bf013218b496a92fd044639f47b085a915be199c11b81e506b6300c32542ab8546039437788c5147a310c521809905ba4bf41118f611f1a28fa072c0e504520a8e1518a0106aa2992151c35306ae2872072c229054635d450782b1055a290c155823901c90ac61518229140229041678d75141e1bbc0cd80f91c5a19bc1558c55225218c430942a384521bbc1ab8d7514ae0ac45458e2d151201cc30682aa80e71b1c11c80f90efe0b444dd8073008b3fdc42587a510a61c7411c86270d8e44b433882cb2312124402282a30d4616cc125830485631b5c1ab8c4315150ab615683570c662a2a156c63314850aae5438357147d074619492d525fa195481181d10b7a01d40878b8c83a31954811822303a108de811822306524b5497e82dd121a31b403a41f586520b740e886af03ea08da0e8d2fd03a10aa66699348854f188c72e42a38b620112077c0ef0406169a14fd30726910a760f986710bed0a567d1842c851f09949289024809714b4025428d8af219b405384410796121a145c26b050f0b7c66b834f05070d6c0b78f688097161c025427d847220ec3c5825084f3060403a406f80de359a13ac273045a3f0a044c089011638e20e9c6d70a56074a121c1e1048509be11c8d5884bb0974605426d8cae3d82133c5871f790986269903e84bf06146f1857917a9096e32c8c88807f00fc6f5424f807e1c52125c03f0dc9090e01f8e2e845700fc7e5421d807e1d1210dc03f0e81086601f8816842b00fc7994211807e1c3a102c03f0e2d004e318801283fb0b7411682250baa40e4486412d8daa0b7409641f9899e407a0f8c03903a30b7448641ad971e16d411741a5848e0b4c10d90b483474d241224189a49e0b7c02c81d1217a0d3a0b3ca4916b22ba20a8c4431a0104de5b08cd6826318946b3410782622bea072c32f0c66006205fc36d02fa02fc0e381c925923e041a640e38d8e43d200bd0391b7a04dc724813f0b760f7462e853302ce253434f83f723ae005c21591d909423c2c2c9851e812f041c3f68d3e810709ac2de8097034e486a02bc08313c2038c4fa86b900ae270c07289b124e627ea02bc1511396088c02b824525fa0b744588f8c82a3015c12282f902a205fe3378cd882a305fc12786c701c627d44fd862b0106278432e8b831121015e07185e32136038c4fa817f00ae0d7c4e582dd06521b548ac89fa81c7020c4f0817f00ae22c411489c30cc20d4c4fd80e3048a412c3128d67106e1c747348cf31cb627a462589ca81c718c411489c313f60b3c0bf805706a6020c4f086611162089407189e90d7615bc67992731cf21d9c4d88257051242ec5ec8b37011a421c910884481c718c411685330cd613da041c0e313ea05444fd80e313ea44a41228625209605fc02b808313620d5432d8d67107232644f48533064d038e04189b113f61ae431580e313860b3c3c882450b7a06b468740e393f6195c35c817f00ae020c4d88355116206b442f83f31012091462e818913d2252c4f740839162068c19480831c76038a041c9fb03460ca40d289f50c56195c97e808313d21aec0bf8057138608bc1a98217035a06e20d2c17f116208a485588868347020c4f486bb13f605fc02b81a3225208a40d682452096270c31283531535068e4e581a313de05fc127808313d21aec4fd805713ea195c31581a513860d4c84d85bd045606e20d2c9cb034627bc2bf8876834705fc02b82db049e1b1c04189e90d7627ec29d8563099619948ff9285200e21bc2d4880302ee10d4680864b13ea19bc32b862b134622446af89c282ff068c0d2866502fe27d44fd89c30f2209142de82cf0c561ae44588bed1aea272c0d68d0f1362020c2bf818b1b0e27a44f78b791d963d6c0b7837506b63da20dcc2cf0e162a6a0d6d0dd010608820d2c17f13ea270c4fd82cf0d7227845d480e51361068e0bf82df19ee199c1ad8223044e3f0c84d417f82a2198c16f8d1913f6068c4f0817f048a412c31282cf0d2220e441b879b1cd23e5c88d89b10b0630448ff41a393f608a44e181a313620b3c2db82df1aea437468086e32252272c77884450c3609148ff8fa31a1e08e45a341a38cd20b7c458822d1b0e34041ec8225088610fc69488930f3a02e20bfc9fb0cb6)) (q (ReplayFast.packedGroup 6 0x2bfc13f80b3052a0262059c58b042a3cbc11580790742119204ccf6d02c632aa041c663207215fc0a88d2680cf0084005804704520cc40338f6b109a40e4041857f02a237d489482250f62002c35b84d5110e01ac11083890652071c0b7809910563d7c52b865b15710266377835315122a1c0398a568107011c010800b04520cc40338f6b10a61c7442686630106044c26a822101220d4c5448a711fae2a1a048c6b7057620aa041c5b70cc607dc79c810917b1019e2db866323060f641e780b703ed011e592804715ba002c0338a8512ea008435f80b30c5e4a3c167866f0ce23b2459184b5097a16f457d8e372592199485785ad26ce09cc9224067808e2b744ba80210d7e002c59290370c5e214c42588251cd235d4333826b156a486404185c9135a24a45914047964a008435f9037109639a433988530e3a21343f4862f00ce09dc4b9800b0332199c04c8afb22f6154c25e878102be4624337867505a22c8c615843508c220d40238091076e1cbc0e18219161e162c2959164813325d4199800a80cf008435f86b700162a141a98b25206e02cc317928f059e21344158671020e0884591866517562ad47b5884d0f6239bc04c83388043002c0108ce5162900860338b2700422c041de810b01d2019c593802116022a2c40d8839165a48240b040e981d24a640748223044e0b7c0338b27165a4b5c908824481d303a41228223044e047416e9210821700845808067164e1974085411d9576019c5938021160200bc58a83bd0cba047440c810a823b2b8c1af82db0d8e089c11180e9048a262473487a50e020c0433782311b264842074c02f15c600845808067164e19743108ddb10321e943648abb0b562c5496a812303d6317a033c22900cd02de10980e880cf2cb4545806715c60d4c0108847160245e405b87b70fd61c745ec8435106a0edc59b861b02c102de00586bb09aa2c52033c5b70cc600844c4806704e602dc089890f07c2229a05bcb2d048a19c454582cf0262189441d878b1aea207412840678b6e198c08690bb03ee044c9af8cd680432cb40058021164e08a4545865b131216dc89481510dc6091430d82cf0ce21a4441d878b04a2207419488868043002c0338ae3016e1bd4010811f1a5204740a0411f8986254208ec06715c602dc37a800b004234a44c488848043195c010881b076e042e90485d280cf008440d865702162a2c0059209014e19942e685d30b520edc147806682171994010879b1036195c4c4800b13460d4c7439209059e1e44140904d0512091412b83b7011a4d24694895b0442081c09e81488043482441c865700160084085866d20aa12d434780a304ca019e03385a482172a2c01088390cae171c005857f1ace0b3c34a84b50cca028c7a38edd0eb100860108ae3076e047412b810b15160d4c82688230501042e08e82571072042c0108ae30cae002c120864904d205ac33882450016090422180a7076e15fc4c4805d117a174c40c87af023e2aec16d835f067e05bc38981ca823f1b4c45a921f023e072a0b5c11d001609a441c810b04821924221802115c621bc4c4819f157601745bf411d9072195c005811d1516029c336829b058e028c348411d907219940518bce82170edc32b84b51d1a1a3c689866f001e091207fc2072265028e33786710345008605b86f5001620e432b857f01fe008c01085ad18d6028c5ea805d096a0a840be84870d1e232c337867104e2068a07fc0b70dea002c41c85c7131203fc54590bd0d560bac1a7818106ce3cc207fc0b70dea195c4c4800b014e09ac86986ab058e0bac3488d630cde092205bd2c9001502ce32b865b1509026633780b680fb196c32c8a708017310c0054049965201dc55c400b801601240598b2714861ae48ba8099160219743db87b5103e1fec07f802f162a482403e805681ff012404c8b0100162c9c5218a8b10c62cb204cc04922ea002c59386b901660264545865f03da09142de920903722cb204cc04900162c9c04c8277089a01248ba800b164e260c52180b3005e2c5402b80f98d721bcc3b987b50ff61ea43ae82010a5a04a40d5889d25da18240b6816b0e6a06c40f083c307761a94266883f0e661cbc79282110ec23104119817b06be0c0204cc657165901f60948192801708a402480b300162a2c5218b2d002e0b3c7728b150d7629bc122912917522c02024c0ff01f2012403e80b302162b8408e809915722c9442b82a2823b2a24332902324ee197c62d8b24821703e4332902301fe012403e86bf0166308c32b865b14ca2a142db9129150e078c39f8a5681ff03fc07c811d044a08b4024807d215640e40858220823b083c07c40ff8092040415640f980921afc05982bf023a15946488c2d059e18bc81b80f91d922134429879b0e3a35b4037894f15fa2bc463a80ff0131047615f80490d7e1adc05992771c8e02646118b2515122bfc52086630b6e047215fc04901660aee37686bf0572487432d8a70857348f454442b185ba0aae11382232421083e62e88ea809308a413b807d0d7e02cc1558099156a2b7451e8d8105b60d7c42b802f161e14ac3c18e631baa39b4426884b0b121ec43d283390602012410742ab8166074493b822118ba20f203ec2ab00f90ab62b28c5d21f90a8e8948b2880fb1afc059807d063e0ab411482a314ae) (q (ReplayFast.packedGroup 6 0x213440d823d05f2171c36b92fd06524bfc11790bd1e6a174c004820d042e09746ee8637016a1e143ed8969047a377409788530e3a063c6ef85150bfa376205ac12f109a206c79a88530e3a1e3411e82f904760b2c08f912080fb040400d812f109a206c11e85c70dae23e46ba8a6b25fa0ca47ae822f217a01d403e86371526376c81789fd01a60dbc245860e80fb23e497e8f5d00ea01f204cc65d24c500e62be8c5d09f617b401c85c5013102c629585a0812f088464481d31eed01665908c5f1619014e6bb8dfb176a24c467c401d80ae016400e800b00a629240b3819715822c6c047c6d525fa02da029c01d0906339402983291582016457482db06be1b1c00e800b1636158c0a9808e80a700740058ce51636158c02c8ae9132a054c0298ca309b2170c9238ac10d8e0d7c16d808f8e3636640ab8edf2065007600e8a4900b22ba44ca84d7011e2b0436a924705ba0ca497e821701d2407c02b8b1b1c0e3a8c19281d10ae202bc969815323c5023e02c8ae9011e073c122408f80b22ba416d835f0d8e135c00e8a490da20ff402b91710402023c2c1915319e2149c2948b1b028604a43d58302811f1b1c38d8d99010b050c907407785f201da02cc0590162021203bc0770489016602c808580ae023c672815300a602140b6408f80ae292404b808e8163007404740978016065c0178b1a811f015c04b808f00a615d4905408f812e2a4459982cf205a29241ab800b23ba159c12b90bd011e39e402e90731c0d025e548902d14920b7c02b81230162267412b808f18ba025a047ca9116660b3c8168a4906ae2c1c8a8808f050a2cec59e83791f8a064486440b196662a448168a4906ae015c8b8820100a613442ba8c5d01622c1c04784bd087606c47598ebb0ee62cfc3794059932a007416f80b5249e01641118a290782358a05ac329003a292402b8201132a088c1138e2d076202d4674866704d60dec1bc877d19e902d616f82b30c6d007600e8ce500a627d200ec579003a262a036d32319da239a00ec01d132a02d416a82d71205007603686f5003901b607f8ce516662c1c25e856b06520df45608057232e1b1c0a98ae906be078c944806d048900764ca8ca3006e1374224922d003902d637a810315d2265491082230536089c01d83b1016a0e241c1900302d62b04983835f1bdd05ae932844903e902d64ca8223044e0ec4910803b053615e40e681c905ea02d4932899b10ca345207fc579132a029c14680ff04462f0207fd37f132a0e24059c28d1945026e183800a811b05bc12b8a771229014e548808d00a6292463b8097963604a4100835702a615a4703819703461bcc00585830ee645547cd4053812e014c5744097811a03fc059405398ee02340a98b1b0ad2381c548833106a61994029800b09062b1a029cb1b0ad2381c0a98995088a026c6f384b500a502368498b07163615a47038a91011a2924047835710250236599816b1c0e424c0cd8ae9163615a45488583090615e4699816f1fa22b0436a83530f6a1fec42187af1bee10d45838153012e2e4c04681fb1a92048c27486a502d20cea0b5d093160e054c58d85691c0e2a440d18a4902d6002c0c9835301fe2ba20b5ca911c0e2c6c2b481532126068c5248b0702d62ba41a988b31665068e1ab91808337160c60884828327132c2b4845281ff054c58d8193160e4b2407f8d7502462b0492782870712425485e41939666161c8728811101e200c7348d7523522b040b791cd1db505b65998b07097a088458d81030016120c2658c3714ba10d412285bd0615040e4ca81850af209ac1a68103120a22120b5c185132a3c4475e806b04bd03fe0a982211636265433292c9031635d40058ac116d60a1c25a93670b9616b41be8374810b4b242bf899502d6029c00580ff030a02148a1898501b20e0c21e829882d7088458d8197009629220b4c35b13b5047e15282af04a104762b08e73230a1682085c271017104267128bc302d23612083c6af0e0903a636a8c4b016f00bc0fc40b38316002a04cc21303ed02462bb800a80e7219c6c64067888e48ea024c0351c31011e3318eeb053d00ae17888ac8017310c00540218b7a43bc8d5867f21c1002e02380490b56008400d826d025e213440d823d0b8e3d842e7865f076e2a24194800b00561632024c021008e006c033804905ba4bf411192111651012601080470036171c97e822f042e01f402440678042011c00d85c700ce01cc041d2fd00fa1704117407d8da64bf44ed900d06b6052a039c04700420ac400d40678042011c35f800b12f6012432b801b047a0b7496a805b11124742024c021008e040454340478042011c11490390b6e019c02480731aea29945ec928f045a089496a867103ca2b7a039c049008e08a4010807d1ed601cc4298a570e3a4a3c0b08671154644a455b407d809218bc0104073808e008411280731ed6214c38e804900ce002c2db8663207208a46868adf150e361c0cd81610cde2bf456783d91a5101ce02380210bc60124338806704521afc0058bb1047229940398019045a020c03e404980160084023822900ce16dc33186bf15122b844be84d5045a089416f8d7504422c4c0f989ed1c5a2ae4768884d10a6212c7e187e90ff21e3441287a516520124313823900fe0bd47c9825305920b3404180910572) (ReplayFast.packedGroup 6 0x198c2db822900c23fdc42588551cd220540158c5d000e002c02881572666161c338829d1dd2279a015c083000608a40308ff710a61c74313802b00860124724816b008a3342024c0030452018435f8ff70056010c429871d0c4e20f47bb8045917e3f5c6884043954e215c8da402b800608a40308225045a16dc3319039005600ec42283b5029e002c0379039044a211401d82df04c201147d1924f210a059a015c003045a40e401b802b008a0122015c00300861774082803705be0cc404180611fee212c3d2862721aa089411685b70cc640e403380c501b634d4225853b122200ac0c6835b054e2f6c7f185d7093e19e4031858b00f2086c27f851b1e36333c0bd82f51a8d018e031806505fe247203cc18d0a760414198821b043a3c6c3ed817b010217ac03c8d388103063416f8d431aa60bd491c8cce80cf000c1148061030e0b7c2db86632072029406c8067001601be7fb884b1cd2213435b805102ae46e49b293330ce22a02028cff700a228e48cf89fe8087061c082803705be000c11491510106018431390d5044a08b42db8663166e0f740218fe7014a01bc16c86fb1be62d4c105837d05ea33d4040824d1bae2dc45b1879903aa306478340a581ae042a021c08302d60edc7fb884b0f4a21343fc884f0c4e1afc35b80c501b63dd4015835b054e2f6c7f185d7093e19e402180a50d4a47dc54080dd15ed02967fb884b0f4a21343fc80a525da3b3c55840a59392090c6474043808628e411c90ce80df000c59b83dd030e40e406c858100cf063403384470ab9018600185b70cc6020c030806f18ba001c081800b1ed6213c0528051146d029611086b71c6a055c58e406f80c2000c04186bf014a2c24516862f206e0d5c42688530f361c7403740a580c2000c11485b70cc6020c35b8135014a05ac05b835701c902de0418003045204d403086bf190a292c16784bd1d910296030808300061adc0798f6b10a6213c38e80dd02c2292a030c0030452020c35f8a93140a40dc42a881500c229d45b789be80c3020c0018229140a16dc62e800714fe055c005404585ea36f2001c003005e011202fd12d016d01160018667204601147fb884b1cd2020c35f805f00c209ac16f8ce903523954113822312c5018600180451fee212c734805f0c4e029403040b79fee214c38e8627003601fc42b8abe814b199c811801b016e02941d88bf11aaa1b9c2c1912d02310186022806104423fdc429871d0c4e1afc00d807f10ae0d545528e6104b62afa03fcae71fae2b2a030c01b1422215c50f405f8036002c831858706b644b46748118808b000c017801b01062af452280030dae2c5c9808d5710aa205400d808302ae002c0228b03165e020c00d84bd1b1627c2022c08300361b5c0938ae526461c8a001c083264a000c62e822101061afc00d86d7008a2a34671930123462cba022c01b1ed6215440a800318ba2fc400c80451406467c52340458a7e303c0804019803626f48cf89f28007006c8b580830006189c5468b0319c619846a6853113e1000e539801b01063dac429878d109a454486a8f5d22d6017c7238ce300fe08e400c8f9304a60bd40308e0501ce000c50189bd0a7e14c4022858b040a047c1b18e6c8007006c35b936504fe26bc001815902c630248098c2080bf020c35f801b14b22af45528a1119de189c330805e81d7186c0104083829603ac0c7801b010616f43688a730042186c0cd916b03860b7c72086b509ae2fc40c841c380363dba0cdc18f01d6006c04183fd0da232dc1108bf11aae215440a819109ae32d42bc901f0b0637846354191831e03ac041802107fa1b442de800b0322161c42e4191a01a2f4c3ad414b8296199407586d1031e0ff41c3866f18ba0644295801b16324a3c53e41918296199407586d107fa0e1c3378d57109639a4735858317fe4ccc005414b831e020c07585bd05be070c044834f21924c1c1ad86d1029502262de80890022066c06c887d0cca0b7c36883fd222a1ad426b81911dce06c40aa88a31dee106c30a41c38106199416f819b002216f404480eb0182411c649892104e64c1c0ed86f71f1a4bc41ed80550c8e121a0d8c6650b5a172c1ba419b8b7a022406180d304e21d5a075c5bd2702066c0dd80ea8337020c66c866f033618bc0758f6b109639a488293330b06002c2228cea8337063c00d808307fa1b440758c5d0b7a046458c8e710a564c1c3df8e6c82332b9c1af8abe81d703ac04185bd0da2135c1fe8ea70d6a064c89a92f10c3619bc7b385bd0da2135c35a8ea707fa4e046758527089204645a840eb810616f400580eb032646ac978861b0cde161c88241938b7a4c1c11f867f0e31020e16e85bd033602240418223032506ae2de80890186034c13287568337066c041c18f0105066e2de8943270203ac0c9c2271219063e11690390cc6044e089822510fe3e320b6c2251a1905ae73b8c1d251e315a0b3c5330a3d033e00d8a4725a22c12059c579014e4dfc059828d019d055e2958d5710aa205442688030ff2255a0a9c30d2072077a081c3d9230504062c180ff97fe002a049c8e50126166a03ece2b1169006e00d807d0cce408c097884d103608f416e92fd044603fc0e885cc81ff16a448640e987961f8c1d9802503e102de13487b8816b1aa4003407d80fa195c080801b025e)))) (q (q (ReplayFast.packedGroup 6 0x1bec07a829700290666315801c832314f469685971a8d063e04881850311063629d8592831714ec777400b8aae002a0c4c5590015061e2ad800a830b11140054183888e002a0bdc449001505e6220800a82d7163c00541698b22002a0b3c1850015057e26e800a82af137c00541538af2002a0a7c5750015052e26b800a827b0b040d241358cba075a097d03918dd02fe10380be81fb380407e40a581860292023c04721a904ae3339022824f195c8f44125a31e282a019c0330bf1047e7fd81ba823b035c873411b81461c0208cc0ef03b204aa085cc2b01dd02be0578c5d04410416032835f00a1040e2c384fc80b3065c02b40038006016203bc00300ed0076001801c8147000c05140ab800602aa02bc00300ad03ce0018ba081df000c12240ed80062eca073c003238d03960018d2e81bf000c81d40dd800644e206dc00309c5033e0018c76816f000c83840b5800625e2059c003212502c60018602815f000c8b640978006235a049c00311f5020e00189a68103000c4d0407f80062be203cc003155101ce0018a7880e3000c586406f800628c2035c003149d019e0018a0880cb000c559406380062a0a030c003152d017e00188fe80bb000c568405b800629b202ac00315dd014e0018a9e80a3000c56d404f80062522024c00314bd01160018ac48087000c51240418006285a01fc003147500f60018b2080572004734911f1db5006e2c180ae8033000c1de822900390036824800a800f01d40d34003800e08a4001801b001a07a409e8bf0801b006404186d726463dac4258e69001a000c00d802b00162ee49999113007a19c425e8b1718ba2c0a01ecb1917560462015c01901061b5c9918f6b10aa205400380030036088c1138667204602cc672812515e643c458c401981061b5c00c93231ed6215440a80070cce1bdc001852b0ad200ac0058227044604942c180b1220a07ec337899b0266060c0e3402b9aae215440a884d10061fe400c86f7000640442c384cb0246047200cc019000e000c113866720460b7496a813300b601d48e840198106001c3338003174a006c5f88d57109639a478c800b001a0064572923f15790066003866700064dfc78c800b001a161c02f4007800e00ac00d8019157e0064003808300362cbc00c8007001a006c42b8ae680330064003802b001a020c00d8a671519006604186bf001a006c003865b233e2b941a98019012d001e0068003207216dc5ec8435000e15fc85581bd07ca4b247b5800b109a200c112888700d60e240e3816f1b29001e00184d5000e00fc041803d1ed6214c38e802b00862a040208a7e80870034041835315322b645cc8ad6800f00fc041803d1ed6214c38e86bf001a010c1a9800702c22ec43388acc800f000c006852b007a3dac42a881510a61e3442687f917b240e400380398072002a021c03f005600340418043153a48c453540438442000c041803d1ed6215440a884b0f4a39a4429871d00561afc00681990082296c5348a7511e20b6c1ae835f0a5619cc91b815f01be0c0481883bf077203bc119824a8083003433880410f022982020c02b0f02489a01fc221010600f4015800d007e33440218c68807f00f4015800d007e010c723403f81062c2409a8e46807b003404186270c5e319c44180f317a22bac58e86610ad60d4c0494007977242348898cc5119a113c003402b8032020c36b802b0c6e4bf4194823d00362fc40968e2680731124186869e80333394001400d85be000c0069039010600fc005803d0cc614a401c8bd100323daa01fc00d000608a40c58152807b00346ab82df0033212c734884f123210d427a8c54801b000c04186d71aea003499186371ed6214c3c6803d058e3f147ae825502aa01c400c803f07aa06240ae403f85ea0e145c2403d801a000c00c8d871ff6006c04186d726463dac42a88150c6e35d47ae8bed1c5a055401e8273217a3b74035804f1b9e30640f4800b03f6233201ec003001a361c6ba8f5d02aa38b400c8ffb01061b5c31b932319ae0dac01e807502363f7437a86f911b60dec17a81cd24ea2e1200cc083003600644f8403d800600346c38d751eba055471680830dae18dc9918199003600f402a813900ba013c5a9924f03d22d8c1bd8cf500a62e1470e8777059e27ca006c26b0cce000c0cc80830dae4c8c31b90231ed6214c3c69219001a010416f8d63014a09e4937400d84d609dc16382d50526094412a836906f205e46ee4007891a07542cc80ed220a1fc408f800d007d000e0018007005740e462d40078036001c001812f109e1adc6ba802b0caa199c022402b8036000c6ba8007025e213c35b802b14e6011668e916b0f6900ae0018d750106001c0e8823706b6006c09788530e3a213411e86b722d620ac0158355019e0a9c522402b80fe2b92003c083000e000c332902318ba0ca419240078cca408c62e8003025e212c734884d0106006c35b800706423354110882b005601cc89e402b8106001c0018c5d0cca408c0058c5b00362c5c0ab8a44800f19948118003025e212c73480830056001c03984450aee02d435785550b0605a43e1402b800604bc4258e69001600ac33893328057002c62e801b005616dc0228a468057002c332902318ba000c0158050808b055c58c402b8016006c0ab873f1631000e04186d70006) (q (ReplayFast.packedGroup 6 0x1a94033804104721e240ac830480df015c2968020808f02cc00e85ab1c0e3aa2017c07306ae01ba010c03f06ae018a00bc07b0a66008426788d3008e00bc62e80dd0a6600840778017003a4c8c2d58ed9015e022405b86710f2201cc0b98048811300742d5909080f714cc6bf814f099e484c6d48dbd005e011c010807b0da2481a03dc01d0d7202bc1ef83b718ba037407793231a623d7413d881f198e1edc85e80b500d32d5498a834e80bf007403480ee808f14e436684cf008e04fc017901e808f14d46d485390d9a133c01792068043005c047401f82ee150c0b8803e801b12f401e40038006198c002c003001a15fc002818102a247ea00ac0bd0a5a015a006c021001a005400f84cb0ac6000c02380450b0e0b7c02f802b03e6186c3fb8a5480bf00342c38021008a005400f84cb0ac6000c16f802b00ae07cc3c387f7101e40cc466908d02c60edc129890f047203ba023c021001a005400f84cb0ac6017c167804700f601e42c382df0056015c0ad87870fee203c81988a11199011e0018021008e18940d2407b8006005400f800d00ae158c29684bd017900868a782e500f64744010407b8302408c0ce800280430604811869f0005005600b8003800615fc3328005204605f40c0801505be029443e81b10b5a0d147a84015800e35d4001857f0cca00140be80888007015c0038d7500be000c16f8d8719ca088400a807b013a16f436881a70d6a1324010807f017602c2010c2df0b7a1b4435a84c919ca088402f802100ca039c01e858702c202fe0158836813b007407780bf013a00f425e8266817f1e4403840bb85be16f436881a70d6a052c0108079050e18f49ac402185be16f436886b502960ff400e8e2d004237c430d80bb0a3d027600e80ef264616ac09d4015800e35d402b800319ca088416f8d871ff6007437c8153003e132c00a8f5d05ea055404e81b701620ef405f93230c6e04d47c481651b1d02fe00e86d105520ff4010895b1146186c05dc5291f1102c600e805f00e22fbc03c85870f2200ac077883703420aa204ec2df069e31cc76e81c4802b001c5f69066800735d4001801501de4c8c31b8c871c4e002476c82391389000e2948007003a005407793230b56493c9b383d50246335c4dc8002802b015c0038d75002a1be437b815320460aa433f867d02d600a40ed93af031a0b8c04e8152802b16f46ba8015001a0014811817d0552256c33e820901620d0c1a29203236e1942058c1370719005600a924f000e06cc75e8ecc802b1bd405f8057000e35d41ca801503363f6407d81c902ce1e540c6809d8b0e341a045c67101dd01ee0b382df0c3a0d3a02fc09d096a001c05d808b00f6018c6ba804900be02c42bf81b10506001204ec007011602ec2c3807b0442018c04e80730afe00140b791a9100620445fd859e813b001c05d808b00f60884031809d003a018497180bd8b0e471452e83b702810276003808b0b0e01ec04e40bb8116161c003807b0116199403980b10cc6007404ec063077a088497191c48117001c0068663003a01ec031866500e60ef40a980b10caa059c1108d750092052c00581870b0610d4320845f069a3b0c3f3407b800e01846ba8049196e04940ec80ee803f00f403d801f01dd01ee03d84350b7a0b7c0068587007a35d403286c70da20ff435a84c91236202443a86ff0cde44ec051407b800e16f40068587007a018c325866f1aea019436386ff10e61c745e78d67003a186c097401f801a161c00380630ce2446c439871d026100463378671086a042a006c167001900168a7800702ae3af481186fb000a0314045809d038e2f9449e8011048e0b7c1a58b7b0022015c7d2801f0d5206a403d842d0a3e340420d841d2646057200fc0571f4a23cc00880ef01aa02f435a82c507f6007c05d81ef08fd02f603a803b019a0e9c03d409d8df6022c06a914f07060d2c4e086b30d5a1ac40d48fe50c95022e06a80c5229e001c21f84a9095624f41c1834b1382417a002d14f000e055c75e800d204605ac0e48be50116329c00280c1013a03c48db85c307560e9421582df06960d3c5bd86471f8648e4077813d00ae007e6858009003e17ac6818cfe800b3af400280ad03ce0bb4090408b801a022c6c3818c8117055c811816b038e2f940e4914f1d7a022c06080f501e243245bd88f302ae32cc1a08be5038e3af481180bd021e015c7e180ef1f3e34d409e8d0b0d52002480785e702b902f606680751a6a192c2fd860b1be5022e81181571b0e0362006c153001a022c05e80c70192032c4558106801b054c37d8157001a060c08381870966286a0abc271069e0d343589360801b054c0af8ebd02d607240e38be511260bac01d834f001a055c0878d6b030e015c0788649243e14141be835082d7081c6bc415f82be05ec0c340079ade060404382df044e001c67b4141921e03ba088c16902d622aa083c16702a6062207ec1070222015c16f866d04520bd400e862b023e09ac2de8c2701fa1df431b8b8482230b7c17b826b16aa0d3c08893148173030c06b82630171041e7fd82df0afe029c11392570446386c26184c50282041c06c879d056e2452083c17d16aa17444c24027865a088c01392fd25aa04cc083806c837718ac0f941a981aa031406584b0834f1e540ee889e834b1834077419b872a) (ReplayFast.packedGroup 6 0xb7411b837106b600cc96b803b01de045403e40378256088c336802f0d7a1b1407785bd006e4b5497e823706e2487c019803a806f1b1c34e80ab0082014c03781fe804f00143368019086a0094114802f033201bc76240258cde19c4085401f803e0d7c08281970085007e02080530ede019200dc229003a001400d85bd023d006e077929925ad006600c8005025608a400e866d00de022c74081ab01dd0066005801b0032010c04b803f000a161c88c880910ea446c7df80ef013e010200dc0fd0009006600580af005e0164028858706aa3a0c00f400b8cda4dfc053800b0bfe021c53b8322801f12f402e4005807a0014007806b016e0d54111805505be35d4022801900ae04a405c823f05ea089c114801b01de4c8c31b81c080370b7c9084019800a003c05b806b06aa01546ba80450d8e0b7c11186f1007a493c03b822700ae3a8c5c590c906b6020c296820100363662007c0050de200f4041802f000601541a98061001e01c40128ca30452007400c803725aa048c0f984ed0ffa207c2e9861b004d00de02a804505b60d7c03b920307f213641ff8037008e106c0bd88f4808f454c4ee900a806f161c2a380850e350096041803d000a1bc4001805506a6018400780710652015c0f9804505b60d7c36380250b0e040c38185471ab21c6c10184b7077e0ee4119823504950096002800300aa0d4c0308329008a1b1c1af82db03e6020c01e86f1001e01c4017814b008e00dc0128229003201b400e91871a4603bc3d3886f24060c0c76d83ff0286160c8154047800a000c02a835300c2054c4c5800500060154194804506be0d4c0308083007a1bc4007838906fa002c80280a10452015c00e83e701be0bd45e4400fa6fe029c02b804b001e002c651400f82f2247a005c389124d001601e86bb044200bc42188010016008400291191ec610d40b78bea800b002c010804704ee088401e802f000a01ac2268081045201cc00e400b8442011c01e86bb005e0154007806b0de620ac42187b3102220044a58091001605bc7af804525aa4bf45c5400b8296002c2c1805703e63ba2007c0550442011c01e86bb005e1bcc3d9800f014e4dfc02f8045067202347af405f81060ca40748ca2801f017c02a8061007a1aec017822110be1ffc023857f0106003c02292d525fa015c7ae90bd024640cc03a809a801f0b6c1af86c7118e3f44007816f011d017e017803d0d7608844218801044200f435d802f008e19a489480ef0d8a16dc403807a808f00f4038856f010600bc0238067012a007406f805f013f4bf404f40958452011a033c04704520114363803d00e215bc35d802f008e199c4218801003a037c02f85bd0da23364403866f029621ac35a835f05be0152023c03d00e215bc35d802f00c202a405880ef0cc616dc379872100ce01ac023811700aa0edc3648b3703fa0112033c0a9045a089401e80710ade1aec01780b101de1b1433185b710862004041800317b241b4403817b0186019c0a98887015a0252058c663010608b408940a9807a1aec01780710ade1edc40f801d01be174c0dd8194814b08a4703409f85ba3ea204ec0e50c4a44a407740058cca0012047c1850cca063c0c386af08590226363884310d61ebc33780890671003e33281850b7a003c328866f04ae2bd2044c25712c101ce07c8056805f00bc06e802f0452036a017c02f00e61954377808901da033c022808f0d8e00bc0678073007a00742c3828b00aa3efc43781f302e9023e048814b030a061c0b7808b04ca047432786b10cde02940718054811703fc0b4809110fa061407f809f0221022601781d1019d00be039808900d608a41ec8655004201540178b3703fa2d64022408980e619540028229011203b4855802f0b0e221c894832901de011416d835f04dd00be2db818501fe0434852842d043e00ba044c655000a015203dc1851a0101ce32b801d0452195c00e865b01ba018c8948d0101de10d488e818480df160c2c380fe80d3062c0e4406782a61bea017c14b19b900ae33680910909008600180170056011c19080ef011601bc312802106ae0b3c098827d0081008600b802b008e03bc037862500420c8404582df014a3164033804904720e041ad80570696335c0948073003a3a040178069020101ce1168b8b195a32bc2ee939d182e191c65280a91a02330c039406f802e00ac0778321008e022c36282df015e01bc033806300920e041ad8057069604a40b7807b019e03746808069030901ee11c86bb0c4a326407087b510be209c3fd87710bde17cc0d786a1213e13aa037c017005603bc1908047015e01bc53782390d760192037c0170056011c077832101160b7c62c80af14de0b3c5a18bbf1691011e16f832118b203bc057803d00c201ac05b80450d7601dc11c81ed003a015c09480a51592095c17a80470cde0c6462a8071032e0612023c257195e191c18c8d0100e100ae16f802b0b6a337488a814b008e0b7c33182748057033c00b8e0705be1b442de91150d6a13240a583fd008e09cc6ba8057260e185c978861b0cde01a40578587005601ac02080bf1acd00ae2c3805706ae068c421802b138901a6033819700c5011e16f8068805f03bc00e85ab015e02cc99185cd103220843d287ff008e03bc057802106421b1401783bd00ae01bc27684e725da))) (q (ReplayFast.packedGroup 5 0x51c16884bb003d00460018331000a08841a98d67153620dc35d86971cd20414380400f800600141108007001d002e96a8003000a0884003800b0cde19fc077800f8c4a078c024806506a61aec54d400b80164b540018331000a003c15e8f3d00221bdc0a9839303f6005407786c50ce2078c4e2885a802b16f4978401181ae0014061800306624b54005800f1e7a0af41098011098e015c00391a70f2a00541c481b50df6198c31f864117da419c978802d01de078c03c40158726052463580ac80230bbc00392d504f6015c00180050afe4b241c48c6b038e06b43ca80ef16ca078c1678048801f001c85d8f5d001a19942bf92c91e620e24635400da17600740018005001e16f4006400f8006001485d801d25e2003607781e30031002e00392d504f6000c19887550586035c06980c305de43542de8ca90da2360c3294009a5fe4382001c00b0006002435d80050442001c017805b013a0b3c006801d0f2203bc2de81b9016a001c02d800900060014167809d001e0014003805b0012000c167800d003a1e4407785bd0cca408c0c290a5004600d4170814b11cd003e00680570a5a00743328005044200bc2c38ee1096a003c21a8c29004a0ad2007c4cb0b0e14b488c8d71106220140b191f8801b001401791291a0201ec07784352232476c6f24003801200141108007001a000c02780110cc62f64007801500710046003800300b60014167805d003a03941de800f024d003600486bb000e0014005804300b649cc02e400b800e0082004c00700420142003c007025608a400e82dd0652001436a809f22b203ba003c00b000a00bc114801d0c56001c03f80650d8e00340048051020a078c448817f01dd00263338005005e33a4135835b01462242003c011000e001411181e301de064c00281e301de08a400e862b0d8e0d7c2de812b05b6089c01782ab0d5a0bbc43f8009072e0fe411a82330c3219bc0cf889110de21c440d87a9097612fc2e983030786092c02b40078022001411182270016006c02e82df000e199c7e1811880370014114801d0c56026440c880d1cd2206c008800b0d8e38fc077801b19d209ac333835b023500460028229003a18ac0058079077a0264410881b0fda20e4002862b0cce20d40088780803f0eec1e1824e803705fc4378839000a00bc347819f001d0066002806501a201e2005c0a5001619b40028019086a006c114801d0066009c14886510b7a03bc02b92d71ba2007c11c80aa804f006421a800b003600dc01384b500660014336802504520074017802b09020edc02b801f0e0221bc40d80f68067088c002812b0452007433692d525fa) (q (ReplayFast.packedGroup 4 0xb7497e92d500060cc40038001016a0884017886b06b63a546e2400b80120b74194800700023272004c0030662001c00080b5000a0884017800b003a381c0df814d10721e7c004804900822f3c14092730c5642443378257136601e2004c00500060cc40038001016a0884005801d04b21ebc0df886f0f4e381c00480ef005e1b1c16d835f033e022419c866f04ae0c04118800c801700240b680ee80130014338800e8003015c002800100124b54008866f0ce203bc0268014801300046e1900500ae000c1988007000a04e40998f731f0e3a5c75c80750186002400883770cde19c41c980ef0dea43bc529801480130ca4923802900d2052a000c057000e002409c81330016000401890391d99000636a82dd0652000c1988007000a01d461280cd121a00744ed92ff217a04b40a5915906e20dbc79080ef1352062c5b680c504123b2c99a810903220002005c0090272015c0028007002219bc33880ef1c1a403400a400980ae000c1988007000a4b54008866f0ce203bc1fe86d1002a0e1c00486f5071d002602b92d5002219bc002867101de0054706800700160022008c00f01de000c19880050442001c01780eb0022018c04980f300921b1c16d8ef5033e22441188233046a21bc43888730c1a1ea438e801d25c60c0c3488d23028a) (ReplayFast.packedGroup 1 0x6218017000e001400483290016004c077867100021aec5a68063273a368c1678b4a8003001400483290016004c07786710d8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37358 : (runProg 6 (evenMask 217) (s37358,get4 s37358 0) p37358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 54] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h48 h63 h64 h76 h82 h84 h90 h94 h96 h100 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u43 := (R u107 Z2189 107)
  have u112 := (R u48 Z2454 48)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37358 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z771 48),Z4929,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u100 Z1845 100),Z6899,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2647,Z7719,Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3935,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u18 18),(R Z5274 u120 120),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨Z1972,Z7061,Z1972,Z1972⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u71 Z369 71),Z4314,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1363 u28 28),Z5730,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2219 107),(R Z7251 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z631,(R Z4639 u120 120),Z631,Z631⟩,⟨(R u96 Z1641 96),Z6760,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2396 u112 112),(R Z7448 u28 28),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3782,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4974,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1861 100),Z6933,(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u20 Z2670 20),(R Z7757 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨Z290,(R Z4020 u76 76),Z290,Z290⟩,⟨(R u7 Z1135 7),Z5454,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),(R Z7097 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2945 57)⟩,⟨⟨Z436,(R Z4360 u120 120),Z436,Z436⟩,⟨Z1389,(R Z5786 u120 120),Z1389,Z1389⟩,⟨(R u107 Z2238 107),Z7279,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3339⟩,⟨⟨Z660,(R Z4721 u120 120),Z660,Z660⟩,⟨(R u1 Z1674 1),Z6809,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7568 u28 28),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z5033 u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1902,(R Z6982 u28 28),Z1902,Z1902⟩,⟨(R u117 Z2755 117),Z7822,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z320 71),Z4084,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1172 71),Z5497,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2053 u36 36),Z7147,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z488 u76 76),(R Z4411 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1484,Z6305,Z1484,Z1484⟩,⟨(R Z2318 u61 61),Z7347,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3386⟩,⟨⟨Z693,(R (R Z4781 u76 76) u120 120),Z693,Z693⟩,⟨Z1731,(R Z6844 u28 28),Z1731,Z1731⟩,⟨(R u121 Z2548 121),Z7603,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1049 u53 53),Z5224,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1948,Z7026,Z1948,Z1948⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z337 7),Z4211,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5563 u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,(R Z7217 u28 28),Z2136,Z2136⟩,Z3117⟩,⟨⟨Z555,Z4558,Z555,Z555⟩,⟨(R u63 Z1569 63),Z6733,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7416,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3441⟩,⟨⟨(R u7 Z723 7),(R Z4857 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),Z6872,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2607 u122 122),Z7654,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3739,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z798 96),Z4935,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u100 Z1849 100),Z6904,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2655,(R Z7735 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3976 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u18 18),(R Z5289 u120 120),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨Z1976,Z7070,Z1976,Z1976⟩,Z2888⟩,⟨⟨(R u1 Z392 1),Z4330,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1369,(R Z5744 u120 120),Z1369,Z1369⟩,⟨(R u107 Z2223 107),(R Z7255 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3317⟩,⟨⟨Z638,Z4644,Z638,Z638⟩,⟨(R u96 Z1651 96),Z6773,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z7452 u28 28),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3787,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 (R u82 Z908 82) 90),Z5004,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u100 Z1865 100),Z6939,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2677,(R Z7768 u28 28),Z2677,Z2677⟩⟩,⟨⟨Z294,(R Z4031 u76 76),Z294,Z294⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2016 71),Z7102,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z453,Z4378,Z453,Z453⟩,⟨(R u96 (R u90 Z1421 90) 96),(R Z5829 u120 120),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2242,Z7294,Z2242,Z2242⟩,Z3353⟩,⟨⟨Z674,(R Z4734 u76 76),Z674,Z674⟩,⟨(R u65 Z1695 65),Z6815,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z7582,Z2507,Z2507⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z976 20),Z5045,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u117 Z1914 117),(R Z6995 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2764 117),Z7834,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z325 71),Z4100,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z1183 20),Z5534,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2083,Z7162,Z2083,Z2083⟩,(R u57 Z3033 57)⟩,⟨⟨Z514,Z4416,Z514,Z514⟩,⟨(R (R Z1495 u94 94) u125 125),Z6445,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2325,(R Z7359 u28 28),Z2325,Z2325⟩,Z3413⟩,⟨⟨(R Z702 u94 94),(R (R Z4810 u76 76) u120 120),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1738 u36 36),Z6848,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2566,Z7615,Z2566,Z2566⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3879,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1056 117),Z5230,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z7042,Z1952,Z1952⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z341 7),Z4223,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),Z5575,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2159,Z7221,Z2159,Z2159⟩,(R Z3123 u122 122)⟩,⟨⟨Z564,Z4570,Z564,Z564⟩,⟨(R u96 Z1580 96),Z6742,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u62 (R u48 Z2360 48) 62),Z7420,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3447⟩,⟨⟨(R u71 Z739 71),(R Z4866 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z6886,Z1765,Z1765⟩,⟨Z2623,Z7673,Z2623,Z2623⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z4960,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u100 Z1853 100),Z6913,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2660,(R Z7747 u28 28),Z2660,Z2660⟩⟩,⟨⟨Z268,(R Z3992 u76 76),Z268,Z268⟩,⟨(R u82 Z1108 82),Z5301,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1986 7),Z7074,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2900 u64 64)⟩,⟨⟨(R u65 Z418 65),Z4346,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z5763,Z1375,Z1375⟩,⟨(R u107 Z2228 107),Z7264,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3322⟩,⟨⟨Z647,(R Z4684 u120 120),Z647,Z647⟩,⟨(R u96 (R Z1655 u94 94) 96),Z6784,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u107 Z2440 107),Z7468,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,Z5010,Z917,Z917⟩,⟨(R u100 Z1869 100),Z6960,(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u100 Z2695 100),Z7783,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z298,(R Z4044 u76 76),Z298,Z298⟩,⟨(R u7 Z1149 7),(R Z5470 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2022 71),Z7112,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z464 u26 26),Z4390,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1447,Z5855,Z1447,Z1447⟩,⟨(R u48 Z2261 48),Z7300,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3373⟩,⟨⟨Z678,(R Z4749 u76 76),Z678,Z678⟩,⟨(R u65 Z1703 65),Z6830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),(R Z7591 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3861,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5208,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1928,Z7005,Z1928,Z1928⟩,⟨(R (R u117 Z2770 117) u125 125),Z7842,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4112 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z1201 20),Z5540,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨(R u121 Z2115 121),Z7189,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u107 Z532 107),Z4532,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R Z1499 u125 125),Z6716,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z7377,Z2336,Z2336⟩,Z3422⟩,⟨⟨(R u7 Z707 7),(R Z4818 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1743,Z6857,Z1743,Z1743⟩,⟨(R Z2585 u18 18),Z7621,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3642⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨(R u117 Z1064 117),Z5260,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1956,Z7048,Z1956,Z1956⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z361 71),Z4233,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u90 Z1317 90),Z5709,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2177,Z7225,Z2177,Z2177⟩,(R u62 Z3193 62)⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨(R u96 Z1585 96),Z6746,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u62 Z2367 62),Z7438,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3456⟩,⟨⟨(R u71 Z746 71),(R Z4889 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1790 u36 36) u43 43),(R Z6891 u28 28),(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨Z2637,(R Z7691 u28 28),Z2637,Z2637⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4968,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1857 100),Z6923,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2665,(R Z7753 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z286,(R Z4008 u76 76),Z286,Z286⟩,⟨(R u82 Z1121 82),Z5421,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1993 7),Z7078,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u65 Z427 65),Z4351,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z5776 u120 120),Z1381,Z1381⟩,⟨(R u107 Z2234 107),Z7273,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3328⟩,⟨⟨Z652,(R Z4700 u120 120),Z652,Z652⟩,⟨(R u1 Z1663 1),Z6789,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2463 48),Z7476,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z926 20),(R Z5018 u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1894 u53 53),Z6969,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2746 117),Z7806,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4066,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z5485 u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2033,(R Z7131 u28 28),Z2033,Z2033⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u90 Z483 90),Z4402,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R Z1469 u61 61),Z6041,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2282 100),Z7324,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3380⟩,⟨⟨Z683,(R Z4774 u76 76),Z683,Z683⟩,⟨Z1717,(R Z6840 u28 28),Z1717,Z1717⟩,⟨(R u121 Z2541 121),(R Z7595 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3606⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3866,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1028,Z5216,Z1028,Z1028⟩,⟨Z1939,Z7022,Z1939,Z1939⟩,⟨(R u62 Z2786 62),Z7851,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4194,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z5548 u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7197,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R Z3092 u64 64)⟩,⟨⟨Z548,(R Z4543 u120 120),Z548,Z548⟩,⟨(R (R Z1521 u26 26) u32 32),Z6725,(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨(R Z2345 u125 125),Z7387,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z4824 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),Z6866,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u82 Z2596 82),(R Z7645 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3649⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z3895 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1079,Z5266,Z1079,Z1079⟩,⟨Z1965,Z7055,Z1965,Z1965⟩,(R u63 Z2843 63)⟩,⟨⟨(R u71 Z365 71),(R Z4244 u120 120),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5715,Z1341,Z1341⟩,⟨(R Z2187 u122 122),Z7246,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨Z623,Z4631,Z623,Z623⟩,⟨(R u96 Z1637 96),(R Z6754 u28 28),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u126 Z2384 126),(R Z7444 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3471⟩,⟨⟨Z754,(R Z4896 u76 76),Z754,Z754⟩,⟨(R u100 Z1794 100),Z6895,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2643,Z7706,Z2643,Z2643⟩,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z776 48),Z4931,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R u100 Z1846 100),Z6900,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2648,Z7723,Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1099 u18 18),Z5275,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨Z1973,Z7062,Z1973,Z1973⟩,Z2881⟩,⟨⟨(R u71 Z370 71),Z4316,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1364 u28 28),Z5738,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2220 107),(R Z7252 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z632,Z4641,Z632,Z632⟩,⟨(R u96 Z1642 96),Z6761,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2401,(R Z7449 u28 28),Z2401,Z2401⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3783,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z4976 u120 120),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R u100 Z1862 100),Z6934,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2671,(R Z7759 u28 28),Z2671,Z2671⟩⟩,⟨⟨Z291,(R Z4026 u76 76),Z291,Z291⟩,⟨(R u7 Z1137 7),Z5456,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2010 71),Z7098,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,Z4362,Z440,Z440⟩,⟨Z1390,Z5823,Z1390,Z1390⟩,⟨(R u107 Z2239 107),Z7280,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3341⟩,⟨⟨Z663,(R Z4722 u120 120),Z663,Z663⟩,⟨(R u65 Z1689 65),Z6811,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u48 Z2478 48) u64 64),Z7572,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),Z5034,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1903 117),Z6986,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2757 117),Z7830,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z321 71),Z4090,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1174 71),Z5501,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u100 Z2057 100),Z7158,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u57 Z3022 57)⟩,⟨⟨Z493,(R Z4412 u120 120),Z493,Z493⟩,⟨Z1485,Z6405,Z1485,Z1485⟩,⟨(R Z2319 u61 61),(R Z7355 u28 28),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3388⟩,⟨⟨Z696,(R Z4782 u76 76),Z696,Z696⟩,⟨Z1732,(R Z6845 u28 28),Z1732,Z1732⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7606,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3876,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z5225,Z1051,Z1051⟩,⟨Z1949,Z7032,Z1949,Z1949⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z338 7),Z4212,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5564,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2145,Z7218,Z2145,Z2145⟩,(R Z3118 u122 122)⟩,⟨⟨Z557,Z4560,Z557,Z557⟩,⟨(R u63 Z1571 63),Z6735,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u62 Z2354 62),Z7417,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3443⟩,⟨⟨(R u7 Z725 7),(R Z4862 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,Z6873,Z1755,Z1755⟩,⟨Z2613,Z7661,Z2613,Z2613⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3741,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z806 u76 76) u112 112),Z4955,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R u100 Z1850 100),Z6909,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨Z2657,(R Z7739 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3982 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z1103 82),Z5290,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1977,Z7071,Z1977,Z1977⟩,Z2894⟩,⟨⟨(R u1 Z398 1),Z4332,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,Z5745,Z1370,Z1370⟩,⟨(R u107 Z2224 107),(R Z7256 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3319⟩,⟨⟨Z641,Z4675,Z641,Z641⟩,⟨(R u96 Z1652 96),Z6780,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7453,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3789,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z909 82),Z5006,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u100 Z1866 100),Z6940,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u20 Z2679 20),Z7770,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨Z295,(R (R Z4038 u76 76) u120 120),Z295,Z295⟩,⟨(R u7 Z1145 7),Z5465,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2018 71),Z7104,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z455,Z4380,Z455,Z455⟩,⟨(R u90 Z1424 90),Z5830,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2254 48),Z7295,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3355⟩,⟨⟨Z675,(R Z4737 u76 76),Z675,Z675⟩,⟨(R u65 Z1698 65),Z6816,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),(R Z7588 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z977 20),(R Z5048 u120 120),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1919,(R Z6996 u28 28),Z1919,Z1919⟩,⟨(R (R u117 Z2766 117) u125 125),Z7837,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4102,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1189 20),Z5536,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R u57 Z2089 57),Z7173,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R Z515 u43 43),Z4514,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6493 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2330,(R Z7360 u28 28),Z2330,Z2330⟩,Z3415⟩,⟨⟨(R Z703 u94 94),(R Z4811 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1739 100),Z6849,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2581,Z7618,Z2581,Z2581⟩,Z3635⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3880,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u117 Z1058 117),(R Z5232 u120 120),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1953,(R Z7043 u28 28),Z1953,Z1953⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z342 7),Z4224,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),(R Z5578 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2161,Z7222,Z2161,Z2161⟩,(R u62 Z3188 62)⟩,⟨⟨(R Z569 u28 28),Z4571,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1581 96),Z6743,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7421,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3449⟩,⟨⟨(R u71 Z740 71),(R Z4877 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1787 u36 36) u43 43),Z6888,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨Z2632,Z7674,Z2632,Z2632⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3760,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z4961,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u100 Z1854 100),Z6919,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2662,(R Z7748 u28 28),Z2662,Z2662⟩⟩,⟨⟨Z269,(R Z3994 u76 76),Z269,Z269⟩,⟨(R u82 Z1114 82),(R Z5304 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1987 7),Z7075,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u65 Z421 65),Z4347,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,(R Z5765 u120 120),Z1376,Z1376⟩,⟨(R u107 Z2230 107),Z7266,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3323⟩,⟨⟨Z649,Z4687,Z649,Z649⟩,⟨(R u96 (R Z1656 u94 94) 96),Z6786,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R (R Z2451 u112 112) u127 127),Z7472,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3824,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z919 20),Z5013,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u100 Z1870 100),(R Z6961 u28 28),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u100 Z2700 100),Z7784,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u7 Z304 7),Z4056,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5471,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2023 71),Z7122,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u90 Z472 90),Z4392,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1448,(R Z5860 u120 120),Z1448,Z1448⟩,⟨(R u107 (R u100 Z2270 100) 107),Z7301,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,Z3375⟩,⟨⟨Z679,(R Z4769 u76 76),Z679,Z679⟩,⟨(R u65 Z1704 65),Z6833,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2522 57),(R Z7592 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),Z5211,(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨Z1930,Z7010,Z1930,Z1930⟩,⟨(R (R u117 Z2771 117) u125 125),Z7844,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1206 u32 32),Z5543,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2117 121),Z7191,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u107 Z535 107),Z4534,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u62 Z1509 62),Z6718,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2339,Z7379,Z2339,Z2339⟩,Z3424⟩,⟨⟨(R u7 Z710 7),(R Z4820 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1744,Z6858,Z1744,Z1744⟩,⟨(R Z2586 u18 18),Z7630,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3644⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3884,(R u20 Z155 20),(R u20 Z155 20)⟩,⟨(R u117 Z1067 117),Z5262,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1957,Z7049,Z1957,Z1957⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z362 71),Z4234,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5711,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2183 u122 122),Z7232,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨Z615,Z4625,Z615,Z615⟩,⟨Z1590,Z6749,Z1590,Z1590⟩,⟨(R u62 Z2368 62),Z7439,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3458⟩,⟨⟨(R u71 Z748 71),(R (R Z4891 u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1791 u43 43),Z6892,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2638,(R Z7695 u28 28),Z2638,Z2638⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4969,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1858 100),Z6925,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨Z2666,(R Z7754 u28 28),Z2666,Z2666⟩⟩,⟨⟨Z287,(R Z4010 u76 76),Z287,Z287⟩,⟨(R Z1126 u94 94),Z5423,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1995 7),Z7079,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z428 65),Z4352,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,Z5777,Z1384,Z1384⟩,⟨(R u107 Z2235 107),Z7274,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3333⟩,⟨⟨Z653,Z4702,Z653,Z653⟩,⟨(R u1 Z1666 1),Z6790,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2469 48),Z7481,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z943,Z5019,Z943,Z943⟩,⟨(R Z1897 u53 53),(R Z6972 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2748 117),Z7818,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4068,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5486,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u48 Z2038 48),Z7137,(R u48 Z2038 48),(R u48 Z2038 48)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z484,Z4403,Z484,Z484⟩,⟨(R Z1470 u61 61),Z6057,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2295,Z7326,Z2295,Z2295⟩,Z3382⟩,⟨⟨Z685,(R Z4776 u76 76),Z685,Z685⟩,⟨Z1720,(R Z6841 u28 28),Z1720,Z1720⟩,⟨(R u121 Z2542 121),(R Z7596 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5217,Z1044,Z1044⟩,⟨Z1940,Z7023,Z1940,Z1940⟩,⟨(R u62 Z2787 62),Z7852,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z334,Z4196,Z334,Z334⟩,⟨(R u57 Z1248 57),Z5549,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7198,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z550,Z4546,Z550,Z550⟩,⟨Z1553,Z6726,Z1553,Z1553⟩,⟨(R Z2346 u125 125),Z7412,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3430⟩,⟨⟨(R u7 Z719 7),(R Z4849 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),Z6869,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u82 Z2599 82),(R Z7646 u28 28),(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3651⟩⟩,⟨⟨⟨Z194,Z3898,Z194,Z194⟩,⟨Z1084,Z5269,Z1084,Z1084⟩,⟨Z1966,Z7056,Z1966,Z1966⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z366 71),Z4245,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1352,Z5726,Z1352,Z1352⟩,⟨(R Z2188 u122 122),(R Z7248 u28 28),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z625,Z4632,Z625,Z625⟩,⟨(R u96 Z1638 96),Z6757,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u126 Z2391 126),(R Z7445 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3472⟩,⟨⟨Z758,(R (R Z4901 u76 76) u120 120),Z758,Z758⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6896,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨Z2644,Z7710,Z2644,Z2644⟩,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3737,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u32 32),Z4932,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1847 100),Z6901,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2649,Z7728,Z2649,Z2649⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3967,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1100,Z5286,Z1100,Z1100⟩,⟨Z1974,Z7064,Z1974,Z1974⟩,Z2884⟩,⟨⟨Z387,Z4326,Z387,Z387⟩,⟨(R Z1365 u28 28),(R Z5740 u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2221 107),(R Z7253 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z635,Z4642,Z635,Z635⟩,⟨(R u96 Z1649 96),Z6762,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),(R Z7450 u28 28),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3784,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u90 (R u82 Z899 82) 90),Z4977,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u100 Z1863 100),(R Z6936 u28 28),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u20 Z2673 20),(R Z7763 u28 28),(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z292,(R Z4028 u76 76),Z292,Z292⟩,⟨(R u7 Z1139 7),Z5458,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2012 71),Z7099,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2947 57)⟩,⟨⟨Z444,Z4363,Z444,Z444⟩,⟨Z1391,(R Z5825 u120 120),Z1391,Z1391⟩,⟨(R u107 Z2240 107),Z7281,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3351⟩,⟨⟨Z664,(R Z4723 u120 120),Z664,Z664⟩,⟨(R u65 Z1692 65),Z6812,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u48 Z2479 48) u64 64),(R Z7578 u28 28),(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z968 u84 84),Z5042,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1905 117),Z6990,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2758 117),Z7831,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z322 71),Z4092,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1175 71),(R Z5506 u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u100 Z2069 100),Z7160,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z496,Z4414,Z496,Z496⟩,⟨Z1487,(R Z6409 u28 28),Z1487,Z1487⟩,⟨(R Z2320 u61 61),(R Z7356 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3390⟩,⟨⟨(R Z699 u94 94),(R Z4803 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u36 36),(R Z6846 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7612,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3877,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),Z5227,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1950,Z7037,Z1950,Z1950⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u7 Z339 7),Z4216,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1274 121),Z5572,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z7219,Z2151,Z2151⟩,(R Z3119 u122 122)⟩,⟨⟨Z559,Z4566,Z559,Z559⟩,⟨(R u63 Z1572 63),Z6737,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u62 Z2356 62),Z7418,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3445⟩,⟨⟨(R u71 Z733 71),(R Z4863 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1757,Z6884,Z1757,Z1757⟩,⟨Z2619,Z7663,Z2619,Z2619⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z811,Z4956,Z811,Z811⟩,⟨(R u100 Z1851 100),Z6911,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2658,(R Z7742 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z247,(R Z3984 u76 76),Z247,Z247⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z7072 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2897⟩,⟨⟨(R u1 Z405 1),Z4338,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1372,(R Z5750 u120 120),Z1372,Z1372⟩,⟨(R u107 Z2225 107),Z7258,(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3320⟩,⟨⟨Z644,Z4676,Z644,Z644⟩,⟨(R u96 (R Z1653 u94 94) 96),Z6782,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u63 Z2415 63),Z7455,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3818,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 (R u82 Z910 82) 90),Z5007,(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u100 Z1867 100),Z6942,(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u20 Z2681 20),Z7776,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨Z296,(R Z4042 u76 76),Z296,Z296⟩,⟨(R u7 Z1146 7),Z5467,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2019 71),Z7105,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R Z461 u26 26),Z4382,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u96 Z1427 96),(R Z5835 u120 120),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u48 Z2255 48),(R Z7297 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3359⟩,⟨⟨Z676,(R Z4741 u76 76),Z676,Z676⟩,⟨(R u65 Z1700 65),Z6823,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2515 57),(R Z7589 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z980 20),Z5049,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1924,(R Z6999 u28 28),Z1924,Z1924⟩,⟨(R (R u117 Z2767 117) u125 125),Z7838,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4103,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u20 Z1194 20),Z5537,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u57 Z2093 57),Z7179,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 (R u107 Z3047 107) 121)⟩,⟨⟨(R Z518 u43 43),Z4516,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6565 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2332,Z7364,Z2332,Z2332⟩,Z3417⟩,⟨⟨(R Z704 u94 94),(R Z4815 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1740 100),Z6850,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2582 u18 18),Z7619,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3637⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3881,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1060,Z5233,Z1060,Z1060⟩,⟨Z1954,Z7046,Z1954,Z1954⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2162,Z7223,Z2162,Z2162⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z572 u28 28),Z4582,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u96 Z1582 96),Z6744,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7428,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3452⟩,⟨⟨(R u71 Z742 71),(R (R Z4880 u76 76) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1788 u36 36),Z6889,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2634,Z7676,Z2634,Z2634⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z4963 u120 120),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u100 Z1855 100),Z6920,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2663,(R Z7750 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z270,(R Z3996 u76 76),Z270,Z270⟩,⟨(R u82 Z1115 82),Z5305,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u7 Z1990 7),Z7076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2904 u64 64)⟩,⟨⟨(R u65 Z422 65),Z4348,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,Z5766,Z1378,Z1378⟩,⟨(R u107 Z2232 107),Z7267,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3324⟩,⟨⟨Z650,Z4688,Z650,Z650⟩,⟨(R u96 (R Z1658 u94 94) 96),Z6787,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u48 Z2459 48),Z7474,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z922 20),Z5015,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1871,Z6965,Z1871,Z1871⟩,⟨(R u100 Z2706 100),Z7785,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z305 7),Z4062,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),Z5482,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2030,Z7126,Z2030,Z2030⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨Z473,Z4399,Z473,Z473⟩,⟨Z1450,(R Z5866 u120 120),Z1450,Z1450⟩,⟨(R u107 Z2271 107),Z7303,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3376⟩,⟨⟨Z680,(R Z4770 u76 76),Z680,Z680⟩,⟨Z1706,Z6837,Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z7593 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3602⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3863,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5212,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨Z1931,Z7012,Z1931,Z1931⟩,⟨Z2772,Z7845,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u96 Z1210 96),Z5545,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u121 Z2119 121),(R Z7192 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 (R u107 Z3060 107) 121)⟩,⟨⟨(R Z540 u76 76),Z4535,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u62 Z1510 62),Z6720,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2342 u125 125),Z7383,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3425⟩,⟨⟨(R u7 Z713 7),(R Z4821 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1746,Z6863,Z1746,Z1746⟩,⟨(R u82 Z2590 82),(R Z7633 u28 28),(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3645⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3885,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1070,Z5263,Z1070,Z1070⟩,⟨Z1962,Z7050,Z1962,Z1962⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z363 71),Z4235,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5712,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R Z2185 u122 122),(R Z7238 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u126 Z3201 126)⟩,⟨⟨Z620,Z4628,Z620,Z620⟩,⟨Z1591,Z6751,Z1591,Z1591⟩,⟨(R u126 Z2380 126),Z7440,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3469⟩,⟨⟨(R u71 Z749 71),(R Z4892 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1792 100),Z6893,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2640,Z7699,Z2640,Z2640⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4971,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1859 100),Z6926,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2667,(R Z7755 u28 28),Z2667,Z2667⟩⟩,⟨⟨Z288,(R Z4012 u76 76),Z288,Z288⟩,⟨Z1129,(R Z5428 u120 120),Z1129,Z1129⟩,⟨(R u7 Z1996 7),Z7080,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z430 65),(R Z4357 u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R Z5780 u120 120),Z1385,Z1385⟩,⟨(R u107 Z2236 107),Z7275,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3335⟩,⟨⟨Z654,Z4703,Z654,Z654⟩,⟨(R u1 Z1668 1),Z6791,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u48 Z2472 48),Z7484,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3531⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨Z958,Z5030,Z958,Z958⟩,⟨Z1899,Z6976,Z1899,Z1899⟩,⟨(R u117 Z2749 117),Z7819,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z318 71),Z4082,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),Z5494,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u48 Z2044 48),Z7139,(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3018⟩,⟨⟨(R u90 Z485 90),Z4404,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R Z1472 u61 61),(R Z6061 u28 28),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2310,(R Z7333 u28 28),Z2310,Z2310⟩,Z3384⟩,⟨⟨Z689,(R Z4778 u76 76),Z689,Z689⟩,⟨Z1729,(R Z6842 u28 28),Z1729,Z1729⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7599,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3873,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1046 u53 53),(R Z5219 u120 120),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1943,Z7024,Z1943,Z1943⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z335 7),Z4200,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5560,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),Z7199,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z551,Z4547,Z551,Z551⟩,⟨Z1564,Z6729,Z1564,Z1564⟩,⟨(R Z2347 u125 125),(R Z7413 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3434⟩,⟨⟨(R u7 Z720 7),(R Z4853 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),Z6870,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u82 Z2602 82),(R Z7650 u28 28),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3899,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1086,Z5271,Z1086,Z1086⟩,⟨Z1969,(R Z7058 u28 28),Z1969,Z1969⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z367 71),Z4247,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5727,Z1358,Z1358⟩,⟨(R u107 Z2216 107),(R Z7249 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u63 Z3231 63)⟩,⟨⟨Z628,(R Z4637 u120 120),Z628,Z628⟩,⟨(R u96 Z1639 96),Z6758,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u126 Z2393 126),(R Z7446 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3500⟩,⟨⟨(R u48 Z762 48),Z4926,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6897,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨Z2645,Z7712,Z2645,Z2645⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3738,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u96 Z787 96),(R Z4934 u120 120),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u100 Z1848 100),Z6902,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2652,Z7729,Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3974 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u18 18),Z5287,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z1975,Z7069,Z1975,Z1975⟩,Z2885⟩,⟨⟨(R u1 Z389 1),Z4328,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1366 u28 28),Z5741,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2222 107),(R Z7254 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 (R u96 Z3303 96) 126)⟩,⟨⟨Z637,Z4643,Z637,Z637⟩,⟨(R u96 Z1650 96),Z6770,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7451 u28 28),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3508⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3786,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 (R u82 Z907 82) 90),Z5002,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u100 Z1864 100),Z6937,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u20 Z2675 20),(R Z7764 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z293,(R Z4030 u76 76),Z293,Z293⟩,⟨(R u7 Z1141 7),(R Z5461 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2013 71),Z7101,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z447,Z4364,Z447,Z447⟩,⟨Z1392,Z5826,Z1392,Z1392⟩,⟨(R u107 Z2241 107),Z7282,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3352⟩,⟨⟨Z669,(R Z4724 u120 120),Z669,Z669⟩,⟨(R u65 Z1694 65),Z6814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R u48 Z2480 48) u64 64),Z7579,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3837,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z969,(R Z5044 u120 120),Z969,Z969⟩,⟨(R u117 Z1911 117),(R Z6993 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2761 117),Z7833,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4098,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,Z5532,Z1182,Z1182⟩,⟨(R (R Z2080 u112 112) u120 120),Z7161,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z499,Z4415,Z499,Z499⟩,⟨Z1490,Z6437,Z1490,Z1490⟩,⟨Z2323,(R Z7358 u28 28),Z2323,Z2323⟩,Z3412⟩,⟨⟨(R Z701 u94 94),(R Z4807 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1735 u36 36),(R Z6847 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2560,Z7614,Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3878,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5229,Z1054,Z1054⟩,⟨Z1951,Z7038,Z1951,Z1951⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z340 7),Z4222,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5574 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2157,Z7220,Z2157,Z2157⟩,(R Z3120 u122 122)⟩,⟨⟨Z561,Z4568,Z561,Z561⟩,⟨(R Z1574 u32 32),(R Z6738 u28 28),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2358 62),Z7419,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3446⟩,⟨⟨(R u71 Z736 71),(R (R Z4865 u76 76) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1763,Z6885,Z1763,Z1763⟩,⟨Z2620,Z7667,Z2620,Z2620⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),Z4958,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1852 100),Z6912,(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2659,(R Z7743 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z267,(R Z3990 u76 76),Z267,Z267⟩,⟨Z1106,(R Z5300 u120 120),Z1106,Z1106⟩,⟨(R u7 Z1984 7),Z7073,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2899 u64 64)⟩,⟨⟨(R u65 Z415 65),Z4340,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,Z5762,Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z7259,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3321⟩,⟨⟨Z646,(R Z4683 u120 120),Z646,Z646⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z6783 u28 28),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u107 Z2438 107),Z7466,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3821,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5009 u120 120),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u100 Z1868 100),Z6944,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u20 Z2684 20),Z7782,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z297,(R Z4043 u76 76),Z297,Z297⟩,⟨(R u7 Z1148 7),Z5468,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2021 71),Z7106,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z462,Z4384,Z462,Z462⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5854 u120 120),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2258,Z7298,Z2258,Z2258⟩,Z3372⟩,⟨⟨Z677,(R Z4745 u76 76),Z677,Z677⟩,⟨(R u65 Z1701 65),(R Z6829 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2516 57),(R Z7590 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3589⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3860,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u20 Z989 20),(R Z5054 u120 120),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1925,Z7003,Z1925,Z1925⟩,⟨(R (R u117 Z2769 117) u125 125),Z7841,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4111 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u20 Z1195 20),(R Z5539 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7182,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z519 u43 43),Z4524,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6713,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2334,Z7373,Z2334,Z2334⟩,Z3420⟩,⟨⟨Z705,(R Z4816 u76 76),Z705,Z705⟩,⟨(R u100 Z1741 100),Z6854,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2584 u18 18),Z7620,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3882,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1062 117),Z5258,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1955,Z7047,Z1955,Z1955⟩,Z2825⟩,⟨⟨(R u7 Z344 7),Z4232,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5584 u120 120),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2175,Z7224,Z2175,Z2175⟩,(R u62 Z3192 62)⟩,⟨⟨Z599,Z4583,Z599,Z599⟩,⟨(R u96 Z1584 96),Z6745,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u62 Z2365 62),Z7430,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3454⟩,⟨⟨(R u71 Z745 71),(R Z4881 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1789 u36 36) u43 43),Z6890,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2635,(R Z7688 u28 28),Z2635,Z2635⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3763,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z847 65) 82),Z4964,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u100 Z1856 100),(R Z6922 u28 28),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2664,(R Z7752 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z271,(R Z4006 u76 76),Z271,Z271⟩,⟨Z1118,(R Z5310 u120 120),Z1118,Z1118⟩,⟨(R u7 Z1992 7),Z7077,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2933 57)⟩,⟨⟨(R u65 Z424 65),Z4350,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5774,Z1379,Z1379⟩,⟨(R u107 Z2233 107),Z7272,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3326⟩,⟨⟨Z651,(R Z4699 u120 120),Z651,Z651⟩,⟨Z1659,Z6788,Z1659,Z1659⟩,⟨(R u48 Z2461 48),Z7475,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z924 20),Z5016,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1893,Z6967,Z1893,Z1893⟩,⟨(R (R Z2714 u84 84) u120 120),Z7804,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),Z4064,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5483,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2032 48),(R Z7128 u28 28),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u90 Z476 90),Z4400,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1461,Z6005,Z1461,Z1461⟩,⟨(R u107 (R u100 Z2276 100) 107),(R Z7322 u28 28),(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,Z3378⟩,⟨⟨Z682,(R Z4773 u76 76),Z682,Z682⟩,⟨Z1712,(R Z6839 u28 28),Z1712,Z1712⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7594 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3864,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,Z5214,Z1023,Z1023⟩,⟨Z1937,Z7016,Z1937,Z1937⟩,⟨(R u62 Z2783 62),Z7849,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u96 Z1222 96),Z5546,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7196,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3071⟩,⟨⟨Z547,(R Z4541 u120 120),Z547,Z547⟩,⟨(R u62 Z1520 62),Z6723,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2344 u125 125),Z7386,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),(R (R Z4823 u76 76) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1749 100),Z6864,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u82 Z2593 82),Z7637,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3647⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1076,(R Z5265 u120 120),Z1076,Z1076⟩,⟨Z1963,Z7051,Z1963,Z1963⟩,(R u63 Z2842 63)⟩,⟨⟨(R u71 Z364 71),(R Z4243 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5714 u120 120),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2186 u122 122),Z7242,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u126 Z3202 126)⟩,⟨⟨Z621,Z4630,Z621,Z621⟩,⟨(R Z1605 u127 127),Z6753,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u126 Z2382 126),Z7442,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3470⟩,⟨⟨(R u71 Z751 71),(R (R Z4895 u76 76) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u107 (R u100 Z1793 100) 107),Z6894,(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨Z2642,Z7703,Z2642,Z2642⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4973,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1860 100),Z6928,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2668,(R Z7756 u28 28),Z2668,Z2668⟩⟩,⟨⟨Z289,(R Z4018 u76 76),Z289,Z289⟩,⟨(R u7 Z1132 7),Z5429,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1997 7),Z7096,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z431 65),(R Z4358 u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,Z5781,Z1388,Z1388⟩,⟨(R u107 Z2237 107),Z7278,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3337⟩,⟨⟨Z657,Z4704,Z657,Z657⟩,⟨(R u1 Z1672 1),(R Z6808 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u48 Z2475 48) u64 64),Z7488,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),Z5031,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1900 117),Z6978,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z7820,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z319 71),Z4083,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1171 71),(R Z5496 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u48 Z2050 48),Z7146,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u90 Z486 90),(R Z4410 u120 120),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1473 u61 61),Z6081,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2316 u61 61),Z7337,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3385⟩,⟨⟨Z691,(R Z4779 u76 76),Z691,Z691⟩,⟨Z1730,(R Z6843 u28 28),Z1730,Z1730⟩,⟨(R u121 Z2547 121),Z7602,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3610⟩⟩,⟨⟨⟨Z88,Z3874,Z88,Z88⟩,⟨(R Z1047 u53 53),Z5220,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1945,Z7025,Z1945,Z1945⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z336 7),Z4209,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5561,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u121 Z2128 121),Z7200,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z553,Z4548,Z553,Z553⟩,⟨(R u63 Z1566 63),Z6731,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2348,Z7414,Z2348,Z2348⟩,Z3437⟩,⟨⟨(R u7 Z722 7),(R (R Z4856 u76 76) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),Z6871,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u82 Z2605 82),(R Z7651 u28 28),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3919,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1090,Z5272,Z1090,Z1090⟩,⟨Z1971,Z7059,Z1971,Z1971⟩,(R u117 Z2864 117)⟩,⟨⟨(R u71 Z368 71),Z4248,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1362 u28 28),(R Z5729 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2217 107),(R Z7250 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z629,(R Z4638 u120 120),Z629,Z629⟩,⟨(R u96 Z1640 96),Z6759,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u126 Z2394 126),(R Z7447 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3501⟩,⟨⟨(R u48 Z765 48),Z4927,(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u107 Z1805 107),Z6898,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2646,Z7718,Z2646,Z2646⟩,Z3713⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37358 ok37358)
