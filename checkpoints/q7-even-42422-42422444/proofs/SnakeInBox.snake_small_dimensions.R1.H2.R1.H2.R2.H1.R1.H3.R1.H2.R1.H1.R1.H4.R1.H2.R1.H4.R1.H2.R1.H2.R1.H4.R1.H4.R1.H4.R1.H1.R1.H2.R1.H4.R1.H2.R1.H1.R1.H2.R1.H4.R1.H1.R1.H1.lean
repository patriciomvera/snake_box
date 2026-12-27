import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s38933 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 8781559999676346351658) (lf 57349)) (node (lf 2214846487) (lf 7517028363) (lf 2214846487) (lf 2214846487)) (node (lf 860289795624386718) (lf 1008923970718318644) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1585320401457250336) (lf 5460866824533992112136) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 10268778629) (lf 3383707) (lf 10268778629) (lf 10268778629)) (node (lf 10773348927598900822020) (lf 1008918476918358092) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14564253833) (lf 1008908577958264890) (lf 14564253833) (lf 14564253833)) (node (lf 16040935598) (lf 5534689831825006821388) (lf 16040935598) (lf 16040935598))) (node (node (lf 5435957261) (lf 1053928081825431563) (lf 5435957261) (lf 5435957261)) (node (lf 97318390292621) (lf 7527109337371195686940) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 123153356210272) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 8781442893991406600212) (lf 3195139) (lf 3195139))) (node (node (lf 100615985504407) (lf 100062403674123) (lf 100615985504407) (lf 100615985504407)) (node (lf 33538661720085) (lf 837764096744439852) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038389123694614) (lf 1103496268653133856) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3375405) (lf 7453340374375221149722) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335429) (lf 3539297) (lf 8191327255104513048646) (lf 1335429)) (node (lf 14966579355) (lf 954848893110747164) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 7517028404) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 7453160220494521352200) (lf 6913024067) (lf 6913024067))) (node (node (lf 42333143932933) (lf 10200973323) (lf 42333143932933) (lf 42333143932933)) (node (lf 11879637157) (lf 117657945702486) (lf 11879637157) (lf 11879637157)) (node (lf 12175328513094792527882) (lf 1008918473428697164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 811059) (lf 6124994649384040972300) (lf 811059) (lf 811059))) (node (node (lf 14027202705) (lf 1008900880973791243) (lf 14027202705) (lf 14027202705)) (node (lf 3154468903) (lf 8265096193911231774748) (lf 3154468903) (lf 3154468903)) (node (lf 14027448525) (lf 1103469878763061256) (lf 14027448525) (lf 14027448525)) (node (lf 3260685) (lf 8781343815899115896854) (lf 3260685) (lf 3260685))) (node (node (lf 119307817394325) (lf 112158239719431) (lf 119307817394325) (lf 119307817394325)) (node (lf 135801968320663) (lf 963864885103083564) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332287348821) (lf 1103512761596231716) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506485) (lf 8781397864592202580000) (lf 3506485) (lf 3506485)))) (node (node (node (lf 4630585349) (lf 3539307) (lf 4630585349) (lf 4630585349)) (node (lf 15100813471) (lf 94568201371692) (lf 15100813471) (lf 15100813471)) (node (lf 11953868503918561476612) (lf 7896161326730020814902) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 61030076604459) (lf 7453205256490795139080) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7527046286980976582794) (lf 10201686116) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267570048622602) (lf 774704901304713244) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1495239061920104516) (lf 963886876543598676) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958565) (lf 7453205258689818394636) (lf 958565) (lf 958565))) (node (node (lf 12013756563) (lf 123151745187847) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 85769960849436) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1103466580496564236) (lf 14295916691) (lf 14295916691)) (node (lf 3326231) (lf 7305676347593705472022) (lf 3326231) (lf 3326231))) (node (node (lf 10404224882845061103626) (lf 116557293224020) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 11584834534455804051498) (lf 918834384642424884) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101272217) (lf 1103490772168654896) (lf 15101272217) (lf 15101272217)) (node (lf 3309887) (lf 8191327234213792120864) (lf 3309887) (lf 3309887)))) (node (node (node (lf 7231862348606289805445) (lf 3408249) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2886000675) (lf 918834389742878774) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 1008906380142968886) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726093) (lf 7453340364479616499720) (lf 15906726093) (lf 15906726093))) (node (node (lf 1433745) (lf 85771235524636) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 1008892084880834588) (lf 1417261) (lf 1417261)) (node (lf 1062963875027648652) (lf 8634085150467459645526) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16577642678) (lf 8191291194421656813580) (lf 16577642678) (lf 16577642678))) (node (node (lf 117108257235077) (lf 8053489671) (lf 117108257235077) (lf 117108257235077)) (node (lf 3959873587) (lf 94565516607532) (lf 3959873587) (lf 3959873587)) (node (lf 1098997070630109380) (lf 1103492969447112726) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3277089) (lf 8191291199919214952470) (lf 3277089) (lf 3277089))) (node (node (lf 33537319477269) (lf 123154631262304) (lf 33537319477269) (lf 33537319477269)) (node (lf 4094074925) (lf 102262098051124) (lf 4094074925) (lf 4094074925)) (node (lf 12913153249393488019486) (lf 1103496271203270726) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3342667) (lf 7453376409769309945894) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548869) (lf 3277145) (lf 7453376415266868084784) (lf 548869)) (node (lf 4228112411) (lf 9329115238) (lf 4228112411) (lf 4228112411)) (node (lf 17248428193) (lf 117655261069364) (lf 17248428193) (lf 17248428193)) (node (lf 141302345490641) (lf 6493884492663606050824) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1187977) (lf 3506559) (lf 1187977) (lf 1187977)) (node (lf 1368103) (lf 112160387563596) (lf 1368103) (lf 1368103)) (node (lf 14027366537) (lf 1053944575440011322) (lf 14027366537) (lf 14027366537)) (node (lf 131407344681134) (lf 6124985642184786214924) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 3288604689) (lf 85769960259595) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577741) (lf 837755299309240348) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 128649974825060) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 8191246162823429537812) (lf 3318163) (lf 3318163))) (node (node (lf 118209782210711) (lf 100063611633675) (lf 118209782210711) (lf 118209782210711)) (node (lf 3691405351) (lf 918828888829296684) (lf 3691405351) (lf 3691405351)) (node (lf 119311441649815) (lf 1071944680097038368) (lf 119311441649815) (lf 119311441649815)) (node (lf 3522861) (lf 8191246166121964421146) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1597575) (lf 3457381) (lf 1597575) (lf 1597575)) (node (lf 1318945) (lf 85772108349468) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8053981236) (lf 13624729795) (lf 13624729795)) (node (lf 1603345245797105732) (lf 5903651732698609958920) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 81000834017446539126980612) (lf 100065759117323) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 123155503775840) (lf 1450151) (lf 1450151)) (node (lf 129206375243971) (lf 112157703045196) (lf 129206375243971) (lf 129206375243971)) (node (lf 2007267) (lf 7453160222693544607756) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 94565516541963) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 954848890963263516) (lf 7449468967) (lf 7449468967)) (node (lf 14027432081) (lf 1103478674856214536) (lf 14027432081) (lf 14027432081)) (node (lf 3244303) (lf 7453205264187376533526) (lf 3244303) (lf 3244303))) (node (node (lf 7969714099905612644488) (lf 963886877550231636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1107986125593821334) (lf 1008900881376870444) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1549291054346977364) (lf 1103492970520854566) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3227961) (lf 7305766425083811184672) (lf 3227961) (lf 3227961)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 2483200005) (lf 2483200005)) (node (lf 10805813393) (lf 100065759117364) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 8634031089679745056822) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630361895557480490) (lf 6493992579054663139336) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253969) (lf 128653061865483) (lf 253969) (lf 253969)) (node (lf 102815948431523) (lf 7822194192156302082076) (lf 102815948431523) (lf 102815948431523)) (node (lf 1495239061920055308) (lf 1008922872280514644) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 2023543) (lf 7453232280287582666764) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 9060515892) (lf 29139004465171) (lf 29139004465171)) (node (lf 11216124826914795126800) (lf 1053928082228723740) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1728707) (lf 909804098395127820) (lf 1728707) (lf 1728707)) (node (lf 3277083) (lf 7453277321781414592534) (lf 3277083) (lf 3277083))) (node (node (lf 10537361555) (lf 1008923973604081750) (lf 10537361555) (lf 10537361555)) (node (lf 105015911276715) (lf 100062269456436) (lf 105015911276715) (lf 105015911276715)) (node (lf 14966939803) (lf 999895882152001584) (lf 14966939803) (lf 14966939803)) (node (lf 3178821) (lf 7453340379872779288612) (lf 3178821) (lf 3178821)))) (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (node (lf 15235063971) (lf 100065759494198) (lf 15235063971) (lf 15235063971)) (node (lf 13893165251) (lf 1053942375477198902) (lf 13893165251) (lf 13893165251)) (node (lf 1957999) (lf 7453376393276635529224) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 918820090991050759) (lf 1695883) (lf 1695883)) (node (lf 33538124898341) (lf 85769423585308) (lf 33538124898341) (lf 33538124898341)) (node (lf 6376005711) (lf 117655261184086) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 7453160227091591118868) (lf 2105589) (lf 2105589))) (node (node (lf 954846693886673028) (lf 837769595577647158) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12282388643) (lf 7822239236948668891180) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070629994644) (lf 1103478676064174106) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3227941) (lf 6125039693076896153626) (lf 3227941) (lf 3227941))) (node (node (lf 10478020865789331144716) (lf 123154362925152) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638576148511) (lf 112156897542196) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162959) (lf 1071965570817966150) (lf 123710025162959) (lf 123710025162959)) (node (lf 3457357) (lf 8781559997477323096102) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 548875) (lf 3318163) (lf 8781560002974881234992) (lf 548875)) (node (lf 6375858207) (lf 9060679792) (lf 6375858207) (lf 6375858207)) (node (lf 140750240481440) (lf 1053965465221333044) (lf 140750240481440) (lf 140750240481440)) (node (lf 1153045214564843680) (lf 8781316786604770230280) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 221195) (lf 9060679691) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 116558433927252) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1777873) (lf 954875277900152908) (lf 1777873) (lf 1777873)) (node (lf 1657386792661942320) (lf 7231790286609372577804) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715085) (lf 94567328546860) (lf 10805715085) (lf 10805715085)) (node (lf 1062946280693907596) (lf 837755300651417628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434573) (lf 8053981284) (lf 62127843434573) (lf 62127843434573)) (node (lf 3211529) (lf 8781559987581718446100) (lf 3211529) (lf 3211529))) (node (node (lf 7896026205551422750854) (lf 102261426962443) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 122609976533143) (lf 1103478676735262756) (lf 122609976533143) (lf 122609976533143)) (node (lf 3244337) (lf 8781559990880253329434) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 10625756950164884652048) (lf 94568200962092) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 837769592960401462) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 56631493189671) (lf 7305604282303086018568) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112711552868493) (lf 116558433779723) (lf 112711552868493) (lf 112711552868493)) (node (lf 1351817) (lf 10201464932) (lf 1351817) (lf 1351817)) (node (lf 15772278987) (lf 1053954470507790412) (lf 15772278987) (lf 15772278987)) (node (lf 2023635) (lf 6272586616372495335436) (lf 2023635) (lf 2023635))) (node (node (lf 82814444134824463330082835) (lf 100064618266676) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 963856089681149980) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 1103492968507588616) (lf 1728595) (lf 1728595)) (node (lf 3424531) (lf 7453223278585886048278) (lf 3424531) (lf 3424531))) (node (node (lf 972865490711117960) (lf 1008922874092453972) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 171531867439156) (lf 94564845912108) (lf 171531867439156) (lf 171531867439156)) (node (lf 14564384981) (lf 1103512761730449446) (lf 14564384981) (lf 14564384981)) (node (lf 3440955) (lf 7453367399271520305184) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3539313) (lf 10000343173) (lf 10000343173)) (node (lf 123705863905425) (lf 117657945423924) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289221) (lf 963870382527004726) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407411962027) (lf 7231871349203642138632) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 385031) (lf 10201530375) (lf 385031) (lf 385031)) (node (lf 129204361715875) (lf 8633850931400998748188) (lf 129204361715875) (lf 129204361715875)) (node (lf 130305886871693) (lf 116556286427220) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 7231979437793722482700) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182836931262867980292) (lf 9060532276) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1450157) (lf 837764092583641132) (lf 1450157) (lf 1450157)) (node (lf 48933972369429) (lf 1103492969312894996) (lf 48933972369429) (lf 48933972369429)) (node (lf 3391773) (lf 8781505945485701529622) (lf 3391773) (lf 3391773))) (node (node (lf 6862900449933387776138) (lf 117654589980683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 104466155454634) (lf 100063611633716) (lf 104466155454634) (lf 104466155454634)) (node (lf 14094516378) (lf 1103492972131467326) (lf 14094516378) (lf 14094516378)) (node (lf 3211591) (lf 7674755351953225105444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1368199) (lf 3375485) (lf 1368199) (lf 1368199)) (node (lf 12013887651) (lf 100065759658038) (lf 12013887651) (lf 12013887651)) (node (lf 14027382981) (lf 100063612108854) (lf 14027382981) (lf 14027382981)) (node (lf 62129856897103) (lf 8781541966586139164680) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1433759) (lf 963856091224653852) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 7822239228152575868956) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 1053959968602800214) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 7453178241490100633620) (lf 7449862207) (lf 7449862207))) (node (node (lf 47832447049751) (lf 963870384875814966) (lf 47832447049751) (lf 47832447049751)) (node (lf 837769598262853778) (lf 8633895976193365557292) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52232775720983) (lf 936833392740794394) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 7674566195271317061658) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 6845923339) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228309039) (lf 112158239719476) (lf 4228309039) (lf 4228309039)) (node (lf 1008928926440472734) (lf 1103500669920936016) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 7453340383171314171946) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 8191264200311683235902) (lf 77978150488493595035746308)) (node (lf 12819112095) (lf 85772107939868) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 128649974808628) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 6124994647185017716744) (lf 7181475939) (lf 7181475939))) (node (node (lf 1269899) (lf 94568201642028) (lf 1269899) (lf 1269899)) (node (lf 11745419427) (lf 1008923974476496982) (lf 11745419427) (lf 11745419427)) (node (lf 972891882010476680) (lf 8265105227498765598796) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 974947) (lf 7969660049559096819724) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 837764092583575563) (lf 11879456905) (lf 11879456905)) (node (lf 3288719403) (lf 8633995046589074866204) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418129) (lf 1103458883646619656) (lf 62127843418129) (lf 62127843418129)) (node (lf 3326217) (lf 7010456384819777716246) (lf 3326217) (lf 3326217))) (node (node (lf 88520954929289) (lf 102263910498362) (lf 88520954929289) (lf 88520954929289)) (node (lf 100617327796375) (lf 954857686519414828) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076770979996205891734) (lf 909817292534661156) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3375413) (lf 7010510433512864399392) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 88521357631641) (lf 954857689203769388) (lf 88521357631641) (lf 88521357631641)) (node (lf 55531042086981) (lf 918834386253217846) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400242012121219110) (lf 6051252706886319079432) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 123155503964256) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 10201530470) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 963886875201421396) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 6125039685380314759180) (lf 1728691) (lf 1728691))) (node (node (lf 14161191059) (lf 116553870114823) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 1008892085954936860) (lf 12819226795) (lf 12819226795)) (node (lf 5839151123) (lf 1103503963624030216) (lf 5839151123) (lf 5839151123)) (node (lf 3211543) (lf 7674593214670058078230) (lf 3211543) (lf 3211543))) (node (node (lf 32437673615379) (lf 116555078336523) (lf 32437673615379) (lf 32437673615379)) (node (lf 33539064422427) (lf 94566053888044) (lf 33539064422427) (lf 33539064422427)) (node (lf 14564384921) (lf 1103496269324222506) (lf 14564384921) (lf 14564384921)) (node (lf 3162431) (lf 7674755349754201849888) (lf 3162431) (lf 3162431)))) (node (node (node (lf 13221601413) (lf 3473779) (lf 13221601413) (lf 13221601413)) (node (lf 1335331) (lf 128653061865524) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 1008906378800791606) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071986469458690218) (lf 6494019600652427411464) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 81605370723245044590002182) (lf 774704900767711239) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633859947400709554314) (lf 837755296490618908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1062963875027697860) (lf 1053958868554301524) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7986798679) (lf 7674737324360576057356) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108257235091) (lf 128649974415371) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 1008900880973856812) (lf 3691421747) (lf 3691421747)) (node (lf 12544308436063486623764) (lf 1103473178237517846) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3490079) (lf 8191246163922941165590) (lf 3490079) (lf 3490079))) (node (node (lf 33537319477275) (lf 117655797940235) (lf 33537319477275) (lf 33537319477275)) (node (lf 855786745484361882) (lf 1008908577555300404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338127) (lf 1103500669115629636) (lf 6510338127) (lf 6510338127)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1188959098322862084) (lf 3473789) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894341157) (lf 102264782749754) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564335815) (lf 8265096210403906191418) (lf 14564335815) (lf 14564335815)) (node (lf 7449960551) (lf 8781559980984648679432) (lf 7449960551) (lf 7449960551))) (node (node (lf 1187857) (lf 85768618082315) (lf 1187857) (lf 1187857)) (node (lf 11068316686594672508940) (lf 819740900933943324) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027448523) (lf 123152819322976) (lf 14027448523) (lf 14027448523)) (node (lf 210014103650366) (lf 8781388850795878055956) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10256777044239291965446) (lf 100062269456391) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 33538661834789) (lf 7896044227642150830124) (lf 33538661834789) (lf 33538661834789)) (node (lf 52232641372183) (lf 1103490771094913056) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195179) (lf 7674593216869081333786) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 9060679780) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819325103) (lf 116555078336564) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 1103503968992739416) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424597) (lf 7453376411968333201450) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90117) (lf 3424599) (lf 7453340386469849055280) (lf 90117)) (node (lf 4228128799) (lf 8053899271) (lf 4228128799) (lf 4228128799)) (node (lf 12819243169) (lf 117654455762996) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401054597152) (lf 5534653800828964536328) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1122437) (lf 3408255) (lf 1122437) (lf 1122437)) (node (lf 11611185315) (lf 112160387399756) (lf 11611185315) (lf 11611185315)) (node (lf 1630345) (lf 1008908579166224442) (lf 1630345) (lf 1630345)) (node (lf 131407344681134) (lf 5682263784414951669772) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 2214731785) (lf 85769423388683) (lf 2214731785) (lf 2214731785)) (node (lf 95119232770189) (lf 7822257242551085383708) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972619) (lf 1053965465624068192) (lf 14966972619) (lf 14966972619)) (node (lf 3227907) (lf 7453340371076686266388) (lf 3227907) (lf 3227907))) (node (node (lf 118208171548823) (lf 100064887095350) (lf 118208171548823) (lf 118208171548823)) (node (lf 93091568025196665124454420) (lf 7822338316140471222316) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441748119) (lf 1103500666699710496) (lf 119311441748119) (lf 119311441748119)) (node (lf 3440941) (lf 7453367395972985421850) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597573) (lf 3375461) (lf 8781650087062056714310) (lf 1597573)) (node (lf 12819095703) (lf 963856092365504540) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8053899316) (lf 13624713411) (lf 13624713411)) (node (lf 15772442819) (lf 7674521149379438624776) (lf 15772442819) (lf 15772442819))) (node (node (lf 42334217805837) (lf 10201686068) (lf 42334217805837) (lf 42334217805837)) (node (lf 11208532105) (lf 123155503677536) (lf 11208532105) (lf 11208532105)) (node (lf 13893214411) (lf 1008918473562914892) (lf 13893214411) (lf 13893214411)) (node (lf 679987) (lf 7010438364923710062604) (lf 679987) (lf 679987))) (node (node (lf 7674638256168252833928) (lf 94564711235595) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243499) (lf 954848889755303964) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 1103472077786349576) (lf 123709085573325) (lf 123709085573325)) (node (lf 3293453) (lf 6125039690877872898070) (lf 3293453) (lf 3293453))) (node (node (lf 119307280490633) (lf 112159246712908) (lf 119307280490633) (lf 119307280490633)) (node (lf 855784546461073558) (lf 8634040091381441675308) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426882133) (lf 1103478676869480486) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522869) (lf 7453250305681208459296) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 1053936881006100524) (lf 88521223381137) (lf 88521223381137)) (node (lf 11953940561512599404548) (lf 8265096208204882935862) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1630363545429098570) (lf 8781370829800298774536) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 7527046286980775231620) (lf 10201653350) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267569981440010) (lf 6715389547731715719196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12248998395249496195084) (lf 1008922871475208276) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 958549) (lf 7674566187574735667212) (lf 958549) (lf 958549))) (node (node (lf 14161240211) (lf 123154362794036) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 1053928081826037788) (lf 1450033) (lf 1450033)) (node (lf 1761491) (lf 1103472078054785036) (lf 1761491) (lf 1761491)) (node (lf 3162395) (lf 7453250300183650320406) (lf 3162395) (lf 3162395))) (node (node (lf 102815008792731) (lf 116556286296075) (lf 102815008792731) (lf 102815008792731)) (node (lf 11584834534455804051482) (lf 954863182198259764) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1008925627905638552) (lf 1103492971191943216) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3350935) (lf 7453232293481722200100) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3424633) (lf 1105927) (lf 1105927)) (node (lf 11208532131) (lf 954863186761908278) (lf 11208532131) (lf 11208532131)) (node (lf 12027736550504384708614) (lf 100062404050998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726061) (lf 7674701293364533772296) (lf 15906726061) (lf 15906726061))) (node (node (lf 1695889) (lf 819740903148535836) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 85768618278940) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 1008923971792142422) (lf 1695823) (lf 1695823)) (node (lf 8121147481) (lf 8191327223218675843084) (lf 8121147481) (lf 8121147481))) (node (node (lf 117108525670533) (lf 9060679732) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959840803) (lf 94566053478444) (lf 3959840803) (lf 3959840803)) (node (lf 1098997070630109332) (lf 936831193717538838) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3293473) (lf 8781587010278994346006) (lf 3293473) (lf 3293473))) (node (node (lf 10477894764999764770828) (lf 123154362843232) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 4094074909) (lf 102262634922036) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 1103500669249847366) (lf 15101321431) (lf 15101321431)) (node (lf 3375437) (lf 7674755353052736733222) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 548871) (lf 3342681) (lf 7674755358550294872112) (lf 548871)) (node (lf 6375596059) (lf 128650377510923) (lf 6375596059) (lf 6375596059)) (node (lf 12752126112) (lf 117655797940276) (lf 12752126112) (lf 12752126112)) (node (lf 1153045214564909264) (lf 7231754255613330292744) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 1253513) (lf 9060122635) (lf 1253513) (lf 1253513)) (node (lf 56628540137507) (lf 963886878691082324) (lf 56628540137507) (lf 56628540137507)) (node (lf 1777861) (lf 102262635364410) (lf 1777861) (lf 1777861)) (node (lf 62129856716849) (lf 6272559594774731063308) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5436088337) (lf 85771236081692) (lf 5436088337) (lf 5436088337)) (node (lf 130303739076749) (lf 837755299443458076) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 8053899364) (lf 16040845519) (lf 16040845519)) (node (lf 3326211) (lf 8781541973183208931348) (lf 3326211) (lf 3326211))) (node (node (lf 6715326495144419672198) (lf 100064887242806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309031) (lf 918828889500385324) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 1103512761327796256) (lf 122609976631495) (lf 122609976631495)) (node (lf 3408175) (lf 7674755346455666966554) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1204363) (lf 3506533) (lf 1204363) (lf 1204363)) (node (lf 53328528793629) (lf 1053928084913078300) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 7527109351664846848054) (lf 14161600707) (lf 14161600707)) (node (lf 1603345245797105700) (lf 6051225685288554807304) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 95117487743109) (lf 100065759813686) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368201) (lf 123155503841376) (lf 1368201) (lf 1368201)) (node (lf 15772262603) (lf 112158239916108) (lf 15772262603) (lf 15772262603)) (node (lf 2007251) (lf 7674521151578461880332) (lf 2007251) (lf 2007251))) (node (node (lf 1812127763) (lf 94567060668460) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 8265105201110486532124) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 1103486371437723656) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260687) (lf 7674566193072293806102) (lf 3260687) (lf 3260687))) (node (node (lf 972865490711134356) (lf 963886877818667092) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1107989974220062870) (lf 8634085127377715462188) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1549304248486510676) (lf 1103496269055787046) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3277113) (lf 7453340377673756033056) (lf 3277113) (lf 3277113)))) (node (node (node (lf 4630683653) (lf 3457393) (lf 4630683653) (lf 4630683653)) (node (lf 123705863938193) (lf 102264782405684) (lf 123705863938193) (lf 123705863938193)) (node (lf 14295867589) (lf 954863184077553718) (lf 14295867589) (lf 14295867589)) (node (lf 131407546245347) (lf 7010501413119470108680) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 385041) (lf 128653062135914) (lf 385041) (lf 385041)) (node (lf 129204227498147) (lf 8264916049926136627228) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724082885) (lf 1008922872817385556) (lf 114912724082885) (lf 114912724082885)) (node (lf 991351) (lf 7453250294686092181516) (lf 991351) (lf 991351))) (node (node (lf 46732801122323) (lf 6711312395) (lf 46732801122323) (lf 46732801122323)) (node (lf 1369155862660497424) (lf 1053928082765594652) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1728659) (lf 999876090942701580) (lf 1728659) (lf 1728659)) (node (lf 3293467) (lf 7305766419586253045782) (lf 3293467) (lf 3293467))) (node (node (lf 12550643867) (lf 117654455762951) (lf 12550643867) (lf 12550643867)) (node (lf 105015911276699) (lf 100062403674164) (lf 105015911276699) (lf 105015911276699)) (node (lf 14899888330) (lf 1103503966308384816) (lf 14899888330) (lf 14899888330)) (node (lf 3195205) (lf 7453367401470543560740) (lf 3195205) (lf 3195205)))) (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (node (lf 11476983971) (lf 100065759510582) (lf 11476983971) (lf 11476983971)) (node (lf 14430036163) (lf 100063075156022) (lf 14430036163) (lf 14430036163)) (node (lf 62129856929895) (lf 7674737322161552801800) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302663) (lf 918820090991050763) (lf 1302663) (lf 1302663)) (node (lf 24741897609229) (lf 85769960456220) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 117655798054998) (lf 7449747535) (lf 7449747535)) (node (lf 2105581) (lf 7674521155976508391444) (lf 2105581) (lf 2105581))) (node (node (lf 954848892909928580) (lf 954863182198259719) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12282388627) (lf 8264961094718503436332) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1103486372645683226) (lf 1761367) (lf 1761367)) (node (lf 3162407) (lf 7010483408616565243930) (lf 3162407) (lf 3162407))) (node (node (lf 10478020867438799912972) (lf 123154362990688) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4228341815) (lf 112157031759924) (lf 4228341815) (lf 4228341815)) (node (lf 123710025162911) (lf 1103512763877933126) (lf 123710025162911) (lf 123710025162911)) (node (lf 3490125) (lf 8781587019075087368230) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 286739) (lf 3342687) (lf 7453367415764194721854) (lf 286739)) (node (lf 86441664369572614550798358) (lf 8053981195) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17181311136) (lf 123152819290164) (lf 17181311136) (lf 17181311136)) (node (lf 1153045214162190496) (lf 5682272789415183171592) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 352267) (lf 85772108619804) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 1053958871238656084) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14564335753) (lf 954875278034370636) (lf 14564335753) (lf 14564335753)) (node (lf 202317723467824) (lf 7305577262904345001996) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456909) (lf 819749699241558060) (lf 11879456909) (lf 11879456909)) (node (lf 1062944631225090188) (lf 7822338307344378200092) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 128650914381926) (lf 62128917192783) (lf 62128917192783)) (node (lf 3227913) (lf 8191327227616722354196) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929301) (lf 1053944574500093963) (lf 88520954929301) (lf 88520954929301)) (node (lf 34638307581975) (lf 954857685714108460) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571270) (lf 1103486373316771876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260721) (lf 8191291202118238208026) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 1297089471455674396) (lf 819749700382408748) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1613893) (lf 837769594302578742) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 116558434230356) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 10201530468) (lf 1450121) (lf 1450121)) (node (lf 15772246211) (lf 1053954471044661324) (lf 15772246211) (lf 15772246211)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 102263909990452) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 963856090218020892) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1103496267042521096) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 7231871356900223533078) (lf 3178773) (lf 3178773))) (node (node (lf 1269787) (lf 116554944118795) (lf 1269787) (lf 1269787)) (node (lf 20938948662) (lf 94565517000748) (lf 20938948662) (lf 20938948662)) (node (lf 119311441764505) (lf 1103478677137915946) (lf 119311441764505) (lf 119311441764505)) (node (lf 3473723) (lf 7674728328156437577760) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074084997) (lf 3359091) (lf 11074084997) (lf 11074084997)) (node (lf 15100813465) (lf 123155503644724) (lf 15100813465) (lf 15100813465)) (node (lf 954875284410613892) (lf 963870382661222454) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407411765419) (lf 7453232278088559411208) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385055) (lf 10201653368) (lf 385055) (lf 385055)) (node (lf 129205167055019) (lf 774704905331245084) (lf 129205167055019) (lf 129205167055019)) (node (lf 114912724033677) (lf 1053958868151615572) (lf 114912724033677) (lf 114912724033677)) (node (lf 974951) (lf 7453340366678639755276) (lf 974951) (lf 974951))) (node (node (lf 10182981046450943836164) (lf 6845530123) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11879686289) (lf 918828887084269612) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 1103496267847827476) (lf 46734814781461) (lf 46734814781461)) (node (lf 3473693) (lf 7453367393773962166294) (lf 3473693) (lf 3473693))) (node (node (lf 1286173) (lf 1053959967663112203) (lf 1286173) (lf 1286173)) (node (lf 104466155454618) (lf 918836583665713204) (lf 104466155454618) (lf 104466155454618)) (node (lf 122059885199514) (lf 936853183950094398) (lf 122059885199514) (lf 122059885199514)) (node (lf 3227975) (lf 7969903257133114802212) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1630343) (lf 3391869) (lf 1630343) (lf 1630343)) (node (lf 15235113123) (lf 954865385785163834) (lf 15235113123) (lf 15235113123)) (node (lf 14564253893) (lf 7896125300132025040954) (lf 14564253893) (lf 14564253893)) (node (lf 62129856897071) (lf 7674755336560062316552) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1695903) (lf 1008892084880637959) (lf 1695903) (lf 1695903)) (node (lf 33538393350157) (lf 7896026204447548293148) (lf 33538393350157) (lf 33538393350157)) (node (lf 6375989319) (lf 117655798153302) (lf 6375989319) (lf 6375989319)) (node (lf 210014640652382) (lf 6051252713483388846100) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10256632915856606773254) (lf 963870385144250422) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074931) (lf 819749697698054188) (lf 4094074931) (lf 4094074931)) (node (lf 48934106488855) (lf 1103500666297057306) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 8781370839695903424538) (lf 3309863) (lf 3309863))) (node (node (lf 88521223348365) (lf 9328967780) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309023) (lf 963886874261880884) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 999913474338046032) (lf 1843297) (lf 1843297)) (node (lf 3342673) (lf 8781505956480817807402) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 8781587032269226901566) (lf 1106053)) (node (lf 14966595743) (lf 819740904289386524) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 7517012020) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 7010438362724686807048) (lf 6778806339) (lf 6778806339))) (node (node (lf 1400971) (lf 94568201674796) (lf 1400971) (lf 1400971)) (node (lf 12282290339) (lf 117657945538646) (lf 12282290339) (lf 12282290339)) (node (lf 1663051) (lf 963882477154910284) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 8191020978444014092300) (lf 974931) (lf 974931))) (node (node (lf 14026940553) (lf 837764098019508268) (lf 14026940553) (lf 14026940553)) (node (lf 3288719399) (lf 918820093407363100) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1103463281693196296) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178765) (lf 7305604289999667413014) (lf 3178765) (lf 3178765))) (node (node (lf 119307817394327) (lf 112156897542155) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642742935) (lf 954857687056285740) (lf 105015642742935) (lf 105015642742935)) (node (lf 9076798002144061472918) (lf 1103496268921569316) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3391797) (lf 7305658338692754096160) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 10805829789) (lf 963864888458526764) (lf 10805829789) (lf 10805829789)) (node (lf 46734412128261) (lf 918834386387435574) (lf 46734412128261) (lf 46734412128261)) (node (lf 13208400238163494748198) (lf 6125039683181291503624) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 123155503644683) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827831894059) (lf 128653061914730) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 963886875335639124) (lf 44535388921869) (lf 44535388921869)) (node (lf 1108019663920054450) (lf 7010483400919983849484) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10403111059) (lf 116553870114827) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 1008892086491807772) (lf 16040452267) (lf 16040452267)) (node (lf 14430150867) (lf 1103512759717183496) (lf 14430150867) (lf 14430150867)) (node (lf 3227927) (lf 7969741119849947774998) (lf 3227927) (lf 3227927))) (node (node (lf 85231410240267290920763402) (lf 1053958868151468043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576115739) (lf 1053936878858616876) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 1103500667370799146) (lf 15101272277) (lf 15101272277)) (node (lf 3211583) (lf 8191264183819008819232) (lf 3211583) (lf 3211583)))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (node (lf 2617548835) (lf 10201464884) (lf 2617548835) (lf 2617548835)) (node (lf 56630687883331) (lf 1008906378935009334) (lf 56630687883331) (lf 56630687883331)) (node (lf 1071986469458493610) (lf 7453250292487068925960) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187979) (lf 774704900767711243) (lf 1187979) (lf 1187979)) (node (lf 8633913991695816810634) (lf 918820090991247388) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 936861435992506508) (lf 1053958869091172436) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7986798647) (lf 7674755338759085572108) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 128652189450292) (lf 117108525670547) (lf 117108525670547)) (node (lf 3959857203) (lf 94564711301164) (lf 3959857203) (lf 3959857203)) (node (lf 12544308434414017740820) (lf 1103478675795738646) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178785) (lf 8781541974282720559126) (lf 3178785) (lf 3178785))) (node (node (lf 15944730714125) (lf 117657073287254) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094124085) (lf 102261292744756) (lf 4094124085) (lf 4094124085)) (node (lf 6510338079) (lf 1071964471306338372) (lf 6510338079) (lf 6510338079)) (node (lf 3162443) (lf 7453340380972290916390) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1188959098322862084) (lf 3506557) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528357404677) (lf 102264782766138) (lf 55528357404677) (lf 55528357404677)) (node (lf 1712327) (lf 954865383637680186) (lf 1712327) (lf 1712327)) (node (lf 61030076833839) (lf 8191291192222633558024) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1140957193) (lf 85770967498780) (lf 1140957193) (lf 1140957193)) (node (lf 11068316684945203691532) (lf 8633895967397272535068) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027448519) (lf 123153356193888) (lf 14027448519) (lf 14027448519)) (node (lf 2105569) (lf 7453232284685629177876) (lf 2105569) (lf 2105569))) (node (node (lf 84023517546408279781031942) (lf 100064618643510) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094074917) (lf 8264979109117012951084) (lf 4094074917) (lf 4094074917)) (node (lf 65426780905495) (lf 909815093511405600) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244331) (lf 7453250302382673575962) (lf 3244331) (lf 3244331))) (node (node (lf 87971467526284) (lf 8053882891) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819325087) (lf 1053958868151468084) (lf 12819325087) (lf 12819325087)) (node (lf 53332287299617) (lf 1103512765085892696) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473749) (lf 7674755355251759988778) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155653) (lf 3490135) (lf 7453367408067613327408) (lf 155653)) (node (lf 6375612447) (lf 9060679782) (lf 6375612447) (lf 6375612447)) (node (lf 17248542897) (lf 117654589980724) (lf 17248542897) (lf 17248542897)) (node (lf 123710025179345) (lf 6051162634893771505672) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10268844169) (lf 3441023) (lf 10268844169) (lf 10268844169)) (node (lf 11611185285) (lf 112160387416140) (lf 11611185285) (lf 11611185285)) (node (lf 14564335813) (lf 102262635266106) (lf 14564335813) (lf 14564335813)) (node (lf 131407344681134) (lf 5903624713299868942348) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 3288473609) (lf 85769960259591) (lf 3288473609) (lf 3288473609)) (node (lf 130303739125901) (lf 7896044218846057807900) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714443) (lf 1053965466160939104) (lf 16040714443) (lf 16040714443)) (node (lf 3252619) (lf 8781505944386189901844) (lf 3252619) (lf 3252619))) (node (node (lf 118209782161559) (lf 100063611633671) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 7896125292435443646508) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 999887086058979360) (lf 122610110881991) (lf 122610110881991)) (node (lf 3457325) (lf 7453376403172240179226) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204359) (lf 3391845) (lf 8781623070961850581072) (lf 1204359)) (node (lf 14966579351) (lf 1008892088639291420) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 128650377510964) (lf 14161584323) (lf 14161584323)) (node (lf 15772442787) (lf 8191029983444245594120) (lf 15772442787) (lf 15772442787))) (node (node (lf 80999653353768227677749252) (lf 100065759117319) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 123155503693920) (lf 1368229) (lf 1368229)) (node (lf 129206509478091) (lf 1008918474234003532) (lf 129206509478091) (lf 129206509478091)) (node (lf 13651122103079349665842) (lf 7231799293808627335180) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1204243) (lf 94564845453323) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 8634031075386093895708) (lf 7449468971) (lf 7449468971)) (node (lf 15101206735) (lf 1103473177297993736) (lf 15101206735) (lf 15101206735)) (node (lf 3162383) (lf 7010483406417541988374) (lf 3162383) (lf 3162383))) (node (node (lf 119307817394313) (lf 112158239719435) (lf 119307817394313) (lf 119307817394313)) (node (lf 1107989974220161190) (lf 963864886311043116) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526963769431) (lf 1103486373450989606) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178809) (lf 7674611234566125731872) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 2483134469) (lf 2483134469)) (node (lf 10805813401) (lf 94568201453612) (lf 10805813401) (lf 10805813401)) (node (lf 13758931139) (lf 954863183272247350) (lf 13758931139) (lf 13758931139)) (node (lf 1630363545429098538) (lf 6125057697579801018376) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 139275) (lf 10201382923) (lf 139275) (lf 139275)) (node (lf 102816082665643) (lf 6862963500321660567580) (lf 102816082665643) (lf 102816082665643)) (node (lf 1495239061920104460) (lf 1008922871609426004) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958517) (lf 8781370831999322030092) (lf 958517) (lf 958517))) (node (node (lf 7748434236364146507923) (lf 123151745187851) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1369121227842879504) (lf 85769423994908) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430134467) (lf 1103475376589717516) (lf 14430134467) (lf 14430134467)) (node (lf 3195163) (lf 7674611229068567592982) (lf 3195163) (lf 3195163))) (node (node (lf 10671595675) (lf 116557561659476) (lf 10671595675) (lf 10671595675)) (node (lf 11584834534455803985946) (lf 963870381587218484) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 14967005387) (lf 1103496269726875696) (lf 14967005387) (lf 14967005387)) (node (lf 3547567) (lf 7453250307880231714852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (node (lf 11476967587) (lf 963870386016665654) (lf 11476967587) (lf 11476967587)) (node (lf 12027736550504854511622) (lf 100063075139638) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906480301) (lf 7453367386077380771848) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302667) (lf 819740903416971292) (lf 1302667) (lf 1302667)) (node (lf 33538393350187) (lf 85768752496668) (lf 33538393350187) (lf 33538393350187)) (node (lf 5436465227) (lf 1008923972329013334) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 6124994653782087483412) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 702645114753925252) (lf 8053489675) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 3959840787) (lf 6863008545114027376684) (lf 3959840787) (lf 3959840787)) (node (lf 9002984002601856041108) (lf 1103500666028621846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3326241) (lf 8191327228716233981974) (lf 3326241) (lf 3326241))) (node (node (lf 10478020867438799962132) (lf 123152148201483) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4094009373) (lf 954875276826345524) (lf 4094009373) (lf 4094009373)) (node (lf 15101321423) (lf 999907976779907142) (lf 15101321423) (lf 15101321423)) (node (lf 3391821) (lf 7969903258232626429990) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 7969903263730184568880) (lf 155659)) (node (lf 4228112407) (lf 128650914381835) (lf 4228112407) (lf 4228112407)) (node (lf 17181425840) (lf 123152013983796) (lf 17181425840) (lf 17181425840)) (node (lf 1013431976446263456) (lf 7453115184498247565320) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 1138699) (lf 123154362793995) (lf 1138699) (lf 1138699)) (node (lf 56628540203047) (lf 1008922874964869204) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564237449) (lf 7896161338824648720460) (lf 14564237449) (lf 14564237449)) (node (lf 202317723713616) (lf 6493920523659648335884) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 5436219409) (lf 94561490010119) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 8633913981795782049820) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1712209) (lf 128650377511012) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 7674755343157132083220) (lf 3482023) (lf 3482023))) (node (node (lf 7895918115861830975622) (lf 1008908580172857402) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309015) (lf 918828890037256236) (lf 4228309015) (lf 4228309015)) (node (lf 122609976631447) (lf 1103473179177041956) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178801) (lf 7969903251635556663322) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335435) (lf 3539301) (lf 1335435) (lf 1335435)) (node (lf 53328528777233) (lf 85772108431388) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235342531) (lf 7822257256844736544822) (lf 15235342531) (lf 15235342531)) (node (lf 13134604253569890156580) (lf 6125012661583527231496) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 95118293082253) (lf 102264783069242) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879620745) (lf 10201383012) (lf 11879620745) (lf 11879620745)) (node (lf 13893198019) (lf 1053954470105104460) (lf 13893198019) (lf 13893198019)) (node (lf 2007219) (lf 8781325796003048243212) (lf 2007219) (lf 2007219))) (node (node (lf 3422740499) (lf 94566053412875) (lf 3422740499) (lf 3422740499)) (node (lf 91277957943850287122169894) (lf 963856088875843612) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 1103489669972656136) (lf 15101206673) (lf 15101206673)) (node (lf 3293455) (lf 8781370837496880168982) (lf 3293455) (lf 3293455))) (node (node (lf 972861642219094152) (lf 1008922873824018516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8120623157) (lf 1008900882047959084) (lf 8120623157) (lf 8120623157)) (node (lf 1549304248956297302) (lf 1103500667102363686) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3359035) (lf 7674701306558673305632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (node (lf 15100813469) (lf 112160387203124) (lf 15100813469) (lf 15100813469)) (node (lf 13758931077) (lf 954863184614424630) (lf 13758931077) (lf 13758931077)) (node (lf 130307900137643) (lf 7453223270889304653832) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 647185) (lf 10201653360) (lf 647185) (lf 647185)) (node (lf 129205167038635) (lf 774704904525938716) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 116555078467668) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7453277316283856453644) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 9328951348) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702701) (lf 85769960947740) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 1103475377126588436) (lf 1744981) (lf 1744981)) (node (lf 3326235) (lf 7453340372176197894166) (lf 3326235) (lf 3326235))) (node (node (lf 12550660251) (lf 117654455762955) (lf 12550660251) (lf 12550660251)) (node (lf 105015911211163) (lf 1053942375476805684) (lf 105015911211163) (lf 105015911211163)) (node (lf 14899888282) (lf 1103512762401538096) (lf 14899888282) (lf 14899888282)) (node (lf 3227973) (lf 7674728330355460833316) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 12013854883) (lf 1053942378564239414) (lf 12013854883) (lf 12013854883)) (node (lf 14430101703) (lf 100063612026934) (lf 14430101703) (lf 14430101703)) (node (lf 7584211051) (lf 7969885227341442498568) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433735) (lf 954848888546885639) (lf 1433735) (lf 1433735)) (node (lf 33538124898317) (lf 6863008536317934354460) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302214727) (lf 1053959967663243350) (lf 5302214727) (lf 5302214727)) (node (lf 2007277) (lf 8191029990041315360788) (lf 2007277) (lf 2007277))) (node (node (lf 954848893111279748) (lf 954863185621057590) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 12550824099) (lf 819749696892747820) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 909811794976522266) (lf 48934106587207) (lf 48934106587207)) (node (lf 3211559) (lf 7305631313796454940698) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397525) (lf 123153356161035) (lf 88521223397525) (lf 88521223397525)) (node (lf 4228341807) (lf 1053954470104891444) (lf 4228341807) (lf 4228341807)) (node (lf 14967038159) (lf 936859781019861066) (lf 14967038159) (lf 14967038159)) (node (lf 3539277) (lf 8191327237512327004198) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 548883) (lf 3375457) (lf 7674755366246876266558) (lf 548883)) (node (lf 10805829787) (lf 9329115248) (lf 10805829787) (lf 10805829787)) (node (lf 1597507) (lf 123153356161076) (lf 1597507) (lf 1597507)) (node (lf 1859683) (lf 5903633718300100444168) (lf 1859683) (lf 1859683))) (node (node (lf 614411) (lf 85772107743243) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 116558434009172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1712265) (lf 954875278705459276) (lf 1712265) (lf 1712265)) (node (lf 974965) (lf 7453151215494289850380) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 819749693805658123) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693858444) (lf 918820092602056732) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 8053981286) (lf 62128917192781) (lf 62128917192781)) (node (lf 3260681) (lf 8781623037976501747732) (lf 3260681) (lf 3260681))) (node (node (lf 84122774184073) (lf 102263642062906) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841255) (lf 954857685848326188) (lf 105015642841255) (lf 105015642841255)) (node (lf 8191327264458147414166) (lf 1103489671851704356) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3309873) (lf 7453223284083444187168) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 1297089471455674384) (lf 837764098891923500) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 46734412128323) (lf 7822338321638029361206) (lf 46734412128323) (lf 46734412128323)) (node (lf 65427854647335) (lf 7674539163777948139528) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 112710479093893) (lf 117657945825366) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768164659336) (lf 128653061865574) (lf 96768164659336) (lf 96768164659336)) (node (lf 8634004080183119200394) (lf 112158240014412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 10403094675) (lf 112155286732807) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 1008892085149630492) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 1103500665089097736) (lf 5704933443) (lf 5704933443)) (node (lf 3195157) (lf 7305658333195195957270) (lf 3195157) (lf 3195157))) (node (node (lf 32437673631771) (lf 116557561495636) (lf 32437673631771) (lf 32437673631771)) (node (lf 20938948660) (lf 94566053871660) (lf 20938948660) (lf 20938948660)) (node (lf 15101272279) (lf 909820591069544490) (lf 15101272279) (lf 15101272279)) (node (lf 3506491) (lf 7453376406470775062560) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000375941) (lf 3391859) (lf 10000375941) (lf 10000375941)) (node (lf 15100813457) (lf 10201366580) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 8634040096878999814198) (lf 1630279) (lf 1630279)) (node (lf 129207851638955) (lf 7674593206973476683784) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647199) (lf 10201530379) (lf 647199) (lf 647199)) (node (lf 129205167022243) (lf 774704905868115996) (lf 129205167022243) (lf 129205167022243)) (node (lf 130306155323533) (lf 116555749572692) (lf 130306155323533) (lf 130306155323533)) (node (lf 974935) (lf 7674728317161321299980) (lf 974935) (lf 974935))) (node (node (lf 10182981059645083369476) (lf 9328967732) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1450129) (lf 954857684640104492) (lf 1450129) (lf 1450129)) (node (lf 48933972254741) (lf 1103512760522489876) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 7674728322658879438870) (lf 3490077) (lf 3490077))) (node (node (lf 18143888236565) (lf 117656804786262) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466155389082) (lf 954865381221548084) (lf 104466155389082) (lf 104466155389082)) (node (lf 1826911) (lf 1103500668712976446) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 7453250308979743342630) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 8338730055520019054755) (lf 963872585039921210) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630405) (lf 918836586618650682) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 7969903241739952013320) (lf 7584211023) (lf 7584211023))) (node (node (lf 1695919) (lf 1008892087498440732) (lf 1695919) (lf 1695919)) (node (lf 33538124849165) (lf 8264961085922410414108) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449731143) (lf 123152148234336) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 7453205263087864905748) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10256777031044682629126) (lf 1008906381149601846) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 3557187621) (lf 819749698234925100) (lf 3557187621) (lf 3557187621)) (node (lf 52232641470535) (lf 1103472079396962336) (lf 52232641470535) (lf 52232641470535)) (node (lf 3326247) (lf 7453223280784909303834) (lf 3326247) (lf 3326247))) (node (node (lf 87971467575444) (lf 128649974808587) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 1008922871206674484) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 53332690018385) (lf 1071971068376105040) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375445) (lf 7453367404769078444074) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 7674737355146901635140) (lf 1138821)) (node (lf 10671579287) (lf 837755302798901276) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 8053882932) (lf 6644359235) (lf 6644359235)) (node (lf 6778806307) (lf 7231799291609604079624) (lf 6778806307) (lf 6778806307))) (node (node (lf 1663115) (lf 10200973319) (lf 1663115) (lf 1663115)) (node (lf 12282355879) (lf 117657945555030) (lf 12282355879) (lf 12282355879)) (node (lf 12175202411205714526218) (lf 963882477289128012) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974899) (lf 8781316788803793485836) (lf 974899) (lf 974899))) (node (node (lf 11879587985) (lf 918828887084204043) (lf 11879587985) (lf 11879587985)) (node (lf 4228259887) (lf 918820093944234012) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 1103464381204840456) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 3195149) (lf 7453178242589612261398) (lf 3195149) (lf 3195149))) (node (node (lf 119307280507017) (lf 112157031759883) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802505322663) (lf 8265105209906579554348) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798001593970114710) (lf 1103500666968145956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424565) (lf 7453232291282698944544) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 10805829785) (lf 1008900884732313644) (lf 10805829785) (lf 10805829785)) (node (lf 55531042021381) (lf 918834387058524214) (lf 55531042021381) (lf 55531042021381)) (node (lf 108203214782563297027211302) (lf 7010483398720960593928) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7526974222789667537028) (lf 10201653348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90067113590792198824411146) (lf 128653061980266) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 8634040113371674230868) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007157) (lf 7231844329804901122060) (lf 2007157) (lf 2007157))) (node (node (lf 12013723795) (lf 117656804573236) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 1053928081826021404) (lf 12819226791) (lf 12819226791)) (node (lf 1745107) (lf 666609718516678668) (lf 1745107) (lf 1745107)) (node (lf 3277079) (lf 8191102048734865047574) (lf 3277079) (lf 3277079))) (node (node (lf 10404098780955983101962) (lf 116555749425163) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 34638576050203) (lf 94566053969964) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709622493337) (lf 1103486374122078256) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244351) (lf 8781559994178788212768) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (node (lf 2885984291) (lf 10201530420) (lf 2885984291) (lf 2885984291)) (node (lf 56630687948871) (lf 8634085132875273601078) (lf 56630687948871) (lf 56630687948871)) (node (lf 1062978719843958954) (lf 7453277314084833198088) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1187975) (lf 774704907143184412) (lf 1187975) (lf 1187975)) (node (lf 8633913990596238000266) (lf 954848888547082268) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1062963875027697804) (lf 116556286525524) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986667575) (lf 8191264172823892541452) (lf 7986667575) (lf 7986667575))) (node (node (lf 86321931657349) (lf 9060614196) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187619) (lf 94564845518892) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486509076) (lf 1103486372377247766) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211553) (lf 7674755344256643710998) (lf 3211553) (lf 3211553))) (node (node (lf 33537051025429) (lf 123154362826848) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094124077) (lf 102261426962484) (lf 4094124077) (lf 4094124077)) (node (lf 6376054863) (lf 1103512763743715396) (lf 6376054863) (lf 6376054863)) (node (lf 3195211) (lf 7453367402570055188518) (lf 3195211) (lf 3195211)))) (node (node (node (lf 145136138895364) (lf 3539325) (lf 145136138895364) (lf 145136138895364)) (node (lf 55528894275589) (lf 102264782913594) (lf 55528894275589) (lf 55528894275589)) (node (lf 14027382921) (lf 8265105217603160948794) (lf 14027382921) (lf 14027382921)) (node (lf 7449927759) (lf 8781587002582412951560) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 85768752300043) (lf 2214731789) (lf 2214731789)) (node (lf 11068316686594672459788) (lf 819740901605031964) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966989007) (lf 1053965465221382240) (lf 14966989007) (lf 14966989007)) (node (lf 3162371) (lf 7453250299084138692628) (lf 3162371) (lf 3162371))) (node (node (lf 100615582834835) (lf 100062269456395) (lf 100615582834835) (lf 100615582834835)) (node (lf 4094074901) (lf 8633913990591875072044) (lf 4094074901) (lf 4094074901)) (node (lf 103367511432038939215151174) (lf 1103492970118201376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260715) (lf 7674611231267590848538) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 9329115236) (lf 1302559) (lf 1302559)) (node (lf 12819292335) (lf 116555749425204) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401457315920) (lf 1071978764957499486) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490133) (lf 7969903260431649685546) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 286725) (lf 3227993) (lf 7674728336952530599984) (lf 286725)) (node (lf 2080595991) (lf 8053899275) (lf 2080595991) (lf 2080595991)) (node (lf 17248542881) (lf 1053959967663112244) (lf 17248542881) (lf 17248542881)) (node (lf 123710025179297) (lf 6272523563778688778248) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10268844169) (lf 3473791) (lf 10268844169) (lf 10268844169)) (node (lf 94569074278532) (lf 112160387498060) (lf 94569074278532) (lf 94569074278532)) (node (lf 1712325) (lf 102262635282490) (lf 1712325) (lf 1712325)) (node (lf 16040706222) (lf 6051198665889813790732) (lf 16040706222) (lf 16040706222))) (node (node (lf 5435957257) (lf 85770967646236) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 8264979100320919928860) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 123153356292192) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7453367392674450538516) (lf 3293443) (lf 3293443))) (node (node (lf 118209782145171) (lf 100064618807350) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309043) (lf 8265060173910305767468) (lf 4228309043) (lf 4228309043)) (node (lf 122610110881943) (lf 1103503965234642976) (lf 122610110881943) (lf 122610110881943)) (node (lf 3506477) (lf 7674737332057157451802) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1335431) (lf 3424613) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 85772108333084) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 128650914381876) (lf 15235326147) (lf 15235326147)) (node (lf 55531981545509) (lf 8781325793804024987656) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000833945388945089052676) (lf 100065759780918) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 1053965468308422752) (lf 11879637129) (lf 11879637129)) (node (lf 13758980291) (lf 1008918474770874444) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 7305586270103599759372) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 1053936877918584843) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 954848890426392604) (lf 4228243495) (lf 4228243495)) (node (lf 15101206733) (lf 1103475376321282056) (lf 15101206733) (lf 15101206733)) (node (lf 3211535) (lf 7305631311597431685142) (lf 3211535) (lf 3211535))) (node (node (lf 720660063086346376) (lf 112159515148364) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1107989974220161174) (lf 1008900881242652716) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526963769429) (lf 1103489671985922086) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211577) (lf 7453277327278972731424) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630618117) (lf 3408241) (lf 4630618117) (lf 4630618117)) (node (lf 123705863938201) (lf 94568201519148) (lf 123705863938201) (lf 123705863938201)) (node (lf 14295802051) (lf 954863183406465078) (lf 14295802051) (lf 14295802051)) (node (lf 1630363545428901930) (lf 6272631650169745866760) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 139271) (lf 128653062103146) (lf 139271) (lf 139271)) (node (lf 129204361732267) (lf 7527046286976412385308) (lf 129204361732267) (lf 129204361732267)) (node (lf 1495237412451287052) (lf 8634085149367948017748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007253) (lf 7453223273088327909388) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 6711312391) (lf 1220629) (lf 1220629)) (node (lf 1369155862660497452) (lf 85769960865820) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14430134419) (lf 1103478675124649996) (lf 14430134419) (lf 14430134419)) (node (lf 3244315) (lf 7305703369191469744150) (lf 3244315) (lf 3244315))) (node (node (lf 102814874558611) (lf 1008923973335646294) (lf 102814874558611) (lf 102814874558611)) (node (lf 11584825526706189451290) (lf 1008906378532012084) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 14967005339) (lf 1103500667773452336) (lf 14967005339) (lf 14967005339)) (node (lf 3457347) (lf 7453277329477995986980) (lf 3457347) (lf 3457347)))) (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (node (lf 12013838499) (lf 1008906382290452534) (lf 12013838499) (lf 12013838499)) (node (lf 98531217821735768159698950) (lf 100063612010550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307833036972) (lf 8781532959386884407304) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 1433739) (lf 837755296490422279) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 1053928081825628188) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 117654590095446) (lf 5436465223) (lf 5436465223)) (node (lf 25502318652) (lf 7305586274501646270484) (lf 25502318652) (lf 25502318652))) (node (node (lf 954848893111279762) (lf 9329115188) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12550856883) (lf 7527091331768779194412) (lf 12550856883) (lf 12550856883)) (node (lf 1098995421161226388) (lf 1103472078994309146) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195173) (lf 6051252716781923729434) (lf 3195173) (lf 3195173))) (node (node (lf 10478020867438799962124) (lf 1053965465221333003) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564735) (lf 1008918473160097844) (lf 1564735) (lf 1564735)) (node (lf 15101321375) (lf 1103503967784779846) (lf 15101321375) (lf 15101321375)) (node (lf 3440973) (lf 8191264187117543702566) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 286731) (lf 3277151) (lf 8191264192615101841456) (lf 286731)) (node (lf 6375596055) (lf 128652189565034) (lf 6375596055) (lf 6375596055)) (node (lf 17181425824) (lf 123152148201524) (lf 17181425824) (lf 17181425824)) (node (lf 1153045214564909216) (lf 7453151213295266594824) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 106507) (lf 9060532235) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 116558433910868) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1613961) (lf 8265096220299510841420) (lf 1613961) (lf 1613961)) (node (lf 202317723713584) (lf 7010429357724455305228) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 9731940489) (lf 94561490010123) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907620) (lf 837755300114546716) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53331750412365) (lf 128650914381924) (lf 53331750412365) (lf 53331750412365)) (node (lf 3178761) (lf 8191264177221939052564) (lf 3178761) (lf 3178761))) (node (node (lf 7896026205551489900678) (lf 102263910334522) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691307031) (lf 7896161321232462676012) (lf 3691307031) (lf 3691307031)) (node (lf 135804653068487) (lf 1103475378200330276) (lf 135804653068487) (lf 135804653068487)) (node (lf 3211569) (lf 8191264180520473935898) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597579) (lf 3359079) (lf 1597579) (lf 1597579)) (node (lf 1297054836638056464) (lf 85772108496924) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235375299) (lf 8264979114614571089974) (lf 15235375299) (lf 15235375299)) (node (lf 1603345245796859940) (lf 7010456377123196321800) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 112710479126669) (lf 116558434197588) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450149) (lf 128653061865572) (lf 1450149) (lf 1450149)) (node (lf 129206509461699) (lf 112158239932492) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651))) (node (node (lf 5570224147) (lf 94567329103916) (lf 5570224147) (lf 5570224147)) (node (lf 11879702699) (lf 963856089010061340) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1103490769484300296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326223) (lf 7305649325995941199894) (lf 3326223) (lf 3326223))) (node (node (lf 972865490711134344) (lf 1008922871206674443) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 20938407988) (lf 1008900882584829996) (lf 20938407988) (lf 20938407988)) (node (lf 123709622509781) (lf 1103503965637296166) (lf 123709622509781) (lf 123709622509781)) (node (lf 3391803) (lf 8781505950983259668512) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9463472261) (lf 3506545) (lf 9463472261) (lf 9463472261)) (node (lf 10805780625) (lf 116558433779764) (lf 10805780625) (lf 10805780625)) (node (lf 14295801989) (lf 8265105215404137693238) (lf 14295801989) (lf 14295801989)) (node (lf 131407411962059) (lf 7674584199774221926408) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 385035) (lf 10201464843) (lf 385035) (lf 385035)) (node (lf 102816082649251) (lf 774704904660156444) (lf 102816082649251) (lf 102816082649251)) (node (lf 112713566560397) (lf 116555749556308) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 7674638245168773726220) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801122309) (lf 6845530119) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450159) (lf 819749693805723692) (lf 1450159) (lf 1450159)) (node (lf 48933972369477) (lf 1103478675661520916) (lf 48933972369477) (lf 48933972369477)) (node (lf 3375389) (lf 7674701301061115166742) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 117656804704342) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 100063074762804) (lf 102816351084699) (lf 102816351084699)) (node (lf 14899822746) (lf 909831586185822270) (lf 14899822746) (lf 14899822746)) (node (lf 3162439) (lf 7453376408669798318116) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1237127) (lf 3219847) (lf 1237127) (lf 1237127)) (node (lf 15235080355) (lf 100065759592502) (lf 15235080355) (lf 15235080355)) (node (lf 963883583311200390) (lf 1053942376416755766) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7584211047) (lf 8191246156226359771144) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695879) (lf 954848888546885643) (lf 1695879) (lf 1695879)) (node (lf 33538393350181) (lf 7527091322972686172188) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989323) (lf 117655798071382) (lf 6375989323) (lf 6375989323)) (node (lf 17181868268) (lf 6051225691885624573972) (lf 17181868268) (lf 17181868268))) (node (node (lf 1237015) (lf 954863185889493046) (lf 1237015) (lf 1237015)) (node (lf 12550824083) (lf 819749697026965548) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 1103492969715548186) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 7453205266386399789082) (lf 3227943) (lf 3227943))) (node (node (lf 88521223397517) (lf 123154631426144) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341791) (lf 112157702848564) (lf 4228341791) (lf 4228341791)) (node (lf 14967038111) (lf 999910175803162698) (lf 14967038111) (lf 14967038111)) (node (lf 3178833) (lf 7453277332776530870314) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3408225) (lf 7969903271426765963326) (lf 548899)) (node (lf 10805829783) (lf 774704908015599644) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 6845923380) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 6051207670890045292552) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155211) (lf 85772108652572) (lf 1155211) (lf 1155211)) (node (lf 88859811120685952352403462) (lf 116558434074708) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1777801) (lf 954875279242330188) (lf 1777801) (lf 1777801)) (node (lf 958563) (lf 7674512144379207122956) (lf 958563) (lf 958563))) (node (node (lf 10805715081) (lf 819749699509993516) (lf 10805715081) (lf 10805715081)) (node (lf 1433647) (lf 918820092736274460) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 128650914431082) (lf 53331750395921) (lf 53331750395921)) (node (lf 3293449) (lf 5903651740395191353366) (lf 3293449) (lf 3293449))) (node (node (lf 119307280507029) (lf 102262634921995) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015642841239) (lf 8634031084182186917932) (lf 105015642841239) (lf 105015642841239)) (node (lf 9076798002144061571222) (lf 1103490771363348516) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326257) (lf 6272640670563140157472) (lf 3326257) (lf 3326257)))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1297089471455658000) (lf 918828892184739884) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 55531042021443) (lf 8265060179407863906358) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219142) (lf 8191047997842755108872) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 123155503644679) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 10201464934) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 8265105231896812109908) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 6051252709085342334988) (lf 1859763) (lf 1859763))) (node (node (lf 12013707411) (lf 112155286732811) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 1008892085283848220) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 999873891919446024) (lf 5704933395) (lf 5704933395)) (node (lf 3162391) (lf 7453232285785140805654) (lf 3162391) (lf 3162391))) (node (node (lf 32437539397651) (lf 116555078336519) (lf 32437539397651) (lf 32437539397651)) (node (lf 1531963) (lf 1053936877919060012) (lf 1531963) (lf 1531963)) (node (lf 123709622509721) (lf 1103492970789290026) (lf 123709622509721) (lf 123709622509721)) (node (lf 3522875) (lf 7674737335355692335136) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074117765) (lf 3424627) (lf 11074117765) (lf 11074117765)) (node (lf 8264866511433774596240) (lf 10201382964) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 47834057990211) (lf 963870383869182006) (lf 47834057990211) (lf 47834057990211)) (node (lf 1071986469458690250) (lf 8781397851398063046664) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 647215) (lf 10201686136) (lf 647215) (lf 647215)) (node (lf 6862972516324592599178) (lf 819740897712701468) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130305886822541) (lf 116556286443604) (lf 130305886822541) (lf 130305886822541)) (node (lf 974903) (lf 7453376395475658784780) (lf 974903) (lf 974903))) (node (node (lf 86321931657363) (lf 128651921014836) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 963864884029063212) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623812) (lf 1103472078725873686) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 7674737329858134196246) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 117656804851798) (lf 18143888236557) (lf 18143888236557)) (node (lf 102816283967642) (lf 963872580610506804) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510338135) (lf 1103490773510832196) (lf 6510338135) (lf 6510338135)) (node (lf 3293511) (lf 7453277330577507614758) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1188959098322862084) (lf 3441021) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351717) (lf 1008908581313708090) (lf 1351717) (lf 1351717)) (node (lf 13356277897) (lf 7896161328929044070458) (lf 13356277897) (lf 13356277897)) (node (lf 7584210991) (lf 8191264170624869285896) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600842271574581133446) (lf 1008892084880637963) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068316686594672508964) (lf 819740900799725596) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7449862223) (lf 1053965465221365856) (lf 7449862223) (lf 7449862223)) (node (lf 210014640521278) (lf 7453223277486374420500) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777044238822162438) (lf 1008906381418037302) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 3557187605) (lf 7822257251347178405932) (lf 3557187605) (lf 3557187605)) (node (lf 47834326425623) (lf 1103473178908606496) (lf 47834326425623) (lf 47834326425623)) (node (lf 3162411) (lf 7453232287984164061210) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575436) (lf 7517011979) (lf 87971467575436) (lf 87971467575436)) (node (lf 12819325111) (lf 116554944118836) (lf 12819325111) (lf 12819325111)) (node (lf 53332690018337) (lf 1103512764549021776) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391829) (lf 7674728333653995716650) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 7674755370644922777670) (lf 1204357)) (node (lf 12819095707) (lf 918820096091717660) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 128649974825012) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181492323) (lf 7305586267904576503816) (lf 7181492323) (lf 7181492323))) (node (node (lf 1155085) (lf 10201653300) (lf 1155085) (lf 1155085)) (node (lf 819750800901554310) (lf 117657945636950) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291179273090748661770) (lf 963882478497087564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811091) (lf 5903633720499123699724) (lf 811091) (lf 811091))) (node (node (lf 14027071633) (lf 954857684640038923) (lf 14027071633) (lf 14027071633)) (node (lf 7449485359) (lf 7896161312436369653788) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078771728) (lf 1103466580228128776) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3244301) (lf 7674539171474529533974) (lf 3244301) (lf 3244301))) (node (node (lf 88520954912905) (lf 1053954470104891403) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505322647) (lf 963864884968865836) (lf 135802505322647) (lf 135802505322647)) (node (lf 1777753) (lf 1103503965503078436) (lf 1777753) (lf 1777753)) (node (lf 3473717) (lf 7674593220167616217120) (lf 3473717) (lf 3473717)))) (node (node (node (lf 2483101701) (lf 3506539) (lf 2483101701) (lf 2483101701)) (node (lf 123705863954585) (lf 94568201355308) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565911115702338) (lf 918834387595395126) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925227) (lf 7305631303900850290696) (lf 1925227) (lf 1925227))) (node (node (lf 7527046280383705464964) (lf 10201366539) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884478223274941366282) (lf 10201530480) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 963886876006727764) (lf 44535388872717) (lf 44535388872717)) (node (lf 991349) (lf 7305631306099873546252) (lf 991349) (lf 991349))) (node (node (lf 14161207443) (lf 117653515960331) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 85769423978524) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1103463281961631756) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 8781397859094644441110) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845128286218) (lf 116556286296071) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 32439015923739) (lf 837769590141796404) (lf 32439015923739) (lf 32439015923739)) (node (lf 14564368537) (lf 1103489672657010736) (lf 14564368537) (lf 14564368537)) (node (lf 3277119) (lf 8781587015776552484896) (lf 3277119) (lf 3277119)))) (node (node (node (lf 13221798021) (lf 3375481) (lf 13221798021) (lf 13221798021)) (node (lf 3422855203) (lf 837769596450062390) (lf 3422855203) (lf 3422855203)) (node (lf 12027664488512300269574) (lf 1008906379606097974) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1071985919098699946) (lf 7305766411889671651336) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302673) (lf 85765396856843) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 963856087936040988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 1008923970986836054) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577650871) (lf 8781559983183671934988) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108525703317) (lf 7516618763) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 1053936877918650412) (lf 3557187603) (lf 3557187603)) (node (lf 117112149942421) (lf 909809595953266710) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 8781559988681230073878) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 123152013983755) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094124061) (lf 1053944574500094004) (lf 4094124061) (lf 4094124061)) (node (lf 6376054815) (lf 936857581996605510) (lf 6376054815) (lf 6376054815)) (node (lf 3244363) (lf 7674728331454972461094) (lf 3244363) (lf 3244363)))) (node (node (node (lf 145136608681990) (lf 3359103) (lf 145136608681990) (lf 145136608681990)) (node (lf 10773132750418740527108) (lf 954875281389813836) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1777863) (lf 963872582892437562) (lf 1777863) (lf 1777863)) (node (lf 16040935630) (lf 8191327221019652587528) (lf 16040935630) (lf 16040935630))) (node (node (lf 3288473613) (lf 1053928081825431559) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292645) (lf 819740902141902876) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040730831) (lf 123152819339360) (lf 16040730831) (lf 16040730831)) (node (lf 3187075) (lf 7453277320681902964756) (lf 3187075) (lf 3187075))) (node (node (lf 118207768879251) (lf 100064618659894) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557072917) (lf 837764096207568940) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151126) (lf 936836691275677728) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309867) (lf 7453277323980437848090) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 128649974824971) (lf 2214846491) (lf 2214846491)) (node (lf 12819292319) (lf 116556286296116) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315872) (lf 1103512765488545886) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359063) (lf 8191264189316566958122) (lf 3359063) (lf 3359063)))))))
set_option maxRecDepth 524288 in
private def p38933 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4756345834aa3a703d434051d1a2e608d28d1c41b234543e687c80d8a39f0c8485051cd824243ea8e5c7d10fbb21bc3ee50fb81360cbc07b472587160a5a03dc06501b21c94436870f00f6001c851472981b243ec0ba407981b21c94394886d10ba1c3c3e9807908bd47261cd8400a38f16d430951c580e20cc407b51c380fe44dc11a51bb841202448dd51c1871642828dfc50b0d0946f61c990b8a37704ac8dcc393226546de1618013037546d629480f6a3670e1420051b180f644d43bd510d89ca019488651af89e6439a8d6c3410d0946ae19d8684a35344d403d51a780ca01e600480788e5f1cbc06c50bda17a1dea8d2c06502e9468603291a0a347190425051a181b21c94436870f229d41162fc9044a33f44d43f8519d85c60d128cdc72501b14666389885d0f220d2a8cbc06500fd15d62ba903aa147428c148485590ea215435251958fde146a8c6c0652319464e1de83f4a32344d43c8518fa13a01fa8c6c03f00ed462e081831b217146260328078a29f01948a750b980ca441c4088773051e004c00390b8a20f019438b873f220d43e687c82948f7f210c3df50c38bf203648618234a30f43f43a350d1803203648688700a30b20443bf518380de08942c3818ca2ff0824048917e8f9b21743e6518184ca0c423ecc7c30fb145fe1fa81bb0f8220443a547278e4e0362822c0d90a3e4114392517da26e08ba8bdc06501f6029403c9179a26a1c7a8bbc12b02e50af604982bca2eb220c3d7c8750f5d45ce87e875ea2e3210c3be516f857e45b6052916b8efe20443915169812e044c1839122a2cf09140fa51659526053451551638dce218443a8872a2c316740cd859290c72194431515f8e5a03628aec3e7081d456e402881f11111fde43a87f6a2b321743b790a0a2af09342084d0d8cde34328aac6d50bae1bda8a9c2a90819454610f8400a29f010403d514d85520e928a5c36107d60f0a8a4c11121d9451e27f868490ff220443f907e8d131424344514589fe03da8a1c10f2231426e06f80e52135450615f913f81b243443bc513d90da1dda89dc2610c660a5a89cc85d0edd44de3af913590ba1c4a896c069225944ce03380d921f605ea3d6c8810f5944c60798400a25f0afc37fc7770dfe4372896c03d00ed1c76437871ca0771a94373903b10a544ae89386f6a2531afc83f91278dce40ec43f5125a056208a858c6a52162208a891c05701754486049806904c2443c15f876d223f21bc3bc50f9a1f21dba88ec24d0825446e034910ea233025c02780baa1e3013c02881f88e131dac3b986ff0e121c3c3eb90f0a22f1ca406c50f1a1e201ea88ac0d908c21ca4889c85d0fa544463b988110fad443e1308290a21b106c230510b883615e42335109825643da382c067020a036439287290dfe1c14387873b220f01dc0028172a20b02941a2871d220721bc3c75101813a43fe27c80f6a1ef43dc06c50fd90ba1cea87dc73b21f3217439450f78e5643d68278172a1e71c243ca50f180121182877c67916b943b604b81f3213543ae3d2873790da1cda874c067007e040c873c077213b036484e870ea1cb210c3a450e383a608ba870c2e1068942d685a876aa1bf081c0b950dd8f1a0d1286dc3fd01ed4366436876aa1af21bc3a250d58222104a3e7c86d0f9d434e06c874521a321bc39350cf806a0a1a866c0930632431608490c4a15b0364856872ca19701a4147822f21931dac436875aa18f03dc27190c5845e0364861d09d0eb543062008333082542fe099818aa17b1c14389807ea1771cf44218770a17305cc03b90b78e6e42d6436870ea16721bc39a50b19102214a857c109213d42b614790ab8e121dca854c33d0751429e441883990ea20e2852c10b045d428e3b980d90e121cb2850c261051d427e1a280d90f1a42764368724a137015405d509981be425e070840090971a3c386c70d1095425636586f5212740b437250918a1a1362847c8830de94236363844b0ac109be136826f0d75422e127908986aa104a843c22908254216043824f035d420e0c283a8a10310cc270507f8d961bda3cdc8750f3541e6373860120f221ca812c66d204941f61348036a0f71b5c37b507990ea205a789c6c70a7616cc0af85628f3b1b9c789879ca0ef0eb45ad485790ae1a923fcc8650ff141d608f8412a0e7093430947ff91021ffa838c3d307aa0db416c506f90ca1e72836c0af049607da835c249015e07da834c33905ad419e19b82d88f93110400c87c910da1bf2832c66120c712ac26c50618de61a3443f88811089417e2fe886310ca2062133c26704ca0f5a82ec3d307ae026c132833905b1416e2c8858b0289416609b8164a0af064c82ac13302c91ee643687b8a0a7038c0798256a0a31f54827c8430e79413607480ef006d412e360862f20931b9c4138f1390ca21da134c26704d21aea784c50b01ed3bb67898eed0ae63c22823c117042e066412b480d90da2032822c86d0fdd166e19a86868b2b166c35885948c13182437750438436095c820c6fb0ddd40fe2388594a07b1aac377503b910221c281cc26b05ad40de430882590ea209281ac6e70f0a213443c50338d5640c633286eea05f149429680f6a05b217c815c88110fd338e8158cc90b46338a815c5a50b4e32fa814c53f0a8200da813c26b066e0a7a372c6bf0dc9) (ReplayFast.packedGroup 6 0x3acc7bd8f6f011e0b9c13082bf2206484a8b6c20922da01a48d88e5b1d963e8c082803b03ae01de8be8076a363024418e83bd242145b6048831d1faa394c7ce8ec9077a04140eb803b05ce45b23a1d1b11ef63b2c7ea8e5b217e1d0c77e51ed85c20a1a3a1c1db020a08240488129225a1c3c4368743037946c685f831d012647b47788f771c663acc01e8261020a0b9c8d882bea3db024c85f831d04120ef48f6921184c2484416152199c1e076c70651ed81263b2477d82e70252076c1609171037542fe10b806f032642fa1ecc3d923d11c4e048812903aa06ea1ecc48921ea0f647bd8e5b0e26102a8e1c5fb238547063118036a35f04140ea917d22591c4e7ea810500d20c7404b8111235e064c77e838b225a1c3c389886d10ba1dac3c8828f068a096c1708fc500ae091405d51af842e36dc7ea806f0316007c8ac821700de062c0998efd007a04fc0c7810500d208240488db7063a46bc7fe8563225a1c541c5884314c61eac12683b30b4e299a8d7c1050b12161c7fc91af1ffd1e16426878487b30f6420551a9820a42f603290bc8edf07548bb43d981260c7424490f5235209841ec81930ede21743bd82c3077a38cc7788d51216a01a48e04d51820a44b21ecc261042e024c18e806f031600c400f8125027a04cc1ec8d511c663bc4082803d23620afc17082e3050e3dd28d8c069236135460888097077a411c0e980bd0176095c33286fb0dde1b1c3548d510cba45945ef51a98222024c18e848921ea394c7bb8065020a08241de91a903263bec01e812900ee1c3c43687430eee06ec0e99122a353085c037818b02663bec01e8125003e0ef4104810500ca36a4049915903a606ec8d48746a2b3044404b80bd0176456412b4489891247a67bf88111fad477603782170332062a408cfef0ef30c9c3a4c09104c20ef4161877910de1eec10491e8891343d43a491dd1ef6122420547738cca0c3a244c20901221222396c0910ee6124e408874b03791226905806f0332085c0c58133027e063c034831d07160a3c3b988110e5a12247fd810d23da03647ff84e70b223fe2244cefd1b6e124c2448ffd0ac63fd42aa8a62a3bb47742055217824a04cc8239215a42a075c0ea8e94a42b3b040ed8ef4a4270c7490652118ef621743b7c76f00d20c748e0520d82120d12903c2e7225d479e1c59192a3bb01bc0cc821703160494130831d0efe074c8238261012601a418e838b21421dbc42e877b057e0b8c8dbc2b11ee9411e0498209077a481c0dd477fa08e1bec2064749863a3f547bb809304120ef43a48f9d02121bfc76482e703ae0b043bf88110e461d2c90846ff82120ef4104831d021e1bfc170911903a645de117874581261d843ae884310de1df43a291b68dff0c741de810901261bfa881d1030ef11d26049806f042e06640c580310056007c09281331df61d2476480ff05ce010c0ed916da2da0b023a4c1171b521d248239119017a456637d90308e93024c0e981bb0e92210c3be82c30582097417082871f8543d68ee91591fb6400c7f88f4d1f0204ac103831b00d20e3c85090f50ee145668ac8f7f1fae3fbc7a4809104120ef419382610726479a8acc31d21da48348ac8f7b1e863b2c048820902560e4c054c0a92411115e1048fe522e608ba054c0ff00d2096c1788045051e1dcc3b5881110da1cb438387230e7e1e3406c8019015205ec1a484570a223fe423e8ffaa2b30c74049826122b245dc78e5211814a00140dd515984c2024c034831d072648441c98261012601a418e83bd22b20b0a908ceb305ce0afc8acd1590ef5483618e8fd51eee3b2404983bd01fe0b9c37fc6ff05813f867f1847d1fc143b63e990ed1ef648347a1520f8cca1362906c3931fca1cf4421877100d20c74147920b84b648261588fc4a3f3043424a8ffaa1db0c748fc8f1d041a0e4c876920902123dba904c393041a0984034831d21da3dbc8ac92018126043c3af877b045e0afc0e982e1223143b6130809300d2043c85087730ede204442e873f0ef605cc15f812705c243b477851f984c2024c18e9177877a0b0c3bd885d0ede01a418e91fb21413f961048069072645da3e9cfd51eee3cdc03391f9019a04347f184931fca48043bd885d0fa6122423e8fdd1fc215cc20b845ea4033cdc09583bd021e0c749009122a3f33cdc0958fd5077a0c748fc920183a647ec8bf51f9821e0c7488c912305c21bfa8eed1dd24023e0203fc10500fd47768ee8fd51ca63ddc79b91fb0e75448e049809705860b0412e82e122463f0a39dc12b04120ef404981c100ca1d1c42e873b22ed47768fd832723ba38cc7bf91f91e3947761938091041247741de826123cf0b0c3bc886f23cd47768ee8fee88df01cc23751dd864e08248ee47bda1fa1ef2903d171058548162f892038a8617428b8d1710e911f0640887c0a3bb3d0c72d90b9820a42e28c9c32700d208248ee9192a4033f6c8018e611e9a0c6c08291ff840e47f61c790b8a3f70e2c1c68f36a3f3041410690b88fc31f0c3f051f790da1d0a8fac12702e547ce0198452a3e3085c07b51ef806a114a89fd13f05851c960348724a3db043427480d8a3d71cac06c51e98716464a8f3c7bb232547962e08612a3c7048427d80f6a3c304848efc4fd01ed47768ac87bca3b71a2c28e51d98f9e1c3a8ebc34f01ed)) (q (ReplayFast.packedGroup 6 0x44ee1c288531e863fc40828771215643643b087170f1a08bc8c6921303a63f14170909a8cfb04147f8820901220c6c04b8069070a04441d1806f227605f40c98efd1aa21c3c38b90d90fb643cc147829509c60d1412c825b0cfa0b847e2900100ae19fc01b80bf0cc2188c32e513b8746085c6db838522423bf489d825b1f8a015c8ac81d302523fc41048d5122ff1c3c8bdd1f7037945be7fc847b1ff544ee6db821722423bf401e810506360a3c897d0ab0e2e4622890c055224144b60828db71aa2462477e8039224307cc8ac510f85821bfc1ec8385221e39848339119a1561c5c03f510f84c20c6c1c290670eda42ac88f871705860ef403f8e32a13704cc84d8fe99fd21f4e0c686df07491bfe16083d9070a1bfc874473b8fa60b0a37fc73b05820f641c286ff1f463dec885c10903fe442c170914303a60ac418d8fc504b6432a885c31b068a1e4489c9105a4160a3a37fc31b04c21bfc7c08f6f0406042487cd06722724802876c12910f11bfe130831b20ce1db488f82c3057e0ef437f473b85820f641c2873b21d3400c7bf8fef06460ef413082c307571dec89c828e87470e8c35983aa8e771cec7f890e921d943d68888460a1d336dc10b872b2147066415887bb9dfa3f141bf8497091e3ff42b48ff50edf1554527473b85820c6c1ec838504c2419c3b6911f05860afc171873b077a46da39dc2610636419c3b6911f057e1bfe17182b11f910b061ec83851eee3f6c7ea8fd7077a0c8c37f8ec905ce0b043be87bf20d11bfe7bb8fdb04123f5419183bd1fae0f641c280970dfe394c082873b1e6e01bc8748f9d07ea1dbc3dd8efb223e015409982c30582096412e82e1006e428c7e150e99eee08241de90f521d207cc77d50e99eee0ef410490f503a60c8c87450f582220c8c89187d38efa1efc1fa477fa26a462237fcf771fb63f5419183bd1fae36a41ec83850fa61bfc7ce82170efe1cac0e98efb21d304a48bf407f80ca01fa3b7c1ff0edd432e08490caa1bf01948e150cf863244ba851c023219d411e0479104910301a4851487d80d243e2384c06b0e1121ee10090e890f30c8c8234877820e146a43ac31d069521ce04a91a290e30c9c8dd486f80d644ea436c4ef22152196047917a90bb08048fa485b80e6478a42bc2012349214e100918a909b0c84890407d80ca01f2316c6c10c5906ee04881ba851f01a414742bf81260afa0dec0910379070604881c088c701ac231446180d61182052c08f0149127e04a849e88bf01ac22f446780d6119a232c06b08c906fe04881be852701a4149429780d20a5a148c06905210a56034829482f7019c0bd417580ce05d20bbc06702ed05e6033817882e7019c0b9449d812a1272053c08f014d210e28a84c087071b141c1455d8d8615722adc6c30ab5156636185588587024c16144a1812a12822abc6c30aad0b0604982c08c5f1b0431746298d8218a2315c6c10c5520f6432885682632194098483390ca20ca401c8651005209e4328826903f21d442947e590ea1f923a8c8750ea11c0e42e8702900f217440347a990ba1ea23b4c85d0ed11f6e436919a8dfb21b437e47c590da1f6a3dbc7c50f6d1e8e3e287a28f131f143c447578f8a1d5a109c81f0425207640f881c900b207c40247fd903e1ff23f5c81f0fd51d5640f8754883f213420f4837909a20f241ac84d10691fa642687e890532134414470b91021c2a417c881106d204e440882e8f871f0c409480b8f86202a3f9c7c30fe5203e421880e9013210c40447ab90861eaa3b0c8430ec11c0643787008f9721bc3e5476790de1d9a373c87d0dcd216643d86e690a721cc37347c790e21b9a3c5c8790dcd1d6643b86e68d4b216c352473190b21a92385c8530d49107e3e3841e865b1e2c19642138eb2084a098c7310261006638580188e0f1c1c00c47038e060062380c70100311bf637e8018a143040c03bc06500ed41a61de820906460fd2833c069239d4166095806721bd1c4e0ff8712a073026c8335027813641a27f4c05b20b1030e04b80c2817f025c05f44b5813a12d214fc071053d0b7e04d82de85af026c16b42d981360b6216dc09b05b51dde04d903885bb026c16e45638d8e158a0c5c06f0315063e037818e832301bc0c840bd812e02f205dc0970175030604b80c0831b01bc0c645698d8e15a22b2c6c70ac9158636385608acf1b1c2b341d18132074239ec071204d1cae02781f3033e4562249c3d91eee124c0878fd51fd20b84122911881b31cf4421872b0eee03627f4c219021e025c10380671fae0c640498777213d124e10c804f1fae3f546d4915903a6124c1718fe185623f0a3cac34122891dde03684e301ee0d047f484eb09ea3f82249c319012604ac103834509261e52244c319012644ba1ecd0f507b212247ed476b83fe46ba244c48908151cd6027816489133fc41308f810122400c18d90bf1e06122476980ff05ce010c0ed916e89133e0485f8f0302523fc4130809120060c6c0348dcf012e04442448e61020a00f4896870f0e2221b443786fd0ed61ddc39a8019221e428415f86210db60e2417082e305ca3f2402b80bb22fb074c8b6c1530e8714d481d448981223fc48018489021a125480a4489a3ba00c4027848905c20b8c1438fc88913098418d912e87b343d424483d923d20c743a1916d1eee) (q (ReplayFast.packedGroup 6 0x36413080690632024c1608ef50252354401e870f0e22436489e86fd21660a3c88d82bf058618841c286db05c20b941df880922d92a4e0fa80ba90130edc0e990990175101e18580d9080e0b023a1c269050d1a068558717232d101e340840700ae041418c842700fd1cd608291b0880f45fc10c826100d20c64049920b1e62066c0c98fd3080e3bdc17082e50252354401e870f0e221c5437e90d921662024147911b070a1b6c1c486210e6a007c02c81911f9615ac2aa8155075a16aa39acd99022245f405d46818d02446402b811104321c1c17080bb03a64524172826106320a3c1c4911b0db60e149058069012601fc387871121660d1c7748d5f025200f437e81530c421d0a383c261063246a415f468180ea0ad2203c10504c20c648d782bf1dee1dec89a8d50868f3cdc0c5430b8e0e043407f830b1db61254706430b8e0e04341858e41092a3ee2185c10d01f2036416087351a6239cc549805706160b8491080be86170b0406c87351526098418c82bf223e1e3c9058e211a62101c1a386ef06161a02549c2610632393417182bf0ef644e414783851526383c85f921c95271da472647358582086408680f901b2013c54981f3033e02f412b87350a4e04cc732522189aa19f2549c2b11525487e26a80be9ccb482c7ae4a93821a125478687691fa11c8e331830e8e0f0364130831905822a4c3838ec11c820b9c15f877b230a44e4391828f070a3994910920b1e52088c099818a9ccb3b0490a921f1de91c1e13080690632024c9128e0d05ce213415f877b230a43f489c8723051e0e1491590bf1c42081c095817522be15ac22e84e31cd211bc20a84210e0e011c732522b9c1a486490f8e0ea4531dc43d583aea44b0ac49125227a4163aa2912c2612447024c24990cf05ce3b1a90fc04301492a4e06c8a93243e390424982b11f2948860ca9106a43f0984049914905c2433a90ed20b1c412a4e06c826115262aec720521b89c619c407b83411f79441e9058f289577024c88390ce9527036416081111526383c3b48e4d00ae3f8c17080bb243609146988abaa437383c3b48e4d241638847f182e10d03015c08880bb017e34c410c8407048a1bbc26a86611ce63cdc345818b1cf20ff434051a58cc21bba549d1a505c2450c1228a92a42741243164a9385c6013c08882e1017e484c1588a929e6f00c41434a939e6e125c24784951fa615a426c85550cc22a4a909c2b11ded482e1c79067217641628e7c34101ed469606c8fe384c2122279bc2b1091e3f2a390c7210ec208ba06cc0d91f3a042479b8e53234a019408481ff0632024c2498fc300ae473c170920b03a602ec08a8fe3232e484638787150e2e1f6c3b090f3046a144c1a5520b821247d611791e98ebe478e89a9196a39f0c640498345219e1e44003877ea38707fc0ea803d214146ee26980bea35f097401f913a9e6f036479b51a59d92075c17383190126411c00390cea337198c188516b808a0974052916b057d3cde79b8f9ca20f0b847f0c1f522853cde0848fe10927024c171849281b303647648f371ca600ec07f82e706320d143bf87909e6f3cdc7f04fe7a16e462279bc0ff05ce024c249c25d219d03662498385058208648838efb0ed23f0c7f380d9021a04147f184951ca5036602b8111012e0c6404980d91ca600f48c484278e2e43cc79b4425884e109435d518b80ae0c2c26b80be9e6f044412291a481b30e1410c81991e6e019c10380d920b13f9e10c8385220e3bec3b48fc300ae36a48ac81d3235e394c0328105007a462c8c48f370e1e1c5c879839f00de36a410c8111012e0c6404983fd233603dc018826909c606343ed858d04163f9a8d7c219070a441c77d87691fc1468e10587da9577044433e8057061602fc3308abaa20f36a418c91490e5644841708e530326041479b8207220e41648c2904f057e1c5400391888927124c7298105058245fc7e191a31df607cc8d79196a3473f0c082803d2312468c12291aea3631a2c275851ca35f1c5c879805702220c648d2d0e10175468e01e810523121c5c8798057043236a418c915903a6462c79b818b0062466e02b91ed0689462e01e8105231204a438791f7040e06f28bfc105063200fc171825d22770afc3bf877a89270b046d482190e563bec3b48fc3221e3cdc249810d092a3f8a887c04f23ba00c4874c287061619f23b4c31905c601241ec467d880e1bba1ecc25d06fe0afc13f87690ef50b061ec8385058219f487450ed83b643b233ec67d0815426e42c8fe9903a17f237fc31b01fe011417890468cfb0f6416086ff1ef619f476580ff070a400c72d803b225e3fc476583a31cb60c6c1c2828f0026096c7e2909b042e074c0ed8efd032604cc7f450dd8fd6216284dc03b01fe08248bf9188a007482407f831b04b60bc414790d921b91bfe160831b0cfa0f641c282610dfe3acc17383ab87560afa37fc26106360eac37f4811a272419a37fc2c3057e0ef41738ed28cfb0b0433e900310223dfa33ec6ff05820f641c2910f1ef63fc472d8209020a19f47d188530ed63d0c77e80552136065c7fe90df1ff6045489d8007214246240e98717233602ea89dc31b051e432c86c81d30f1a462c05d509b870a214c7a18ff1020a0c6c89d828f000e096c85091891f8a074c38b909b233743cc8c5c2e12425) (ReplayFast.packedGroup 6 0x55430b84370c6614d420f87308913086418d8e5b23fe3d0c1a58db7225a44848ac870f0e221c5c77e81d321b242cc8798129007a05441bf8fc5068e0a3c12c90e8884f0d047844347870a43841a3434b812201a401c805500ae01648c48efd1f8a3fd4388812904b60dfc85987670e02055421b82808427064c77e84271aa102a606c80531ef6084c76580a9040e3d0c244834a89270e3c82c90bb052902a602982131d9603647bd834b0152122685f8385200502a6048831b1e8604ac054434b85623dec7658efd03b61bfc7e240a9871e02a2109c2c1043203640298f7b1b6e0c6c39582130696081c8518f428697025c0488069220a045c03682192156457c185c4e31f9e03dc7fd8341200211f427a8ff8842708646db872b070a0e3c7a18199221e1eea029c0d904c2014c17380ff0911014e06c80531d66098404982c1042608a40848493219e3dd41708057061607f406a8201040a3c747c7834b1c6619c43b481151f161c1c0e9822b018612dc8cb919f0a351da66b780bb017e074c3838f8b09fa3662383c1330e0e065c7c685fb23d208da383c18b23060e147c690670bf61dc43b082368ce30c2c0fe82610212024c86782e109263dd418d8ef11aa21c3c86c913d20ce0b0c1c283b7212e015c1148a928697124c7ba80570126433c170810f017e2aec0ca8f110a42149c902430b8212124c7ba805704c2024c86782e1061638cc1a58ef11dee04547268f8a8697042418d8069007a3544850870f0e2a1c5c0e987db0ec243cc05d8235069604542898f8a861709840848093219e0b8404b831b00d201b408791432402074c89c90cd219608bc88d84e3071e1d8c78e90f304460d2c07b867106823e42109c0d900a63acc6b7826106360b047b782190426452489082e103260afc78e877b071e2042109c0531d663dbc06c82c1061638cc8bf8f7500ae1c1c06a80c902220864130831b07ce3bc46a8870f0e32436489e87f320ce0afc1618385071e0e2417082e51e3a0f0c05f87b5096e084c3b48f8b068e066c7c685f50a351da66b79220861708646b7872b06151cd627e85f08e0f08646b7831b0e0e1cac8908e33032604148fe8f1c8e0f1c1c08681051f16125471947079de2044410c809701260c6c034830b1c66354438790d90fb6419c271838f1e3a01bc07b83411f2213ac27a8f8b08f63e12185cef10ed246da029c0d905820c2c3838109012607fc18d806900a638348cb870f0e2e43643ed90f32236138c39a4053a44e0984084922303fe08a40298d4903a6485476fc19520a93526084831b00d2433411784e30ebe1d8c89c90f322361cd61a586711e1e3b7a383c30b01b20b04383873503fe042413080931a92433c1708ef701c2037c7834e4d9c9a465a783c109232e098418d8fca9def01540848edb8176074c8fa4ed78bf6465c89b82309c9b0424049831b00d248426a4d17f03fe04241308093063601a4905876b219e3ba477b82e100de015c6a481151e1a484489d4d49812e02ec05f81d3219a42846a4804109a63c1a39ac1090926393402b82610126433c17081ff2416388476d81d303aa02ec70780e3022a39cc82a81971cea17ec11a87350d163b5a76ec7ab0ee13b6e084831b00d2433411784e30ebe1d8c89c90f322360d2c3388ed79e1e39e2383c30b01b20b048d48edd2362013c08781ff0212098418d80691dae3b6c0ca82e105c63cc405f90cd240208bc27191390ec6446c879834b0ce23d7c1a087070d0546c690580d89b3313546cc51a9861603640e9914305c23b6a8bec38f20b145ae175916aa2e70d6c1e05171897e029a06ccf7701b23f527e9cfd309ce01cc8044fcf9f9e139c0398ff8a2db1eb43e3513b81f2465a383c6610e0d44662fb8571046245cc0ba4fd389d23f4c113900e9fc715e40bd4fd389c613ac7e8c0f7068240427e7c4e91f9e089c7ff4fcf89c613ac07b834120013b5e0ff826100d2125476b4f0f86821a1a76bc04f04523b5c17082e30176074c7888f0f21993c4605f8f1109b23cde37584129e23112c79b81689e1f3f4427384831f9d3b761858109045203641308aba9db704247f14ed7821212226ccc609240935262718f0d09d213ac7878f11044e473a39ac3190ec643cc1a547078cba18941434459884211ba203c2e1017d0c2e06c826106320c2c082840708b21cd47604459880e0c2c06c870708b11cd6173803b22751c1e1308735020a489c6cc90be88b3101c185810501b20984034831901261c1c17282e71a923a549138129007a35443878711226a436489e86fd21660a3c88d82c30c420e441c48edd1db63f4c22c847b1dad3b7631081291a920c640498edd1fa7445c0da916c9dbb1054271845909d23b5c76e88098b2211ba39ac1050632024c9034407880e0c2c08280d904c20c64160880924163ca4111873501c2465c7e5c70f21b244f414782c3070a0edc2004735a4163ca409981051b3245fc7ca8057012e482c794870705c202fc25b822300de041413080690632024c0c887351f72134c7d8804123121c3c38b913521b244f4879911b05863f2c88b820b03723eec37e8591082e3ed27e5d21b06951cd60828319232e1c3c38c913d0fe60b0c39a83b71f7a0d042004d99870a1a048334d7b8ad611ba6afc1bb22e20b0a404c407061645fc7ca80571af6)))) (q (q (ReplayFast.packedGroup 6 0x1eec0e9872b064209840498069115a398470683bd0412025c161877b223e43f43938fe509c63884764c06f23e122b6395832104c2024c034805300da397476983bd04120b0c3bd911f21fa1c9c7f284e31d52085c0cc80f707aa22b272ec351228539368be8f4c8f77074c3dd872a9b6b08240ff8faa9b33074c8a180bb1c8201540ea8e0e8f77014c1908261069a1eec55dced30e770ef4104838b0e751eee8a191e71cc11cae0298f770152394c3958ec90f7636647ce81ff157601de07d803b00ed36a63bf875e9b33014c20187ba9a9303ec01d91889577075c2018f9c8f7702a4729872b1d9203ec01d8fd51eee3f6c3dd876b0e1e46223ddcf771faa02a4729872b1d9203ec01d918903ae3e740ed8efb1fb61c3c3dc8763a0d20e1485f91fa8e57014c08980a91ca63ddc7ea8da90e563e7408187630ede3f6c3dd803f00823f0c7ee8a93a3161bfa3ddc1ff21411dbe3b5870f2312001400388788ed70ef419191f7227a1e5400982c28ec7044c0e981d51df601541a880ba8e57014c0548fd51eee1dbc3958e530ed607cc77d8129007a1e543b187468f2b0ef410481ba8edf014c0548fd51eee074c395876b9ca645a47e1803f02260c8c1de91230ed31dec3b1d13500f91cc619183bd02a91cae2018fda8e430fec07b40a58e420292389c333044e4782383c227084d1bfe20286ee858316c429d908c836f17ec28d415583fe45da06cc41708bd010e021815481530acc029c0531efe3fbc7eb82c1015239749058f4901b23e9c0ff81b706163b321cbc70f232d06de04b810303fe088c0378091064201a48cb870f21b21f6c8338385036e045480591c3072e3bfc269c133032106de7e981b7201611ec80440d99fde482c7a4832101b203e408380fb20163b3404b847b2012163480886332236134c85581f30e2e3bfc01e807c8b1b088c037879489a70c84426911b05c242ac05d8717007201f21a3d0b500f903669058f49044601bc1308091064201a48cb870f0e22436489e871d2166419c88d82c3070a42fc77f8129007a1bf420a80d91d9a076c8b58153014e3f1c2a684b7086a4014140c05f08a503660488069012e044406c9009036e18cc3ed90110416109c80740d98252024423f847b08ea403480590051fa615543ed81b502a502a602980a91f4e3fbc16080d902160d1a0dbc4e309ea3f4206ccfd71efe3e9c06c8ecd03ae0c8414040d9812e043c15881ff1fae0984048832100d23f1c2478495092e120c802900b201a402402685fb1fa6105c39387db223e1c043ad82c3036e08c2054c05301b202a47668101068f1254805415585d60f62054c0531fde3f5c7bf920b1e92066416082191b86013c395915901523bfc0e983850252419c3b690b30092055206cc0531fde3f5c7bf920b1e920364766826106420d1c1c290670eda447c15f82eb02a90e5e27384e9201216448074347864242fc77f81db050345ac0aac2b11f8d03660298fef1fae3dfc9058f490332045c160821900da0984048832100d2370c027872b22b23bfc0e9812901520e141cf90670eda42ac859911f057e0b8406c915f0416403c0248fc7050e00c4134858d03190126024837f02a1036604b821909c6436a054c1991b8608643958eff221e3f1c1bf8497091e40342b4876f2009014e06c80531ef60b040548fa303fe055472d82811d960c2e01d81d721410a06034831b012204240ff91ff1e861dac77e830b1ff60d2c140430b8266437c7fe819723063ffc27490c28503042408a828103a608bc8508763008243cc7fa834509a6101a140c115017602f417084d3068a3fd43c880410efd05567d18f7b02aa075c37f9208842745b41e0415582aa442c76541559d96043c04b831b042645f47a1822300da07fc08480911b6a01a41f3838507120a040ca8efd02520754117875f0eba1d8c3ad913921ae43cc3ed8713068a138c1ee83c101ee1ecc1a0878520020bec02481548503043c04b822300da07fc048818b02663bf40ea822f0eb60c2c3ed421383fe042439f873721e61d6c1a2822f05c2074c0eb91431d9502a602980a9020a47e472d40a98582086406c80531ef6024418d80a91cb647fc7a182131d9600ec8c4870f0e221f3c86c871d21660e5c06a820b1ffe0d1c0cd81931ffa3bf409481db02a2054c052837f0aaa0b847e28ff500be0a041478259050d0a0618d84751ff20a041488671802e1182140c281200212262858f0e868f396c01d91890e1e43643e7831b23fe3d0c1a3801f031a062c2b58591070a3fe4147801708bd0d1e72d803b23121c4438e870f21b21f3c18d91ff1e860d1c1478259002e096c7e284891dfa04cc0c6856b0b22117c7fc44899cb600ec0ed91ed01490e5e72d803b23121c3c8fb831b23fe3d0c10c809100d21f6c3388489003e0e5c0c6467183263bf420fc129083d1226034831b0122396c01d91890e1e1f6c86c91f723fe3d0c10c8347051e004c1cb818d02663bf420fc1db03790e5e1cb8fff09d213cc8b7439789c616447fc84f51e1e40021a3ce5b0076462438b90f30e2242cc1c2818b217e049477e81db02a20dfc1a38fc48427014c06c831b1ef602a472d91ff1e860b041a5821309110e461cf83970d750a06034828b0c661c047fc84150a0e20220aac38907221d9c859806904b60dfc14082910e02) (q (ReplayFast.packedGroup 6 0x98406580f90696088c0998195031a062c1c290670eda05a488f853b0b620afc8468406869703e42018055220e042c7328231080a482c6b086ee84630c2490f40438462010c0aace0d01fa100c72040438192032c2019215069604a4156804301fa3b1c0aa917b0e65010e76080431f290eae91380fd220d08c619980c9019603e404b83ab1c1e04a420182311c82042c739920b1c42088c2c6885b1cf239a4319872d22350eae20183511fc10c2e029872b04c2054c06582b306150d2e77a80fd1d290c2e39d8e608463383c0ea8e4082a7054c029872b07561d147bd82311d96100c7d181ff061508c63bc87631dfa0ccc7bd809702260d2c0f98fa3232e07fc04880690e1e1c5489a87370ec245f41188f4300de088c0cb84e3222e0ca4800858d084e3fec2fc8ffe8ef33dec0e9834b1d96075c2018fa286973dec6db8113069602ec18486fe8ec73dec20191c31f451d161d581530e56014c7f88327071614d41578fc48a6b096c8c690b5051d0eae0a980a91cb50556094804882a71cac029815502a60eac29a8eb3007635b41f3832104c2462438790d9227a419c16182bf07ba0d8438dd16d078514d608983ab1ade14d438d870f231a46247ba804115263e0a38dc113012e0ccc19090d920ce446c201838f1ede3c7410281971f1e142c2838f910c663e1229ac113012e0ccc1cb8321012601a486c87db20ce138c1c781971e390eae29a81ff03fa0ccc19082610756100c760803b0e351886283846e875714d42018113012e082c0ff80d503fa0ccc19083ab1f7601bc0cb84270a0e3ef47da86330e12446a29ac621080614d238dd0bd05860edc8c4870f21b21c6a29ac261064242f416183b70666465c38790d920ce0e1429a822308011cc63ce83828a6b0c84913830b0a6918862018333012e044c19080690126465c38787db09c6065c130913d057e0b8438a87610e6e14d431091c30e611886089805521c602ea29ad1ff1e51065e037822301ed054e0aa815300a61cac0cb8f811d6600ec8c4870f07d3436476641979f02065c1018f6f07d21c3c8c691891eea00f48b481f31de10fa6190826121b244f483383e90585065e7c081971ede044c19082610716419c3b687712156447c3b08717057e08bc8c482e103a600e405d41979f020c84130838b20ce1db4855911f0e2e0afc8c482e1007a4524778415382aa1cac190809300d2014c0a98113023a04846da87631da63eac80a803b03ae482c8e18ed723123d3478190170e1e04cc0cb91830fb613a480c441f807612fc8c481b9a2f2029a0cfc7190fe6147a0a9c1550e560c84130809300d2014c3a2841f041236d40cf8ed300764624387871121b244f438e90b320ce0b0c15f8385036a06e417590bf014e1bf47e48f03096e10540a9854d086a0a04809419f8412373c6da832104c2024c0348343013e067c8a48f03025200f48c4870f0e22436489e86fd2166419c88d82c3057e188436d83bf077206d40a985350e161e0402482fc8edf1024377441f80a61cac0aa841f0e891dae330865c883f107c3b591e71da60c2c7d5476b86421d8c7d591c31e0601540cf8eda8ec70c8413083bd217a0b0a20fc76323ce3b4c01d91890e1e47dc86c9067070a42fc20f8f028ec7085c037832104c201a404b809306a20d3c8a480f709c6457c88b9185226a0b0c8c483bd007a3c0a3a2c32104c21d8c7a683bd0ede0b0c0e9877b226a46348c48f3100761d123b1c32123fd1d168b48ea8833f0b8418391af1f9105563958053033e05540dfc2b31c65055619981bf01be0464089811d1c1a39040eb81ff02a906fe15984031c82482c710822300de0ccc0df8e0d03ae07fc11181558642055411783b70ebe44e438dd1b320cd06fe0ff832104c2024c03480970e3603dc0df8d988e6345f4774471b8642024c03490c6875707fc1038f28837f0b842719140833f1cac1908261012601a4029819f0232044c08e81211c6639847208e0d1b6a39cc1de81d70e8a357c161876b0462001488f871b0e4e143c053419f8e56014c0cf8f811c6606fc7b782030ec63acc1d58f1d0e620e2c11788110ebd1cc60e981df1de2014476f43ab87261d8c75987310642098417583aa8ec706fc7b78203064209841c590f8837f0c840df81d30ec63acc8b587308ec707cc778838b055a3dd4833837f24511cc61568f74837f0c8413081bf1d660ab47ba82eb1ded06fe190826122860b8477b419f8e560c8413080530f76067c6da8763037e0c848b588ad064245ac15687311f291d8e04f832104c2074c0eb92151c823eac02883bd05861dec87e8fe51e52485c0ca8164833f0c84130819f0ec639841de90ed0f7e0b0a3b1c32122d622b41908261077a21e416181250ef644e472e8abb23b9067e04f832104c2074c0ed819f1cc248641de82c30ec61df20cfc7791e0601440cf920b20aa3d3272ed1fb20cd1eee395832104c21eec72e8db5015206fe73083bd05861df487281be9cbb1eec395832104c202a473083bd10f20b0c09487bf8efa383c3b1c7bf0ec52aee1c29066915b0ab47e447bb80a61cac1908261012601a43dd88ad1b6a2aec7308e0d077a025c161877b223e43f43938fe509c6388403780f7044a39dc27b86871cf12aee19082611cba2aea77bc2bf0ef644e4766c38b20cd39760e98e5c915b) (ReplayFast.packedGroup 6 0x27442a18f091e86249447e866307be37444c849538d7e023c04a89f10872131c3f4878b0fce1fe42ae837d12a535064f88d6f1076209c41786190d7e18ac3e3837b12a51d4e4f888390ea635bc4ff4a018896159a3a9ca010fca130c04a8db713ca1d4c4dc853d0ace10cc4218d408ea727c441c87e509861b2c35f85a7103e35f43728f09133a21a425589251b3220747c7843320ca3acc28688fd0bfa180c2ea81e10ea6172a7c7c7f7104a18a434f85569b6f27c43f284c3012a023c6db899d1f1a26e421c84c69f1b14f47c2c5bb0ac536de4f88839104a130c6cc8db7137214f42b384330c521854255865d0cae172c19d85e50d0d36de2558f85086636da7c2c3ab13a2168c7c1c5330fee155a7c0c53d0acd3ace05c8eb29eff02e40e581f88c8f1f1c41786469eef1b7c2ce4f758dbe0e9a410c8211e053d7e29d85649e87091c7a14f498df6182a7a1c4c31e0f022c0d84efd8f1620dc3244ee98a76158a6dbc52720c935ae2dd85609a83112c4ce488f8dbe06141d344c389863bf450044c39e0e130c4f281471b6e41047a18991111e0234048808f12a60f8c1f088fd124a3ba40e58d6b0b9a35041fd83f90bca02b407b4f4387b6254a6e8c6fb1ba13cc616683d69ba337441f3895320fe0f8c2ea8efb11f936de35f88590eaa1afc048808f0f8e07a43d688fd1b6e264477481cb22523c462ea85cc9dfb051c35f8091012a023c0498f110f8e1e2c42c882f0fd21d5478181e913fe23f4330899d13e2131c21c8efd13713c4637584c313ca1b2c04a80931e2227fc3368f03107620dc41c8863110e211c37985d50d1a1b94286859f0c153c4633189251e130f844a94f07828e1b2c298853d0a8626e44e885a31deb3bd42ac4f038cda191a774c3e703960f4c35690409b6f024404983c507ce260637d824d081d130e26189b90b4e051c4c088170fee15642ae84330d3e20e43f28ee90ea61afc04a808f0126207c2628649133a27fc25586610ba2137c0f88db711f926060a38ee9098626e42d38753012a023c04985fd0baa260443087e50fee20e42ac869f098a19244ce89ff1dbf12ac2e5498189863b7c4dc4821905e1f8a3a9c5310a8615644e887f70bae1d4a261c53d09851d4e40b85fc89873ba40a38091012a023c77e88fd118a254c1f181e90ea61d5c3f48821098617f41d685d50bae26044e88eff8dbe06142d985969df7072c2e644c38b3e42342b0899d0866130a774c1470d7e02440478ee913723bec2d285fb13a2231478988fd12a6078c1f18ed69df73ba44dc86cb0dca21843a88efb11fa3bf60af88c49df7051c048808f1b6e07a240cc81910c61b9277bc6cb1deb1ff443486e49de31fe42ac4ee98b4e14340a386cb012a024c37288610fee20e42ac855d0d3e10cc32489ff20ca267428a8a009dbf169c76dc6cb0dc93b5e3ab86e69da710cc3144ecf82c6159a765c82f0f8d3b1e28685fc9d6707ec27082290a1a180a73bc53d0b9539960af85629cc31e143d94e5d829a07a272dc5bb0c151d3e3d6874e9c9b0b3432c4e0f8f8e0d6c3d683c69c1b458c3724dd18dde1ab44a983db07c226444928dcf859a0f426dbc3e312a536d61ad83c69b3319844ff8d6f13e135f604a808f157535be04a8093152535b63728d6190c620ea6afc35108192aee28a84c49527186432448ad86720f348a848798122025404781e3098a21363f487528faf01a43eb91132156445c00782909023025427887da901f025c08880f68f7f016405e47bb820e03ec0828ece8efb1d14230477b8436047c8ef477980ce15e4436905102f51dbe18e83f48ed301043b1c10523111d268af87c107e91d168ec91888e77013c05e473382764772396c5ed0e57150c2e5460d843a04ec0e8442d8cca137a215c38d02e5101e2e0860c87b308341c981728757150c2f185ca8697062c0c8858703610d1e09a821503da0742185c1d10286172a161c09100d20c9c10490ac8463203c2f041558c4a47020a9c39320d104a6216842b0d7502a63ec845e80a7024c19183bd227d010e029872b02a603e406580431b6e02a472d8103020e03ec7d18ffb1d9608c46db81291f8a015c0aa41298806096c77e803d1fe20e2c1a3828e818b0e4c7f290bb051d010e0a980f90e56014c0218103020e03ec0628d6f1ede3e2c75981291de208c602a815584621dba094c4031f0200f41c5834720cd03160a9804301f6040c065872b00a60314760874908063b4a062c1530086041c08180f900a6031402a8129080635f42038fb8825303140a9804302061cac13080cb02521cec7d5412984c2452417082bf0ef643f489c9067070a42fc8fd8e4c818b054c021872b00a605541998097020e040c13080c5019603e403484031dea3ee4094803d220e088c2c6885b1f7a3ed4319911b109a1db41708701082e3ec402c91ba837f00fc03e415582a6010c081872b04c2032c0aa8fab1dea0ef401e8769058505560a98043020e032c07c872b00a605540df81290e9200f41a580571f920f64170830b1ba2030426a876e869700f41578fc907b20b8405d830b83a60124859871100f906fe130873b1e050556130873b2029010e02981bf02a61cac029830b00860d2c0aa805108060eac099819503ee05921a5c043069634c402a80f9080639040858e73080f08c437f434b80aa))) (q (ReplayFast.packedGroup 6 0x1f743b652638c2e18a2930c3272379497e01d90e6a4bb1b2c379525b8956195a92cc6650172138292bc41b0939495613c862e8efb005c003877ca4a7051c928c229034d493e020918908861f2c388524d8e1e1f3c22f524b8a66155a924c0ef01d601cc03792490be139fe039806f0a761662737c07300de01b473f8e250ae639ba924c5430b31491e14b90bb02f53fa67f48888a34f072c0fa47d58e2a1f548d3845e8edf080c3b747098e120a42922cb2d0b4a2cd2921c25b24830ca4148523f8a361dfe3bf87f0a47b127422087cd0fbd472619e91c8a4770c7c07f9116a473081c095817aa46f04440f780baa46b0834093842aa467064c0c6523186420a5a917c4a30e5948b62da860b201240ba915c78b106e190a914ca55144e05345474893912622bc0a6889ea44f01bc0c6802b01ed489636686e4a44714ec910c6df0d75487e30c8628a2af1bac8ab521d84323fe290dc643214e1bca90cc69f0aa7154c316520b87ca482a90bc1f703ea015405f52158956137a908c7eb1055482e05192098f161fa426452078dbe164a900c6eb094a13728ffc66d133b18644ce8642a3e71864411882f0c85447e86e8842a00f19ac30f86429fbf199405c83109f97007c8f94f5186861a3a4b4c8271091010e021896913320eb44994f3f87ca207a768c7ff0afd25de129840e922f3d441c58f3e8087010c8b58977122e03a407380e5013624bc4858ed1142a467c20086851f96283a768c9a7014627f44d380e701ca025c017801d11662714229840108720fac76840439166245c49783dd12ee0d844e286c300863f7c8038fcd141d436e36d861f2075401e04e809b0cc2197430a903b0db628227fbc967029a242a7efc09d013214c42e84fcd8d863b561b091f0808703a406d852f225a245c4bb892f13de3b5450a89a7138a1b0c04e8097005e007404d80990a2a3f3402189fd08a610e47ef4fcd86c23f3276ac9a7138a00bc00e8a150a2a114c76a4fcd8572436c1c68f449dab3b5421c89fc9dab025c04d8ed51fee0b9c175900705423f327efcea5071e3f7a7aac6170d8240ea752cf551d5612e47524f55897612f47aa50d186421f6a706c48f0ac1262e20d90d09307145484d4977922e262a4b9cffb0bfd25be3a98f90922f027435f891707ba260c88f8977116625bc1d589730d9e168c70651fb84a6104a88fc91707ba027404c911f0b9d47e62938612a3eb40ac37a519f813a025c330919e9f970fac7e551f187d6436a8f6c4390c511a9635291c18ffa155a8ddc7fd0d4946be04e80990b9d260e4c191af116625ba8d7c983122e0f7435f881f10c222cc8d785a51356027404c8543223e174a8dbc5d5225146be36886e4a2431a1c32f4983922e260c2d39120922f46bc48b51b38b4e438a8d8c8610dc946be1d68910a353022c0d7519f8a4e13728c5c8290f3d45ae04b809922d545fe0a381f8a2f716bc77451799de6075c74351778dce1d5c0f449838da21b344c1516f8c3218aa8b5c24d03ed22ce04e809922d1225e44b88a3029a22ca8b4c53d0ba1458e3c5870d0d19212e425878aa2b31e2c4148628a2a320dc32251439d96191289fc6870cb544de89386f4a1b70f7486d512d81ca00ac8878190a247094c783512187ba438a38dc35b0e35447e2ea83eb2251443e04e80992405442e04b8099220f09140fb5105a40a173a881c83d110943e61a88412a1db0d0c3484ef19de21d62874c7530aad438e35f8e0ca1c3016405f50db8572084a138c27104e61aea867c5f101be14ba866c4ed0836119c865d1cb0941181e30385f0a18f048429746fd80d2096c37e50c389e2106c319846688cb18cc23250bd812a13bc3ed50b5864e084488b50ad80aa0c060898301017d428e10f83cd03a1425e36986f4a0ab0474828c21901ed40b608e9019843603da80bc32f05fe099416b487f90fe217a80ac46b006d40260379008a027150c77d50118c3218b2807c4bb09723a42806c68f20171c3443347458e8a117a804c0730b29401608f81111d2d400e273874508c9400601d8fff8976029a7fec05b02d106ee103812b03753fee40e88589ff3026c19c80f69feb198432c4ff1824e04ac7414fef89aa14ba7f2c7010e211ca603387289fc3038c07086849fbb0d4c33280b106210af618c834522060af27edc31904ba0b8c15f4fd7843a04ec0c84fd5879a409a426c3e50146132442681e89fa719147e8c3e71f9f0adc1e84fcb857219b47f94fc987ee0d9c1e84fc7a05a1bda7e2c0b903f53f0e2e0860e9f770ccc2004fa39f46104a7dac50b0b351fd67c885d70fea3e9e81586f29373094c4dc4fa38e26184a7cec2290bfd3e5630b862a9f2314cc2d085589e8718e4784c813104535062998d409d6720943154dd18b42175c8aa8db78bfe366640e88889a8316848aa85590ff22212503c5430b9905b609a81d082cf05b400f81668987130c50349ff8cda1bd23a8c751102d27c629e908c93cb14f42b049d1822a14ba4dcc6130c1e104c389840e933b18a44c8c8271075231608a80be8ea71ff442c44c3898623144dc87530b3e23f23a9c75312a7218476d48fd8a7a158a462c75310c21b2c37288fd133a167c2d389e5118a149c492c2530df6184a47ecd4113fe1d4c44189f10d7e02540478439098e1fa43c589530b3e169c2d189e5118a) (q (ReplayFast.packedGroup 6 0x78c17c8a0a860b142c19d80f685f3109c0f186c505f227dc7658d6e85f30f8c5058903109a025404789f71ade20fc3f584c7086610e44de853d0ace057c46741e3884e21340488095012624ec0f185d505f221e43f187e92056206c47c83e10fda232449381cb0612248428a8601045207dc18280ad1ef63df42818fee861317542f1824d13a607dc36a83090dee0f9c8ab48f990f21fa447c48bf8a2a17f243cc93b0122025442686c50dd6023c6be84c51242143445f8613045209343f689010fcf1b9c3ab81e685f3078c21382f90cc6175449d83db07c21fb448c88790fc61fa4815881b03961f9c48f853d0ba219347e483d5122a22c61f3907a8fcf24ec491884d096e1f9c45889210a2a17f42d3892c91631bac126861303ee045490b48799276248c331884d012a023c263895f0872247a17cc4270d8a4374331842703c6175449d884d0d8a1bac04a808f1afa131c26289210a1a257c458824d0c26167c43c891f13860be484948b18dd6109c426808f012a131c49d8d7d12421314286895f1326198c25b8167135e184c12a80c1133e48a421c88b0935f21e4458499384a647924afc095011e21342638433127635f4952892091931fa44af48bf9276232243cc439117d078e213893b109a078c4908d7d0fc61fa4815887912be072c80985cd0b9e1ae41e983d707ce19348aa89d292bf266c4af86631325266e36283db0f15257e47c83db07c2246247cc6c50f1521e649d86c50f161fb61f183e11202198c46d41e3884e24ec42686eb01220254047895f0c16183c2868229023e093412984c50fda1d5c43c899b03c624041f181e683c70254047884d0a1a13143f687890eae0244049866311fa051c0f188f911b622561f0827905f521e625b84270a9a059c43c86630182267c0a68894933f025404780931d16193474a48799202459443c495f927616ec4cd87e7117d23262e088c8917f170445f492392be248a3f3c59f109a1b1404a808f0872131c3f387e9104e1fe42ae855724320e043c5499b909a1bac0488095011e024c4dd8663123e26cc1f0827905f61e1c3aa87eb098a14343088229049a079c477495f8cc627d2490c84d012a023c04989e70cc624844ef83e104f20bec3c387eb098e10cc21c89af0a7a15842df88ba927721343758095011e24ec1f192ad107620fc43187eb1afa131c26284330a1a266c4af8439133e26bc4f2859f1db627b24cfc6eb0c22182c126859f1db624224cdd2ad109a20fc41b87eb110e35f433685d5133649744f6499b8baa1bcc92e86d50bc627624afc8f913be25661268610927f072c942493b812a024c78186c51d950be604a808f012640d417c868b0f161fa426248df9d963c0a426c84d0d8a266c3328661124627dc4fa83e11d964ab2426c6c51276237c3318665109a267a49dc6c5011e024c13c83e1123b40d417d48df8d8a24743308927109b35bc30c883b106e209c426488b86ce0e92428c343082521363c5837b0c55109e428894b0d82109c49b86650cc2243c4ac8d6f0c3220ec41788270c560bbc3e3442792be252c0488095011e13143f187e9105e206c6b789590cc6243c21389451116167c4b285a50b4e24fc450893b0a863ba40af8561028e237c219884c911721441a186eb210e180a213c095011e257c26287e710c64ac4428894b012a023c4af84c50fc620bc6b789590cc6243c3f388270fd2109c49d84390d821e2c177862e884f2144331890f096e0d0c44586eb011a024429e88fd0ac2051c02e8433088e213446f815b049a455c01b86130c1e089c312852d0a4a485c2138ff90b92197a4afc94b12be025404792b5126e14544a292af0fd24a9a95ac85112be1a2c360809501261994330890f12b235bc30c864710760bbc959c8270c554abe443886710a2257c345850d0dd64abc30592b18b3e16d44b2893f0d9e1b92957c5d50bc624fc36a86f2a55b02540498f02a55716c42b052a98d821f1a428c95f012a024c42889591e0621444ac8839108e19b434748518cc6243c047809310a20be41f288df0cc224dc4a586eb012a4aa421c893b255a251412685bb0c26143434992ab09894ab628a8d7d0d264aae3f5884ea553023c33089371296025426387e7104e18a430b84c290a3198449b894b012a023c3c387890fd621443498515128a4a9e2638433087224ec952c5bb13c94a8e2dc8594a54301e400180110e894a7e1d189868efb1df4149529d871e049c01e929d02e6034c064912f05294a7601e873f209e42ac38a82950196462294dc6b907514a660c784d303614a5e28292958676194c34147098efa1c22918c26124614a4e02d816aa52310e4808528f87c60f945b1528d95622a1c21c8a9485ff0f5c17f905ca517335c21c8cae90cb00ec43252898bf6147a943c25b064e0a3a39dc10f0e754a1629e85cca50708840b650938d96424c3795281883212e424e527f87ae100281cc26b207121f6193838b10f949f60819188a3a7198431184a90cad19fe8e9867ea4f70b341874f438c2e3e543378f42a4f3016405d5277a4ee26b42d289a8a4ef169c2d189c6a48318cc9204ffb9ff6180a052c1df01fa029293ac20f24e715e40ba5271841a4982937c39310a5203640685e0a4db096c147526b8cde18da934c2611101446e190911aa4cf1ad43578598a4cb) (ReplayFast.packedGroup 6 0x21125f2c5d517ca2fec5fe866d0d96145483053af8cda1b5c37953ad8cda4db29d5c50309694ea61d68c40a74f175443c53a5856e19129d1d365201648929d0c50d273f17542fe47fb8fd21fea9cec1f503f2044405f50bf8dae1bd281fd0bf207d4d8e0729362a73713f425184d8a733140c2f85397a6f60f42167c02704ea0b3c07b5395875a229a9c9c06f00da06b29c8c099005a0b629c7c3ad12e94e361d68a32a717187c3358644a7131b443678bc4a70f0f9c205538594a61694528538385b207d40fc8021049202fa9c0c3d307aa026c9bd537f8132026c1ea537d838e0b629bdc36d06de00da9bcc099012e07e29bbc2b707a929b61d68a6ca6eb108c25a53738cda49729b8c3ad14cd4dbe29d92aaa213019c8844fd38c3e19e47e99096a6db449c379536b8bae16947f4925ca6d3057c2df8568a6cf19bc830488b87ee222a9b2c66f0d194d8e078822720e14d2615b9348a6c3175c2d29092a6370d9c98d535f8cda190c34c86f4a2ff1b143ac878b20de1e141c182fb013e45fa9aec14726b708a40fa44c58a2a028c2624ce184f2412a553cd03175633dc13c83ad18ba2a9c1fb8fc920720e8c0c28ce119fa4d6630b8f95104620a4815881310ce4ac44d9856f24494d5e1fb840e9f4f1f1c369866f0bae3e9a568c3e115a14d5642c87550fd607942fd84c0a68b0f8413c9344a6a741bc9a8c6a107054d3e1f08ad4a6374c6c1e8534d83e2159a16cc3d707a60ce416c4acd87c60f84566534ba06e1b929a4c3e707a94d1e35b83d0a68b1d648378827070618b49a1c433028e159a9a0c53d00be016c2b3533f8cf24c3c8539096a6634cc44a9505fa0be3b6a99ec643214e49728e0d30f214e4cda415d1c110554cee1f08858a673051c1c153378cf21b4c3795335875a2daa999c4391f1d4cc630c8edb10c2209441c862b05d22a4a948c3e125214cbe1bb903aa65b0f8498a532b8b4e3162948c27925c1131e08880ba85eb10e441d883f104e1fac94882f5098d4ca62eb86f297971b345e553278b4e303a992c5d722554c8e2a19206a1d31b0c87453219f920fdc98d530ba61631ba95ed2bd07054c7e36f81850b2d4c767e886f4a63740e44455211898e48443165319875a311298bc2530c1d4c5621c86c310b21d6477e87eb104e131c1759290a6270eb45b853118b46169c66f530f8c3e19e4321530d904e4a42985c3590e614c261ac8382a60f0d9c1fb83d2923b028c48e530580ae02f2981d18b07054c06415882d0f461ff497dd2fb07054bfe27c860aa5fb13e430852fb8d46156a97cd0371db54bde2a581cf0b994bd627c84b4a5e71d4c2ae52f199f6168467552ef8872492a976c5d712e54bae214850109694ba635c83d2a5cf168c59552e58d961b4c68552e38b463382970c61925bf412431552dd816e0c42915c61924554b6e04e90290ac2158c211815b006d35b66b69006903320642ff445188a23b3a96cc3ad18c94b5e41d8827243d4b5609a8164a5a71afc3608c1ca59f112c96752d18d7e1b144b152cfa11a159c2df8164a59b1bec12685270c214b2e019802302d14b262a280368aaf15742ab837f243108e611c80f6961b143434649df961a277a963c5271e914b16858862ca5871ff441552c18d6a1abc2c952bf8cde425295ec6a30ab14aee086831d213d4ae63fc837d0ab13b5e76b81eaa2b3185c8ac52b790724ad6423868ca5631b4c33786f2a55f33643378cd299ff19b433c8cfea55b19b433c8cd4a54f19b433c8c20a54b151c35d4f778a8e061c7bb5299a53206ba6dac3db1b6932067ca8c80a5030d4c18a527b8cda424a109c35b042549ae8159174a47f19b484a523b9e0619b4919c837110e1bd2911c529024547565a6814d19b9472635f86c317fd45d63379096a2e3085407b516587b60f8c5835157875a316288ccd05075a31726c1c5a51b05437e33790929adb1b2c6b64b0d87b60f8c5864953903e254a867cae907be2f824c8c9910c5512360d5848d034d42e6114840aa16b0d4418a50878d823bf282ac26b066e0b7a823c3ad189140d61d68a62a00704d40b54fef8b4a2a2a7beca1b075a28ba6c3c3eb229645d437a4b0387b60f8c58149e793ce17d42fd8d869ef70f9c2084e0f87b6383a77ec6191df93b2e36183e3029a45da6c1c66f0bae424a505cbdb07be2b8a4fac5a70b42302a4f3cd830bf237e24efcbdf07be2b9a4ecc5a714b9274e083923e869708941a549bd840a4462029c20900a526ee08390de81ff03fc82349b38da649aa3eac1070fa926be047923a933f04348ea499380d242d23fac6d50fe9257e27e90ce9277041c8014779841e1de2062c327018924a618d90b8924f00f48c449238cc649ea490c20b0381247e363922288cb13d42324919820245c243ac33320a9181e10d860688570834215441f8202107a439c10910e921be2768872864b0c94437486d80d621b2481c4e52501233e10b923290bb088c8e44777867e0a7a300c06710b9109e1ed860086130cdc3bb42f98612233c05f41e385f2078c4fb84270cc624a413c8902922b015c1434903811e024c49483e105f61e2436286e69203092420848f9896a14f42118566919f008401182d901ea12d2464c6330e1121e60e585ce909b072c3f6c5cd0d720f5a300c091012636d2184c0e101c60b6401a84b485f3))))) (q (q (q (ReplayFast.packedGroup 6 0x24aa17cc27306ce0b3c0ca8a69059e09cc3f690130baa443c3658edb0d72072c2e8836f10be21a4815881d0dee17fc1f3822907aa41c49e281f701da0be23f6d06b04e71fb41394aa7a7ba314241ec5a5153509ce139883c94d3169c463492b94d20eb452a48c7a6322fda41ec195059e20f40e593d107a64c1c29883e7118e24ac1f08b93173e4ae48bf492ba2520eb4465c5d718a1231e5fb935d180520f698882f58b4a32e2167cdd10d72065416793d11e262aca0cacaa706ce065417a911918210bd641e892b05ea0654553836706ae1ae49b19334907b065499242f5859e0654553836705ea4a4499a42f5859e0654553836716b20b9417a4195954e1ae40ca883d16e6167c2b1856102be058c22388c711964dea5b9caa7032a411c82e836716e54176823819517760f8413c883d154e0d9c35c86c103964f4477d85d10bda41740a3930aa08f2a9c0ca883d0d724f447898a58907b06545538367059e20f42d38f9da08e2fea5b9d2b3262520f65538195059e2dcc1b38f9d26250be641e82f89f3b1b2c5f2c3e121c52dce553819517f60b3c4ab895b0d72072c2e88a59107a2fb4176c2ed1db523161aa80f6832b4cb44958aa706ce0d5c35c81cb202617442f6819520ba051c4628f13271a09e41f083830f3e20a480884332555231635c90130bda072c2e8905d02c63c4c1b6889f25b506560e58aa70d72174424d932d202617b42ea910f12561acc5f28b730b3e169c9248f9d048a20f40fa81f7096a4bac0ae84230b3223140ca4f9da3822a425b9c1cb0d72174424d836706de3e7412281f5028e2dcc1ab86c104f20f843984be583962a9c35c85d109364cb480985d5125618645f290ef26792f96996910f03962a9c35c85d1202624ac35993310b3e169c9248a4f107a2f92998caa71256072c35c85d109361b049984f9da78a3e7440b8815107240ac549934920fd2dce93d83ad16e524ae99682cf154e0db41ab86b9127e072c2e885ed20ba058c9ad936312564b6a9b1c619268b1b049a2535b92c64b6e2d892daa65b2a9c835c6b927a141762b381f9099e23e2553c7ed265a41741678aa720d6167c167905d26fa072c13983d3260e2a641fd8191048a46a2835c2cf03960f5c15b83d307ce41aa3f6c2730fd94cb682e8c1120ba4c965ac82e518254c560e583d295332a64546515ba2b615fa959c6c107c2254a853d225183d417613987ed1ba2072c98383d307ae429c82e85a50b4e4ea282ec1cb260e417498982b707ce072c835d06b1db5417615b905ca14f072c15b83e727ae41ac76d85a513ea2fca835c86110be20e48158a9320fe126c2ea85ce971f16942d38b8ea0bb0f8413c81cb0d824f543ac86a125653b46768885e9ba33744139d3910396417416c83d7207209ca6e8c2cf0fdb14f49e842e98b623ba2167c2cf176a334436182e90d7230741f0881f1106343c77d85d5266e342a174c2cf19f633443618bb513fa072c98383d307ae417416c8c1d18ce0f9c81c827307c21b5c9928cea859f4f841678d05175e305417486b913de27ac0e585d109364cb4653883d15550ba61678baf182a0f8468286c1103e1f1c441882f1fa63402167d3e105d20b3c35c8bbb03963bec2e885d5093647045dc42cf925e072c1e983d720ba0b641f390390fda09ce0e583d704e600d41e983fb2026150c2f685d1059e41ac25a47eda77e2e940a3935b1ba10ba69f087ed06ce0d5c35c82e904f20f8436086e70f460e0c0a381cb27aa07d415b824507aa4f7c53842e997a2309c30c81cb27a23bec2e885d526c617b424d90a717e210e41749314a14f258c4b3906b01ee30a41fc9377214d1fb63f693e0a707051c77ec5b91e0d1fb636081cb260e0f4c1f38efd184e31bc13c87ec9dfb072c1eb82b707a60f9c360861927060f8440f93d51dfa220c34e849b274e1bda9c1c1cb07ae40e41e983e705b241749c893e527064ee40a382451a8207dc60582f924054f960e5930717a20f5c13982b707a60fec83582cf094621e42ea90a718514f8e36f908285cb19b417253e197362ffc9488cdaa7bf0f9c3f6517f910a45523f6c1cb0dae0d641f0917f22560adc2ea87eca14f19b49d790a70c894f761d68c0285eb317c1d68c1285db4ccc43042e58d820b9440f87c725c2211c417868f05c64f4a174c2f50c920ba417642e585ca211c412883922de0ba49e952d7a5ae4f4a62ac3ad18a94c36360930ca06f1b9481b916e9533168c54c4901920203da908d1f5108946ee8dd855a846308c48f542ed85da48429bec03126f94f2e05a81fa907b072c25393cb26f51b761ac86dd10794f6e2ea912a9b6f36dc37b53d98b424bba9ebcc0717f64d766e8935d1a81264628a8ffa85cb186434782e505de26449e953d584f245fa919d23327a7186432242fb84f20bec9e6916e832b065424c53d183963bec2e8936327314f3e824921ea79b1e2441653cb82ba02d40fc44d189a207da8a8c78b0c3245429e4c46908614da62259368a36b14848da5169839645a2986d30d0eb14a463609290825304a423753c78d824b829dcc02100624ee29e2c1f503ee4f0e02a8168a783038c2f853bf9a822e92848c49b212115162a2846b08614ef62a286baa777126c21984d8a77305a49ce53b78bae4ac2427c81d109d4ed602c81f8a7670f9c8ba53b19026) (ReplayFast.packedGroup 6 0x456a43bc87712c522461c68fd8911b175c45a487780c61b1422e807100de21ac43b898707460f9c1fb899507b61b248954877870a1b82435c5d713ad16ae2eb89708a1f01c4037838d07163cf2031c6c908ba01bc03686df25a221ac43b8963130e234c2d98f13035e241c11483e311a616cc80485d5112215342b580630582268c4b99079225616ac28b850f07e60fc4403911690ef21ac96886df10ee0eb44bf88a70b663c4c47183e313ca10cc8ac897a90ef254444f85b3201217544f284331292185c314882320564ac44ae486b90d621dc44f806f00da009400d888c90ef21ac47a86df00de01b443b81af272921de36f806f00da009400d8877272923d643588f52726234a47ac06f00da009400d816b02d222e612281ae90d721ac2dc88d290d721ac2dc889e90d71b7c1d685b9114d11764f5845d138e250c43586df271d21ae4f5886b12861ae4038806f07524e3a446c1af10ef21dc0d6486b93d627a44f1845d138e01cc03785990b3a167c2ea90de88bb11744f145dd8d6e1abc1d4445d8bba25d4038806f07460f9c22e89eb0ad603bc07585f113d203bc07680730cde4afc34385710ae6408a2efc35b0e1517762ef89ea88bb22e44f5807100de17744a183ad12ea0e8c1f3886b0b3e11744f590950c66278a2eec9eb0bba177e1d689428bbb01cc037806d1c3e11742b5888d01de03ac038806312ea0e8c47a81a71dce100c2f88f471eb2041418d8d510bba177c84e48f580e201bc4ba83a310d601cc0d08f2700e601bc0368e1f020625d422e856b111a03bc075806307ee17c47ac82050bba08d43af875b226a44e43ed918d20ce0c6c7978f41202e3d1a435c9eb01de01cc038806f10d6250c4f489e3075a25d41d18f0f0cde3d6a435c8b913d61b3c2b5806f00da06b40a3886b135a49dc2998ef490ef09140b5486b80de01b40d68147035e27ac0af894311ea0f8c9c789eb0d9e01c4037806d07460fdc1f38403131a0ad41ad827707061e643d1902b10d61bdc2b78eda88bb15ac07780eb00e601c40378f3508ba3cec2b785f11e791176038806f13a63b9445c80731e6a01b470c85bf034226b47918103232e1c643f984910916278c4ee8f391e66117421c887693a722e4037806d028e06b42df89ad00e2386401e80731e6a124424589e313ba3ce4799845d0872274a7f2cfe5231150b641288391f2a50ae9e98277056e0c3aa14c0bd0629509e1a1840ca84b393416693469c9b198c7264f438da63d0a4cfc31f133d24a61c78928a84702e421649598df6256290ac66124294b4e36292d2919f04cc46753c58d8225ca87bc06721ed26e637d89b8a1eb0e2c94348578c6643d492047d584024f123a2c7d5209e215c00a80050e8936662fe8d990ded5086360881ea83f0d4c1a680f6a83b047c8a2541b87be207aa0cc5bd262d505e04581850b7206b243fc87f1db550560569280a82703c40798684a823025c04e84dea81f026404e85d0a81b061c1d4540ba67a4a92a04c17d07514fde0c2931f0d723dd22a3d37b006e055c0e3854727ed043e08780bea80f1adc35783a6a80b0a6c13a51298d9644a2a01c24d03f550062e585d10e5a088407b53ff8492104a9fec183035d3ff60fd81f7026a3ff29fdc05d02d1443e887937d006d4fe601b81c727014fde0bf8144a77b1b7c9de53f58bae426a9f9c2b905ed4fc62f18a06878b0adc0d983c4a7df026404d83d6a7db057403053d1813a4f429f5c22707a54fa699e9220a7cf480c39a85cea7cb175450352b983924ae29f0c32f05b548862a19220a7bf0cbc19a8658a7bb0cbc16b53d78cd20f9c84a4919843a0632023c04712314f5610e813b03154f46211803696f70f841ed8b7aa78b049c0ba4a738b4e29ca8b9c3db22e54efe19c82dea7730ea41d2822303194c9637b907b2649472636291c8a2531b5489453a9a49240229ccd3990ba14e9e1ee914aa723129c26c47d38fa60e8a9bec54b03924df49c6d3ab0ba14df62e585cd096a07248265377838a17329b1cc830bae31fa9aec3a9027e1aea952c6df25493f1e3658edb07ce3f1a99ec36926794d6e11281aea67b0dac01b5335a05200dc0ad8562a66302e426e532d830a0e8a707c6c51c1d4c963698c6ca54301ac9505319838a1742989c13702721aea5b9c6cb16e54c2e1b583a48487086c2f84239848608e296dc0ad03ed4ae62a585cc8e430fe439052b58b363c3c20552ab8cc641028fcc0ad06a60c428f2c66d20c133861f08ce0891b07c4246505d805641728e3ca390b4628ea8bfcfd703e9455e0e585d0a2531b4c6775119977209e461150ef89b202fa858c27917e1403630c864289a319b48068eda804f009c356819509a241b63339040a0d716d48fc44d18d5a1ae40ca824d0df61bbc0e584d10ba1417600e816926f1411e5de827918510c0641292b485b31bec12691c6804f009c0e581950df6093416c83d703ee008418084129ba31b548ad86f298a34f3417e4b738daa1b5c62b485190a21a3a013c1cb07a60fe41fd9391032a072c16c906d004e03dc25185e510f129a68588f948fdb149c8f2452b8a56148c07b4273875a30320cac19504e633ec3f6819504e633dc5d38cfb0d7e30341f0881f0f16220c41b8fd319e91fb61b382f9a2ae3032167c1cb260d09ce3f682f91e2609cc1b382cf032a)) (q (ReplayFast.packedGroup 6 0x50f62558878a7d708849f5543b80ca019c0358e1ea873081c0ff8e14a53b4a748c654378a7650d636f81850b31456e36386ee821f1b548ad86f6809f013c0874eff8a763bfaa19d17b0b5e50c602e8560a85f0fac1b083c0a85706140d646458cda1912a13c135027217329d8c66f0da641829c9c09b067650729afc4f51191449e19d82de8d2f4e4c41b864326be1a5c8935393910e1e2c34a86f4a71f0adc0d983bd07aa31ea9bac60b023e183a9aac6c3103d215e27a825b082e215a97fc9fd125e09e44b347938ec21e4a974c031204d4b462438612a57709c416b52b7843e0f34185529f84e2409a94ed19106893c661018f18a4ef106c2768460a3bf0f9c85c51db8b7a06c28a8c13f0321440e27c937487870d841e150ff875a296a86fc22103a141fe1cd840a9d63024c0488eb0857b097417182bca04708048e8817291230e3c448491982762462028c05102d1408667a8ccd0b4e342a804c501085211ba7f6c7d708c20046008801711013f8e21193aa9fb313dc27585fc9f8f10347e0c6eb061d3d9625585d09eb719d42ec86f29e8f179497f85ca9e8306140d74f3d80be47bc1434f3b89ca147277bc5330b463bdc2ac4f358d82438c34c92de9e671b3433c86f2885f1ad42e685d1085e4eaa797d1030ded3bb651e85a714713b9e8e38a469dcb19b4180916e9dbb0e2c87a8edd07613b8e42388830d1e2cdc4ff4b3987fa1032583c9d1160e2cde1f3942685ef0bdc5704b078cde3e544b4868e95973d0c1c589d091ef0f74a1042f785ee2ce459d83ad15ea289459b827711ee220c4128f95166923de152827722ea0f9c9968b2b26b22cd2479d0290ac10bde59d86bf166a23cc1a18351159623dc57a8ae104f22c1c1f08fc9056e0bdc3c188271f2a2cda583cacb16722c1c77188470d1e19bc59b4ee387ba207a47bcee5167523ce59a8b391dc62cec36588f711e60a2459b86170cde3d0c31c88351066221c42492b122ea4d943478211063a271c13c8ae09dcb0eb45704ee3856a022c5124e6f89d2084495d4d51847a27ae1ff840a93d319bc31488232056204c8ba863907ce0a241d249e3906a221a4eec3511245275e25985ca93ab19b44e049d384220fc44e349d1a2ea44947ca49cf848a102a4e3c10d09d2427a4e0c619105220dca15862a90a319b4365840f07ce27fc443870d10a126b695b86429347017c9e844cd899a27424cac6c122a11fee2d088430ff6492a1c0c8250fee207c31783810ab525ee1e986ad07aa026c37786610cca41c24bac77b09f6164a4b8c2d3058a06524b7c2150132047c87f496d842a07424a4c10d23b5250e03290e6926304341a4851d0fe61e5a489c38f20cd241e27980d891f7046c036822723bd21ae04d833701ed16ae276841b08bd143e103817488bb083c7f141a9a76218da075c715231101de28781a900ee167c07780eb0be2117443588fb0d9e11742cf807100de16ac1d183e7120e11722d5c3ad00de01b42d59395034e08a440c48fb8bae2522435c50f035201dc07780eb0be2117443585d711f6241e2cf888c91f701c40378942911b175c43f486b88ba0eb40a386bf10d64e540d0888d07ce102c1a8891307c216fc4b7896c911b35042df896c90d7175c2cf89ac8a1f06a403b859f127a0eb44b8899513aa0f9c95f89ce8353275c03b80ef01d617c4031845d00e201bc469888d028e21ac287898707460ea41f386b91a8227040d485cc8a1f051c28785bf1381143e2878d4090d721ac22e488d91a601dc2cf80ef01d617c422e807100de01b40d3822910d617fc40a902b22aa0f9c287929e80ef03bc07585f108ba01bc0368077035a234c037806d035a22d4037806d035a01cc03885a5111a39bc8108fed1eca3bb447a929c91c7072c9744077804a006c03b816902d601bc03688b88ea30c9c1fa407788ba03bc07585f100e601c40378025003614f42e689c712ea1b5403b89630b4a40847f68f650aee238c4988751035205923a8ce65113d01de29e85cb093617344f2845d00ee1d444bd89068ea34b440d9843308ba051c012801b03a60f8c0b28751211a4d544d1475180e201bc7f68f65071e06a44c340779cde14f42e681b3028e01bc03680250036169403b81d307c605940d7822903ca1d442ff407780e23fb4039902111ea14f42e680771cca23ea03bc06f1eca009400d816503da07c47e08ee3040201da4bac53d13ae25d44788e65116925d629e893d0b9a009400d81d312ea05924e3c53d01de03ac2f885cd08ba009400d85d7127a271c0e9816512ea275a4e3c53d0bae23c4732888c92f739944694951824e14e42bf487789ea096c42b406392a2018c4bd88770dc226b67e3899492a325ec4a8845d10ee1afc03186c90d6201c4037859f0b4a49dc45a8e6511e20f8c1d6897107460f9c895497592ea06a6075806f00da00944ca83f703512656038806f0745263613c8f9483530744122815f0b7e06a2097c12f024e15624bfc35b07b60f0a4bdc06312f6175c22e497b8baa254443b86b108ba01c4037806d075a25c41d1888d07ee25ec0d681af068e17324bdc07100de0e8c1f38063139e21dc2cf92bf13a925d61d6897092bb18fc341495188ba018c49e85d701de03ac2f888770b4a2526038806f10fe250e1f3850f074624c247ac6332125238e287907f071e) (q (ReplayFast.packedGroup 6 0x249c38b90f3133e37ec1a0870701ee11b42c941dd817637c40248dc7021a0ddc12286e9081a051c2a98adf10ba4e2404581ad1fae35cc0ee90e290bb0ddc12280490dd2103405d8dc71be204342a98adf07ee2f5c1ef80bb0d7a254a2a9c0bb028e1b1c1d6890101160fdc1fe8d35035a249c42e870f0e2e36b486c90f30636419c14783451b76096417082d686ef012405d86e9081a0f9c1bb8a5b257e295a1bbc6e9081a0f9c1be837f06ee288c35e8a4915622adc3658edb0c2e2184412855310a9292679a92bf1559288e1bf837d0d8e3cd45474897924e049c85b81768093100c02488970176288c0cd8a4906fe0abc6ce4a499baa1a9c3568a49229a2f12524c38b055236b2511c6a70d5a0e9c5248a231789292635686a7074e225c363890118ae288e1548d5892030eb4620814d048a2bca44bc6a70d5a100c44b83a714a22a841d68a64912f225c079818f031a1a9c154930a912f225c08e86a7120201bc10b8875031a063c8e2930a9203225c08e86a70d5a24048e283a90806356453249018476288a024c11d01761a9c35686ab05660abc1548da5112e357420183a5069e01247648d59114e40b42cec47f0b3901266d282a90d4e1ab405d82b3055e357420183a5069e0d4444b811d0d5603bc07989a908fe122c12b81d31492140c282859d27aa062c0928901007a01f438787110f9e42cc0248d8d1b2e11946d049018d5a0f4c69589011a3d292608e80f304ae1a9c35683a5028e1bb426c922d1ab21af45248a7106fa254a916d3d50316007c9ce4da585520abc15980bb0b7235766f88dad1a6a3674083918d0e1e436487a84031ba935666ac8da5071e357280bc43917e13e7669184971b3935661c6838b1ab1240669d832b1a4a240439f92351a3a161c3788d3892030e2c3e090ab20d249b469390171a45224e23685988aa3041c0828dc48527096c149424b8a06142c32b417fa83e240205dc59f0d4e1ba435580bb1f3a155491685a70aa205fc54d8aa30b2611ec305417f9f3a02ec44b817f0aaa4c9412545519f3a02ec44b817f0aaa092c91685d50aa215544498aad264b0dfca3948938d7a224c55886bd2562220c1be881ea45b2acc5508ab90c2e2afc3148823205648b4962c5d5256148b655986170c52208c409859f0d4e1aac2c984551365454e05c8a88a06b04341a2424b93b2167c374889f14a2294c125824d069e104a7cec0bb0d8e293c05d86c70d7a2a3c5488f7d86fa51ba125d45d28c2092c4d449e9849a183a49ec2cd1f9105fe0bf80bb0d8e48a435386ad127a293c52e855514ae1b8c4f48a5a96570dfc7ca493d81761b1c49e814d24522a4437486c706fe2c1c54a493d8d8e48a435e8a21145e28642aa85511452224e366861706fe0ddc962417f8176288c0bf8893029a3df2449c5550d8e224c91488970b3e1ba44ec8a1914a624f420784130666517249ec6e9048209544d4893d069e103249ec24104aa26a435486bd0dda24f419c83f90cb2292c52c83df279d26a6374945f01ed24f63748707068248b20bfc0bb0d8e293c05d94590d8e40d205dc59f028e022c65b81ad0362093c0bf893d13522cac37486ed05520a9439e840d061e0cf40cb80bb053d2cae49e89a9028e167c04581ad0dd20e6c8a9493d828e167c04581b104a606b465b912d282e2cac49e49a98b3e022c0a38cb7036205fc12986a90d4e1ba437686ab289a0d3c20682b507ce0ff419c834104ee19644d485930baa3e742aa93250b4e0bdca28814d181e2c1c6095325a8d618bc411902b26493e763638f9d19a233744e88cd69f3b3e7436388c69f3b1b2c36386f7110620948b78f9c93531ba436389a9127a519459785a7160e32e2a26c59f0116051c65b88f1036206b410b817f049e094c35386ab01ee513424c843328ea140c2c99470a8eb022c0a3859f0362093c65b88f1035a085c07b86a70d561cb42e88fd711161832a39c37d209551c636386bd127a519459785a7163e32e45f983e322b151362cf88f1042e03dc355877b09f2172a4bac5ed0b2502ee10b86a70d8e1bb43558021006200d405d81910b2625d4281944d093105fe0a3859f011606c41298cb711e21b1c35e817f127a519459785a7163e32e45f983e328df185c1bf92de82ff051c2cf808b0362093c0d68217196e1ba435594170b2205fc236912d01ee0d3c206872103a217328ecd1d900f951b62678452a8d730740a68b40a8d31b1c21184530b924ed2a33c6bd0f1527a630b89e891e3513c478546598161b1c660814d1665518e59d814d199525d6a30944f0d4e1aac4ba80f6a8c31a9c355821b042e165aa2fc5e924595176a2786e90c1e184c2f5902ea8b7297413c8ab2a8b31b1c54b53798b4e2a9244bc1470d8e4de444b54578b4e2aa2a2ac18b28a700c414f54518b4e05346064ff7828e1b1c9bc8ff71389513e35386ab00de01cc2cc544d89ba114a65bc24503612a2e236850b0b25288e3638a51144605345454b2f8d8e2cbc602814d19752cae36389db0b4e26aa4d4c6c719c633ca49ec6c7165630040a68cb691e31b1c4d488f1029a24f2582c6c717ae2c140a68c76a8971b5c1f583df226d51264ff912522dd511e1a189c0a88b1b1c1d283a904464d7448f818ca8871744a20d2830b950f061f383c0a7e70f749f9543f9f1e46c2a05d40b006d) (ReplayFast.packedGroup 6 0x24641cd8e831d1e08247f2526983223a028bcc4f322f23a6a91ac013051d48b61558e88a107420c24784171d21489e1598e8c858715ac91692271d02085c16152278ae648aa161c117033224640c792271d060e1419a834106760cfc24a8e8d1d1e3a2c7448e97021a0984161522d8a163a6c2b7922b892e3a628ffc107231147be2018e8ea39f024c93451c3892a3a5a4cfd1bd0f22267a8dec63309ea444c89c84612333005c9205191821a440e194935e8997132c881517989da139c74a8e97013a23ea8b0d1971c0145368de8e80a25b17247415121849e062a86fce8d063e04349af8e890d160a94743803f216f46648c4508385560ac474488771d0d067e27581070d16067c8cb40ad815a07ea732c5631cca05b2512ca21144a169c517458f8b7246a22c5c5a716d109be2c5858f04dd41ae30b863aa05b040c1174eed9dda291a80bd33d1ee906260c48ff78dbe165a786cff71e1a12f474b4ff7897e12e474a4fe5863a250a3bfc1070efe3ada7cec2010ae605e27b3c4e72511049e09390f69e7701540b54eef80b21b1c7774ef380ba05aa777c42328d93ade25c8f3a9cc31b1c01091ee9cb3096c0624e49820e147e3bf851e9c8f1a9c35683a89c13041c8c6914f1b2927265e38b6b04f231624d8cd8101ed24ce0a081d09237094c2054911923624cc1ee891091c305342ad48dd91c20f8c46e48e191c20f9448849ab9356168c2d389c8935726ac2d289b09c0f14543014e0587c2028c0a681ea9be314cc2d185589bab01947f248dd87c2237248dc3db07c2246a6ddc10d05792f1607380e508022f126d4c0970136466a6d2c43326dd360607480e5013a02648824d738d8248aa6b3d1791ddd076e75b8f6703b63bca4c5c4ed13152c165828d671c0a0b8c7044d6785ce0bac7244d5d86a2010a68fc09b1f9132fe07480e7013a026c8904bc5812e026c9bf804306a22cbe6af86eb06212c167038e4705e23962524c5430ba5279e019854913ab17444b1d0df0b9524569a5921e912f138426e8433093647fa3eac37705924e5a1bbc037039e4e02183c4a30bca172a156c2cd1246053e1898113017901260a38049060e1f541bf814f1dfa1ba43638cb9081e0f9c65f89d11975053e3748049081e0ddc1f380bb0faa0dfc156814d029e0abc6ba82b31a464284102887e8e3736a411b42ad80921ba420983430faa0dfc1be83070092051c35386e90e360a8415681a7270651940fd81f5081e0d4404f81b31fae0f9c5d2888b18fe0bf4730897e8e371f541bf837d060e01240a3871b03ea3bf4a32471b8dd21af40d98915112e103c1fb83e70e3631fa48acefd18ae3f5c0d38d57054e0e3c6c647d5860e012405d87d5181616e448a8c15028e07747fb86e91be206c40d589e70232103c19985ed032d245637485b70c25225e35386ad2106061415381a68fab0c1c04587d4903710e490f47d58dd2012418380bb028e06c42dc840f07ce302495f8c04860f012437484130faa0d0c18380bb14b6295c91288670e1a19bc34747d581760dfc3ea82af1f391f56157803d00ea0c1c1d6837f009202ec6ba8d9d1b36470c081927d1ace225c38a89190b0e1d846cf84158bf2081411a430794ba0dfc1bb82b3082a0c1c1578d9a882b0abc6914307809229741be837f0d8e2a5c0a7814b028e258c0fd83771036042c0a38a5d12c607ec3638a970296053c46888d515662a8405d86e923121c3c39b87d5060e10dc21c8fe5151209647e2906b122a2aac6ce8d570bf2161c6cf4307828e29744b18415068607ec04f86c7152e052c0a788d111aa2acc7f2861d13aa291c7e28307157e36742da8900882b0d0c0fd809f15661b1c20a861b13aa291c7e283070166114c6ca49d585fa4f34316481b8686027c46888d515661b1c54b8d811aea0ab41838d21148e245408382fd04b21e0c7f288270c3610dc31643778092077637484128093077440d8a5d0176077440d896306fa08a435e824d00923fec555404983ba206c4b1823b0492093402486e9081a234c05d8a4906fe0df455f8ff70d521af4376837709162754559890125c22af425280f7243a2bce1a086589517141478749d583ba206c55f86ed09b22406555851515110dde35386ab1b8e513c1bb868b120203da4b1d459029a28ba40dca4903ba012405d86c71036258c66e814d048a2d324b1ca490b7202ec02481dd14923fdc3748df11b8e5184a27868b1bf6093c545840c90373fdc127881a86ef03d40788df11b8e1a2c1bb481b9852258c35486e90d7a1bb42068253047a091460a8aeb1516206c07b8721243a0ff45f1865917a2309c336944a903730a460e82290d521bb4236885d0baa140c2ff86571036309c9e289d5251d2a2e1a0870701ee142442e4a4983ba302c1bf837d19d633bc7ca882928cd288e80b8bfe912f348c44b8d56924f3e5431c827705120ad2480ca8b1bf523c68c8899e90bb1a9c35591608aa71ab4376809b012e4fbc188804286ef513c8e78dfa83bb01241bb824503ba16e40d2819b0dd210341f380bb0d4e1ab4363847f165e489443087af0aa60dfc48083f707522c14152917312fe36446cd8d971aae348c18c8207021a139c950455387ce4afc60441dd86ee091412780490dd2103410c80bb1be2371c47881dd021a051c35386ab0116505c69a81ad225a)))) (q (q (ReplayFast.packedGroup 6 0x21c27ced2751d2e139c0df8e81043a3a0c04881fd00fe3a2403482171d0a042c1118e8f064e445c88982251d3603cc07884971d3215bc438c4650e8b1a1c74e41bfa4ea3a5c273807f1d1207f44388e85021606fc2bc8e9b044e08847478e831fe20c9c1c9809121ed06fe93a8e9710e23a14273810b0e8a38040df922a90e349d474b84e700fe3a2400c8215043608647008e831d363a3c083857910e106fe93a8e9709ce01fc7448573037e3a1400c8215043238047418e8f020e21c20dfd2751d2e07f408585fb23a201fc7448f9d037e51d293ad275092a380293ad4611d1e089c74d82231d02087c7f882191d0a040c243847b1d223a4c0208fe724e9518603f8e8903fa0c9ca308e81043a089410b8e831d363a14048810329021d6ca3e548180fe3a2403481fd0fb613cca3fc47b1d2551f611a85f709223a62a30c07f1d120e4c19381fd28fa5184742810323f951f639f90ab00fe3a241c981fd24c24a1c0828e87055e3a32287c07f1d1251e474d91970e1e44d439b89931d1e088c10f8e811d0615c47f8850ea29b01fc744806903fa439c0488e83043a087c8a6547b84e20b7aa3cc07f1d1207f4112822728ef3a049308e8ea29b4534747547587263a3a03fd08300fe51ce0848105054f3a1400c8e0080ff0a9c3c8913500fe51c61558e00854f0a9c1528e870e7a3a2c8cec319233949ce1588e9a837f07f4111821f044e3a047f892731d3501fe03f8e8d054206fc74342a7854e3804a3882a11d1a04141cb947105420e1439b946113d551c674394712105518610b821528c151c61538e01007e0e140fe810523121c3c3dc873728de4a74747546f8446087ca30d4611d014a76082831d253a0fd417082e328dd0a9e00c82a713d551be74583b7061151b68278715232d519e1528e86a8cb13a44a15461a0b23a0a378c6f11d35517e2388e90a8bb14242374fe58446064220ac10708291eee19f850d05560aa41528e011d1a1eec743803f0d123a4c8ff87150ec251640798fe50a163a1420a8e9aa8b30cfc3434689807e143423a86891d2218fc8ff870f227a1f147ed8e8b252e3a5478691dd89ca106424f508385523a32344c33f0d111cce94b8e8a8903106c23042c3871a3a02158c6f11d39063e2408e928033120c74980191d1e489c91682ab1d12420c74e82b11d0e1254247838b24da3a5c748877509ce105c3ec82c308bd0066155821905660ac47448e8704b60064746831b24da1dd43ec90831d3a0d048bc82c301b2123c74840a989023a6200cce87070a3a24034838f1d021ccc8ee81991d0604940c7848f09061254048856b1d223a4c74b804d09ce105c0548018a8ab08340338393248e445c899913900260a5a923c00d001e491aa28c20104063a041cd8e8e90f7019443d87db1d0207fc1018e831d1e0e6c7eb544f89123a72a26c31924d30b8c94e4fe18ad615e49344f77867a34fc01881411eee4a9414f4f77824a00c404c856b067a01c414f838502ee1d0482787d90e2a51347498f770e0e3f8432785ab1d29513610f80990a1203dc04480f922c14f3624b8e00a78b1cdc39e8385073605e474053898b223a6a822c4e920894c9632985d0a3d347f474450a18c7e0b7a0bec09d1d2a125474b8483036e3a4a08cc06d023203da06ece9b264a15bc74c819b1d0a081486c8087070a019407c817d1d1e0e6c74491970e2a1d8406e87db001e0a3a06ec20501f2038c06f80dd239a4b8474b417d840a1ee4043817d070a019407c80df2142181474681211d2e17e48f48234a143024406780031d060fd485083b703a60742992ce9b010e1f3c1278e8500ea06c407c845f0012105c8c48e910e2a1d8420a84851d2d4b862fc8234a307048474b80f91d22453c38787c512051816101831d0fb506760498323222d021e0c0806f070a138c0ce8e010c0a021c9708e9309da13d48c18e951d3a3a2404e833f01ed4b860378185033a18140438e01019a138c0c08385201211642378e951d2200bc278914f01ee3a74387833f067643647448f67a0ce3a2a302c1850c0a4b8474b460589c606140c084791d2613cc3028e9a833b06747b351cd86360c8474691cd1d15181630285f09ecf06649928e971ece3a3c23e8e9309ea45e41a08e9ca64b06149704087830a4c9404381b0a64b4014970c4e709ca3a4c8c9d0091d293d9e7b3811b03613d9e7b381b0a307033406b84e309da13d474a8e9d013a03dc19d8e8b04c21a06340828e9ecf0604037838509c611f474984ed09e613d474a8e9b1d3a027407b833f06763a247459193225910960388d3f231a4624743803904c6010401b84251d2106de085841b00d6139404a806d05663a3491681b70fbe1fc488b8203040a08040ff8e8f1d363a04741813b25c23d9c74c819d23054b8604c84e50d163a743838fe10c7e1282944c39b1d1106de91691130b5615ac89c81b7040608040ff8e8f1d023a0c7eb838507363a2493682b11d0d06de916806b012a139408587db0fde125c08584e51d324a240db522d863648b2944c48f201d3f960358e8d021a00fc8c4870f0f9e43647f28e890636096c8c8828f1d3a0e1428585051d363a5485e85ab041e082c2b58e811fae3a0a7f2ce8d021a00fc8c4870f0f9e138c86f8e9d0a16141474d8e95012a16ac2b585790ade3a0474c819b28aa) (q (ReplayFast.packedGroup 6 0xee474985070a02142474d8e951d3a082c40886410e5e1c3c3f0847687730fd4744813f043a3a2c13084e300d204ec7418091019e049469e84811d3a142c2828e9b1d2a082c8f591171102439488986310c6a24842d583b9077e15d2240c26109c604ec74180cf248218cc3ba91cf0fb2082c3818e9b0836140c74a413f827604fc1538e9709fa13e42e9421d89c60fd4744813b1d06033c10e820b03fe3a6c742850b0a0e006474e8e931192380210ec4e307ea3a24034813b1d06024406791eb22be445c39790e52156444c3f0821d1d3a12042808e930c664664381c4e308c1120609d8e830122033c27183f51d1201a48f590e50e5e1f8410e8e9d222e444c09280311d2a1c0c16f83b712421202381ce9509c6024406780690e5e1f8488b91350c7e11da240ce9b0a0e3a4c319848088ef138c250841b08323a4c748847722c1087627181250062142428585051d263a6c74a892108360872338c3f51d1201a409d8e83012204f4067812500620f9c10486710e4a1ddc87287c309c6142428585050e5e3a4c74d8e950fc2248420d83bd0e0612823e1c6870ce11dde338813b1d06082404880cf07ea3a24034872523d61d1e27186868e4b0094015807b01f20a9c07b84ff1d2d19c6012802b00f63a7433880f9054e1d1c07b47038c7e1c0c74546719d3a04ec741820907ea3a240348091019e1d348af91172156444c338856b0eee3a4c3198467002e1c923bbc5910de119c637883f51d1201a409d8e830122033c104874d222e444c8af90ab00661884749863307160a5e33882968e9b04f409d84f709ea13c474d8e931d2a416c804470387a60b7a327d15f0f8241a21fad45307363a3c012802b00f60fd407c82a701ee3a5c27f84fd24e50fd63278e9300d604ec741945307363a3c104813d027e34fc1d086bb070a024406787031d3a1d3474b84e722be1f0410480cf006241a41fa8e8b076e1944893474d82763a0ca29838507363a3c3278e930e063a74012802b00f6507427f80f7024241fa381c06b041202440678025005600c403d84f522be1f0487987031d2e1d1c07b900502423a14746920d0ede0b8483483b705ae3a2a3a3ce9709fa1bc2381c2ab1c021a1615490de8c9f514c1cd8e8f030e00cca2e846f1d3a141c378421d89420edc85040cf80620c5c067821d053d0e7e74b811b22c108761c280cf01a6032c09282a91d1a0c74747839b1d020874a3840d1806600c43bb864f06d6034217fcfe702e50346952945c819f0c5c74483291d3a033c3428e8906423a2c1938e8f01a20f341948e9d0a964c92068ce8906363a3403d802b062e033c1938e8f004a03dc1908e8b00620d4c81340cf804a3a243e18e9706423a2c18d8e8d064e3a3c1948e9d01960c5c092803100f634fc2858e9b019e100420182df070a0dac74286510bf24d741cf90231d01033e1948e9d0a0a3a542848e930836142c74d80250f863a5c1908e8b06363a341938e8f01ae034406781250066007c01583b726f60f3474189210e8e1d343f084a1120618fc74882ff1d0e096c381803f091e38023e1c3291d3a01ec27f91cc8bc317d427487c308ea3a440c785e0937b38042fa84e9054e11d4748914f031e2034387418f80e617d4153820b040a08447418e851d1e02648a787190fe6063c28088751d1a140402085f509d239243458f0f1d39202e03285f509d20a9c3ed87ef031e10a42808d7b04611d0610290448b53019c03492891d01143e27584f509e23a5c7498e95013a216a10ed46d02e50766275832b222d06fe27a863308c101fe319807e831f0a9c2868e951e1a139428d417d866a4512004c77521b21f643878461001201f2029c05300ff0aa4744405380fe380427382a700d601ec3198e9d0a160cd434184890c7e3a3c0be90fb01ee3a2c04c826100a63a0a0bec32700de02a6740820d23f901fe03d80191d0a05f40db8e950a06471408c8e89066a18cc74e407ba4ea3a5c153807b09d23a6c03f94791c0101fe0df8e93015201fc74492751d2e01ec2748e9b044e3a3c1128e810726086c74282211fe20a9c2fd902280f749d474b82a700fe3a240fe850f1f3a3a1403d8e01043a46847478223043e089c7408e831fe23a6c2fc818f1d3215c44de872902ea07641948741101616b42d493550d96423a0c7c07b1c0206fc0c751a1a4ea3a5c153850f00f6380410e8f9d1d0a01fc744806903fa0c9c8f5876123423a0411292e11d35468603f8e8900d249d474b82a7043a07f4193911722720e4c14b801321ed087693a8e97054e06fc749807f1d1202440678e83043a087c1108e811d1e3a6ca2a8571015101ee93a8e97054e01fc744807b0122000c0068e83043a087c7408e8f1fce0f6203dd2751d2e0a9c287807f1d1207f403d83271d1e088c10f8e811d06465c387873722f9453623a8e909f3b49d474b82a700fe3a240fe8019042e0864a3b8e00854f041c08582a68a1f06fc749850f10e3120c700450f8a1e01fc7448327051a3a3ca36946e8a1f21c474c850f00064532438c1bf08fe3a4a0dfd2751d2e01fc74481fd09ce06fc7408223043a089410b8e8f1d063a6c74283270122042c7ce8e0110e215bc74c848b23423a42438c07f1d1206fc74082231d1e0c9c0fe821d1d06024493a8e97042e3a14085806909ce445c88980f301e2) (ReplayFast.packedGroup 6 0x2547458e95079a415414f8655073a1aea0bac13d1d1218d474780d11d26049409d8e810416117487e813d1d12083c2bc8067019e44cc0ce8e8b066e0514158413d8ae204f474680d11d2605d474e8633058604ec740820f0af2033c092864f248e44ca161c0d11d2604ec7408125065e0ccc7458e8f07260b0c22e4175827a3a3419a814502e907068f78e84828b046474180310126025474581451d2905d609e8e8d066a1c9409d8e81041e03447498579019e0494394413d82763a0410780d11d2615e4067812528e604f470080191d0a070474e87290062024c04a8e8b1d2a05d43299126838351cc09d8e81041e03447498579019e18cc008417582323a0c0688e9302763a0409283b7079a3a3c1c9845d0f7a1dba09ed4730279051632981cf05bd04f609d8e81019e083c8fe40118fae00442334119827a05d474e81451d1204ec7408207019e00ac03d83350e4a070408c91fd1c0107060ba8e9d02763a04103809101a23a4c03380cf09c61414285872f1d2a3a6c3ec841b0af2117a09ec13b1d020514744838f1d1a04f40a28e8901a23a4c09d8e81004a00ac03d81c11d1e0c9427184e722f203dc8028e0110a63a12192ce8d03823a3ca3981751d3a04ec74082070122034474980cf024a44cc2bc821d89123a6a0e0c13d28e605d474e81451d1204ec7408207012203447498067019e00c40e087270aea18c43ee8e8b076e0b7c31f86531d2a106c25041c181a23a4c09d8e81004a00ac03d84e309ce03dc74b811b200a38049378e84827b05d474e81451d1204ec7408207024a0d0419d8e8f1d160ef409e81c082eb0514744813b1d02081c0688e93019e18cc27a8683043a3a34a398671072605d4747421d8d06034474981451d1204ec7408207024a0cbc1998e8b1d1e0ef41c9821d06491a0e0688e93028a3a24319813b1d021a0c1c7864e8d0704ec74081451d120e3c338c0d11d2613d409d8e81040e033c04880670e5e1f648af90ab028a3a2431982968c9f0344749813b1d020494012802b00f603e415380f71d2e13f427c8e9b0ef23a520a2c1450c6b51cc8414145836618d409d8e81028a0cdc19e8e8b1d1e0e342ba4145827606cc01881448c6b0344749813b006213d474e833f028b0a7c1b5854b028918c609d8e810122081c06780670e9115d609d8e810122081c06780670c9d15c609d838f1d0105d619983391d1a3a2ca3991ce81d704ec7408025005601ec38981211d1e47141c98e8881a30ee4068813b1d020094015850d054e03ac74d84831c0205d406a8201041a081c7428e8f1d0621d474684751d22453c38c87f30a1e14742e48f0c8a1f1a2ca27448180821dfc1fac5c91d2905d601980d108de04ec2418e01054e15ac740812528da05d2075c2a702763a0410784e910e200cc068846f0ad604ec74080cf024a05d4075872881a303441c2813b1d0200c407a829f071e3a22068c13b1d02033c09280d109c6141c28084fb1d363a5474b820f012a0a9c899857102e711fc74c40d182e6413c38a84831c020fd474480d11d1a054ea39919681a300ac03d8d3f02a60cc442d850f01a23a5a1fac4831c0205cc82787150e7e42ac06783f509023a3406681528903033c0bbc17723110fd63b18177800e0a3a0b9c03308de04ec74081250ad605da0a9c13b1d02019c0678125006605cc199832f1d1e3a2c106809302a6445c15383b988f63a5a161d0bb246105ce09d8e81019e0494012802b00f603dc08c80f9023a3804742820102e643dc075d04f000603aa068c4e51d3a3a540688682841704ec1614153a1fa35ec0bd413f853e11bc1c2856b247104f63a587c102a504ee09f813d1d3a0cfc74483411d1e0cec7458ecd027e04f474e813b1d060d04747833b1d160ef41058125043b0ee43b6413d87ea1db409f821d1d1a0cc474483331d1e0cbc745813d1d260e2c192413d827e0874746813b06663a3c09e80f5006611bc82d86f087eb04ec741813f043a3a341998e8f065e3a2c1de820b024a0ee686b81c0843b0874744813b1d0604fc19e8e8f066e3a2c1de9473057a519a10ed473043a3a6c27b83b91c020fd423bc4831d250fd64cf91c28773082c034813b1d060244067915f21560ee47499241000e439a1dcc20b02763a0c04880cf128601048a6421d8e9a01a4a39820b027e04ec7418091019e00cc8af90ab043a3a3c105813b1d06024409f80f500662024749863310f9087607a83391d16098492088091d25082e09f80f501c204ec74180cf0066009401580c9041607fc1048e9b1d0a3a3c3838019067a3a747008e8910124d7c749413f82763a0c019813f07723a4c10e820b10123a6a10ec3b91d26087474a813b1d06024409e80cf2012162482d847508f6120c74c8e9b1d223a5c4058e0087730ee474e802b004a01ec09f80f701f20fd4744813b1d06033c31984f508ee3a140ff8fec88ef03e41dfc01926be380210ec3b91d3a13c4015802500f604fc07b80f90ce23a3c1fa8e8900d204ec7418091027a033c092821d1d260efc0c3905b08023a6c1db820b21a624821dfc21d1d2604fc019846e843b0ee474e83f51d1218cc10e43b9827e1a1a10ec02b004a01ec09f80f701f20fd4744813b1d06033c2768fed03fe3a1400c87091c0104fe1fa8e89027e087474584e300d204ec7418091019e))) (q (ReplayFast.packedGroup 6 0x14ca3980191c0204f474e831f01d6250c01f946681d7006470082111d1e03ac1cb417382e63a4c02983430032380486f87bb1d3905ce029947300323804152813f1d0e3a6c01f84e9031e3a74345832502e5063e02980191c020a943448e8680a709bc74b8e8d031e014a137ce8d08f6014e7498053027a3a741548e89090e3a4420b887702770abc74340539d26014c74b813b1d2a0064700910d0fb21c64153919682773a5c09d807b013a47147448e9300a609bc74e8293252a3a2a149c4e70032380415383210e1109be19480191c020a9c9af413b80a63a4c07a80ef01d20064700807b055e0aa47438e89007e09bc74e92430eea43643ec870f24fa3a148ff8e9723c213e474d8e9510da430c09d8e8084df0064700803f002201ec09e850b1d2e3a6c153893b1fc20e1413740538526014c74942938772063e1548e89031e142474e8329055507062868f0d0efe10648ff866b0e1e1f1424f418f80e6006470082af1d0e00fc1548e8904b6004403d90fb1d16024c19091ff0e1e43641478913070a3a040c88591031e3a6a029c2a91d120a4c74b80191c020abc743803f00a647fc74d870f0e2a43643b090f5082a0702192c5f50a3d0aae28385011d363a5404a818f88ea3a4423f8e99003238040c7880a852704f474e863328fd09be149803f225d06de9c48e8082f300dc21084291d223adc74a4177a8e608d200cc0191d0a120c24a8e931d2e06dc74a817902ee489a0bcce85040a07fc8968e9a82ef11dc24b80191d0a06dc74a84e700d648b41538e990bf60aac11a8e890ebe1d6c8de87db1d3a024c39941759d263a2418d806b054e138c008807b133e3a74282850b1d2a3a6c04a841b02ea457c3ed911721561c3c889845f1fc215bc1c281771d3105d6102820f1d0a3a0400c813b1c0216ac3ec8719232d04fe154850700ca34fc746817508de15ac2c8826f1d02054c38791350e6e0c9414f813f070a3a0c0bc820d1d1e143c240914c864b0a9c19e8337067e3a3c7458e9d041a024c0ec417588423a4402084291d2a141c15391890efe1a2c74e833f02e90b7e1a58e9a85635134745429781c65162105c01100f615ac2b98e81073606420ced47323c505f674880410a1e1dfc74a817b8e320c6ca39900908ea15ac74885e11d36164474080a91d1e143c494820709023a0a0bac7190fe61c3c3e284e508ea3a4480784191292127c4ae8e9c828b00fc18f947326be4624744870f00e244f403d831f1fb64d7c745886b1d11050e74590a31d0504f609e8e8d028613fc3434143a8e60d0419d833f1d1e3a2c744838b20ce4364387849522c104f627f859a8277004403d856b0ade06340cd8e9881d744f409d80eb1d1504ee278908304d60cf404a834328e60a9439e839b0b523a043ed82071d060f347ea82df0233198c18a40eb8c82420c7ed946680ff106c27887cf08c218cc74485ab0ad601ac04a807f054a3a3486f8e8728e63a5c3ed887b1d0a143480287c500e201ec1088e9b09fa21ac4378e8a81af081485e40cf824205f203cce01019a035406b80cf01a201ec03c833523c1034604e8e9509da51fa067c07123d101e67468e851c021d1c19f83411d1249bc747401181a23a4c08c8e83002213cc27683f51d350046075813d1d36004474e81450286082c09d8e81019e049403c8e8504021ca203cc0d11d26004474e813d1d360064700813b1d02033c033820b01d6050c0a28079041a1224747401181d604f474d80d11d2605d474486330286082c09d8e81019e004410083bf1d0903ae10581751d1204f474d81191d0604ec74080cf024a172474a809501d605ec74e83411d1e08348dc417b81d60464741813d1d36172474a820b02ea3a240688e9302763a04067863328aa4334747864106723a2a075c0f5041604f474d813b1d02049406482a728e63a5c74680eb066a0cbc0bd8e9d1d161ce43ee819c841705d4744813d1d360344749820b054e51cc0a18e971d1a03d40758335065e3a747458633246249940ce420b81a23a4c09d8e810ae63a642b581751d1204f474d80cf041608047428019058638049af8e9c841704ec74081751d120e3c09d8e81019e049410582971d3a051487b417782ee4f3214bc1751d120344749813b1d02019c06786330562445c8899139052d082e09e8e9b02323a0c10581751d1204ec7408067019e445c89c83251d3a0cec7b3432581a23a4c0678633052905d609e8e9b02ea0cdc745833f1d3a024c06783311d1a51cc09d8e8100ce0cf4747820d0e5e1f840cec1191d06034474985c910de3a520bac13d1d360464741813b1d02033c0928025005600c403d8143033a05d474e81450a160a7c07b8385226608041068e851d1e3ddc12a85f082eb05d41558e0101a21a14749419da8e20344749813b1d0215cc74c856b02ea04f474d8143019e049401882b1033a08041068e851d1e0b0c74e840321bd0b0e2858606856304f474d81191d06082e04a83f4833b067487b4175827a3a6c0a181191d0604ec7408067019e0094015807b1d2e1dec27e8e8501ee08042e48e95012a1f6c387839e82870094015807b01f20a9c07b84fd1d2d04f6018813d1d1205d419e8143033b0e1414f4143827a3a240ba833d02763a0410780d11d2615e408c8e83028605040678125006234fc31a91330126) (q (ReplayFast.packedGroup 6 0x1cdc0298e81001e0044124891322fa050a03fc0531d02003c07c80191c020474742820123f901ee0298e81001e0474742820101f200640b98e008007014c740800f01f200647008e8f041a000c9308e88800701ec00c8e01000600fc743800d84c6003c070829e8007014c7408e8f041a00647008065001e03e48738e8f00a63a04001800d00fe1c3c39b842a80ff003c07c80192312380203dce8f00f63a2403f800d00060e140298e81041a003c07c801905fe380203fc0531d02083400c8e01070a0aa43828e8c80f7014c14483a280a7037474480a921b201ec1c290671d16014c36f800f00fe047474281211d2e038400c8e011a7e0d4c06893dd257609642c1828f1d32034c4dd40d181ba3a2403d838501521ee4007807f023a3a141db83f71d1e080c3a8407b80f60374744407b80f600440c5800f00fe0474029801901a202a43e7800f00fe047474281211d2e014c2b580f90032380400884e708ca16ac74e8e95252e3a2c19092a1040a0b7a06ec2a900fd03460d885891d2502a6387808680ff014c0548e930b223a6c2c48e9900323804746807f1d12003c07c819d0ebe1fc40688e9709d217d428d8475201e3a4474a817b032d034602980a91d26164474d85891d323a34007811f1d0a08142fb817681533a3403f8e890636014c2b580870e1e1f3c86c80a902ea0a4400b84628153014c2b580870e1e1f3c746807f1d120c6c00c800f21b2004403d8e970246139c22f8017051e0e1489040878032380489d800e80ff014c00780f901b60064700801100f601fc0c586df0732021c3878424810f3a3403f87b900f600440c5839b1d1e0a9474380191c0200fc1c2800f052e4a7474e945101d64014742407f80a6061400c8e011d1a003c07c82a50e7a0ac47434053801e03e406d80191c02004403d8191031a014c749807f1d1a021c744839b07420e6474784250e1e1ee406e9467070a003c07180191c0201ec94e94511d0a09442f8408780fe014c749801100f606440c6800f01f2038c00c8e01010e05d40918251232e1c3c2f880dc810f01fc746831b003238040298e93002201ec0c8818d010e003c07c870880ff014c749801100f606440c68087070a003c07c80191c0201fc747839b1d12465c38790d90efa003c07180e10c661d1203fc00f002201ec0c8838501f2006470082a91d120c9c29a813a80a7004403d800f00323804029817908e601fc0919183232501fe23c8053802201ec0c6800f0032014c80281b080a7004403d818d001e006403f80531d1901fe00c850d002201ec0c6800f0686093c0914053823a06c2007c0191c02004403d8053028a3a4c0688e97001e01fc28385091d363a74102820f1d0a3a040be81791d3217d40cf407f828a3a4c03f8e89001e02a4740820d1d1e01ec0398ff91d16054c38790d9122502a60be80d11d2e02a40a28e9300e6014c03f8e8906360064700801100f606441c281530e1e4364833828f052a3a2c003809b2012116407b8e951d220cec0e08e9c82a70064700815300a505f60db8e8f001e034474b81451d260064700805300fe3a24a39821d1d02083c74d85851d32465c23a817c843b15ac0688e97028a3a4c00c85890b223a644de8e9a836f003c0a28e93041a08440db400f81a23a5c05481451d2601cc029807f1d120c6c00c8e0128e601ec10e8e8b04c23a44020819712861c3c04a800f21b23a5414785011ff20e2c7474261828a11d4749421d8152014c03f8e8906360064700947300ca024c88b80191c0206740294197808247fa0c7c2011d0903460a2947e8153051474983b9031e3a6c029807f1d120c6ca3980191c0203440548e8f028a3a4c03984eb09ca3a7474a809d0e0d063e029807f1d120c6ca3980191c0203440548e8f028a3a4c039807b09d213dc2778e971d3a3a541a0910081a30514749807300323804029807f1d12004403d80d1031606341c285911d3613a427b84ef1d2e3a7474a910106763a2c83390d90e1e1da4a2f40d1828a3a4c03980191c02014c03f8e8928e6004403d80870322164474d84e909ee13bc74b8e9d1d2a034488091970b1a0cec3878e8f07d23a2a0bcc19b031905d6319813c828b051474b805300fe3a2418d80191c0251cc9af813d827a3a720a2c45500a601fc744831b00323804a39807b232205d42738e9d028a3a2c04d833b01ee01bc740817902e6025494b8e9482f308340c78e8e828b01fc74480191c02014c27391911d3a11540ba81451d1e0d040bc818f1d02065c04e8e95083646b40ce863f0fbe12820c7c20f043905e603f8e890126139c00c8e0100a60c6ca39817380ca463a0a2c07f1d12098400c8e0100a601fc744831b28e61a0403f838b1d1103ae00c81451c0101fe075833f1d3a014c03f8e970d1613ac19b8e8b01260cf4747831701ce01c4a3980191c0249a4743826302e63a4c09f80191c020194008821128ca1f6c01c87ef02f105ce1a1801921be38020a2c8f123fd04fe09f8e9a80ff03ac02983371d16024c19e8e8f067e3a7418b94730032380423d84871d263a4427a80412312250c3878211041201fc74d83f51d0503ae038807b02e63a5c8808e95028a03ac749414582e60ee2075c1731d2e01c402980191c0201ec0758e9b09fa21ac745813d1d3a19040a2946681d713b404a81731d2e) (ReplayFast.packedGroup 6 0x13bc24a8c110b4e309a277cc270a3e2b9c277825b202513be6138c25183e4894434881d17be13bc2ba8bcc8b130d549ff457587d64afa277cc1f184e147c5738575184a255c4ad85890dd61ba412d92bf07ce1cac2a1922f0b9a129c9bb85fd09de102a2fec575245e147c57384951822255c4ad8229049207bc30180f70a1a0a742708079089a4fa22c4cc1f184e15d428f8ae7184a255c4ad92bf07ce103c206922f047609248eb457597da309c24a8c11184a145428f8ae7214e21a440e85fd0baa162228fcc250a3e15d2303c665079e4b749bd4575892a30446128c270aea2fb428a93a3183d15d6365825b0d7e1b94430886710be218c386902b08ee1bd45af83e70a86172c253866503a630944ab895b0aea1a344ef850d0faa113405b84e08bef175440c45e18bae0fac8954589896e1cac975901317be12546088515184e307c366858926462f341f585a98cde0ef22c4cc270b3e4e8a23cc4792495096e2ea86cb04b6125460885890b1b16946134589984e309424a825b18221b9442f902b276e307a2c2c351081504fe10d813e8b070584227856484b7096c60c42ef86864e1a12dcc25183e1b0424a8c11256219bc30b93b107d2220c44288870a262094419870d1f2a18a431c868f009a036412d87d10ece207c177827e8aeb508460c4495892a309a2b8c6c31de1143e30a8628892b29642e084950a1e301c2f585e90d961afc2ea895712b61bec129854f15ce255c4ad840f08260f9ca0f912b07ca2d7a2a7c6fb1f462602287c50f17f6094c2a7816f2351153e37d85a30a6612542ea915d021d14d6849851f8cde307a28dc4470ac1143e2de895712b626e2280ced10dc913be1a788c4892b1bec24a8a58899727942658e76892b094c7e14247848e1842241c4ff00210e7e1cf8560890310e49778479a58618a223bc3e50eb111be12a861288cf2d7c1ee83e517be06545734465829a0792231c62b23160e7222fc45f1a2a19e468b445f8cda19bc689445d811e019407d925e885710ac8c3879488b3187c33c8638884b0814101887e8843500425880f707eb17bc9bb43e98c2e4ac44f189b2860319b4180921e877f197432b833b0d0d0ef6908868c877319bc09d43a1812645021cfc60b207e183a1cec35b07b60e0a1ccc2b5072f0cf414f4395a4d6208a1a5c04f034d07860f085fe86830f9c2ea93f680a70d042d3805306962da2029c3410b4e2e3c2f98eed16aa014c1ed8b77062f0fdc1b3888e80a70d042d386bf062e014c5ca434b875a2d521a0cb6317360c5c1a08bb9173616845d286c30be63bb418b859f030a014c947808b11722b521a0cbb90cde1b4c3618b7506b22ed430b868f108e209442a854f0c510cc61f58b80862f0c5c2d386c306862ed41988bb8866f153c81d433586c22152198c5f31dda19bc1988b63251e2b54122840b07ce0dec4e84331903e458c4418324865f150c76f43258bea4ac218bc3430be62e6c7768b93172a022c36686170cde0c642fa92b111060c5c44243198c2e1b34346884710920c5e4128833124d0bfe273851c85bf09e4412879b26a218aa16ec2b91b690b0e2858686856314f425594430acd0aae7fb9207030e4052153c6c325e50a5e33693d2833306641d14295a3fe139c926429383ee01540fa428f80b6015c0fc426f812a262a131c1392591098614e83fd26590946a209202843b3ee425e8ec2841f0444105c055017907060e591a7215a07da0dbc5e726ed067e330925a833b00d416b82dd0676474a0cbcc510c55063e33182cd0625062e28a868c82fb1a6c778417b8066008c0b24179977a2ebc28a8b8c82ef4de45484175813a140c80c41738dd610320a9c52709c105160a28aab152e168455041459532169c7f7414394fe2a042d38a88827f414c2f8413d8422271a09dc6170d1a25a431441298a7a1b2c47e85670b3e10cc48a41218b663ba208ec3e5123903e6225856881d710cc24d942281bb168c97740d58d7e254c1be8ef681a70f745ec40d1a2fe069a056c2270be102a633182cd0cb9021e255876a80ff1984332819480f7199499840798d6e1abc1d240538cde212a00cc07700c64ea2008c34120a1003e33f86870a0a1972002c4cf21c1000e007835500320014001800f1d1a048c18f813c800b000c007811d1d1a0c7474783191d160c7c74e831b1d12034c0298e81000a3a4c043870f278a15ac10585791d320b0c74d400580060c7474783191d160c6c74480d3001e03e407180db003238040088d3f0e7a0e541ce81290ad610949e2870e8007014c740800f01f20064700800301aa001403c9004800b000c00c807b001e048c002947e80f7000c06a80531d02003c07c80191c02048474b8079a3d2001474980191c0213a409f400580a63a04007801909ce13d42798e97200a3a7403c8e9a8007014c74080050006063a006c11920a9000e007800500a63a041038e83000601fc74480a900f63a3407c80191c0200440068e8b289a519a006c24921450016001807f1d1202a40298e81001e03e400c8e0100ca439c002803f21ee3a1c1c2800c8153003c0088d3f012602447458e8304d60f348518fd520aa198c33e80ac80ff000c0298e81001e03e400c8e0100ca34f403f8e8d010e1c3c38a871701521d848798e85068a080481687db07ca02448bb40a9a1b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x118a185c30b0b9d22f64b4818a915f006405c8fc524b2508c4b781f8914f18540cf482b8d3e47b22fec4390bfa1a6434d882b0c51227e99991b08fc31f848b74899a0de0e72427c70d288e1a3a3f0cbfb10591bfe40e88be8dbb1b741c14631859a4d1c05444498032072c8b484b3270110be4719156846f1ae48ab423382aa0f347b2418d8a1648120aac6610956122432d40ed9dbe50f435a84ab010e4adc2e740778032152c4eb803680e722cc217807180320552037c84f031501b6330903d1dbd018e3f084a0805300644268efb0592152a012c4490ac1006e099818c8033006c03b8063004a05a400c807300da01dc31880ed00c601c403780290036234c44f845303f6135c9ca86ff07450066318824d00da122c00c407380c608cc50288d280db01b42cf8063046e234a036c06301da0d441a1807300da126428688cd113222f444f88c30d2609e44b48f9480ef01dc61389e480ef18c4613848700ee1bec83942379ac208dc453463193f222bc031807300e201bc44f93950c621b7c11b859f0b3122be4fc801b004a018c0b2807100de281431882370b3e158c457423780e201bc1d183e700c608da502d395113d254e194895293f3018c4694441882e11024c3c5330ae125de37d8976916b4d2c31740ed81da018c44f40ed81da01c403682b504ee261c9ca8063916a018a4c3c07100de0e8c1f38987116a233445e89d11185261e00c80630b3e08da076c07100de01b415a8277142227e450280ed130e0e8c077c3e713a103b65028a1100da01c415a827701de03b40378d6707ce1a1c3378f430726245a6b3c07100da0ad413b89d09ac30eb444f4d3f8df6447211bc8d3119a4afc461423380e201bc72340c9846e032411948b58b8222d217ec0a305f922d6037806d04a606ba457c8b50b4622ba242d0d90e1e1d8a03bc48500ed34f621989e498ab10cc28683b898a302e4332831480c7018c039806f00ee16e492492a2984f16c42dd8076912322447a54c258cd61a3260fc19f0d6a3b7a500c53d1401306612492da98231ae42a58c0785aa0f5a5cec05d27692e463609158959b2b345ad83e515c52b4e56983e316c11ee632b865d06764aea19cc3390f710d2e7eb834a8c87190c3464b8f971e2e742d18b90801b003418641db83b6359a0efc09922e1076e0ed81df03aa3aba5fdc78927e52fb637d860e96ef2d541ed8b7697bf3b6480f84bd20392f5e048910881af17e406b46978cda1a5a221c7390f96110a5e6c5bb0ad12e668148566972b10e49044b5f882e2b9a587d3bd28152b9e03584f522292b163ba85648a97152c2a480369533169c57841538cca054a10dc6130436182a53fc6210931296605485051c9927a660a839d1905279e1ef83db15d5278e33190b493bf338c6838cf30b4233724deccf90bae33a24ddd4391c52080470949b98cc618941658658841308241038201041a3daa104c9b903fe082479249b99e323c5a4cfc99f1e5a07fc790499f840e08047b9498b859a466a4aec6b525824bac2e5495b8b462a52182c09b0609255e04891a281af139408580d72329254e07d935e8c8712e43214949a0ca4e8476f4943a44a35849c5493b8872210a494c3db15890e5e1cd8396924f150c2cb4921875a293a48eca6314e2168c532491381d212c42e785d10e0e1ad432f49078bca173a481c445272123e65c88053173123c606c804123b123263a391cb0b55171e2e392830ac5231626e927909b122e60bd88f8911f0b2c3129404810b021415a47d78a821f5a440c5bf01f121f6312827490f716fc4f848758d824f3a438c5150d25163e0c2858e852b105c14a486fa67a00dc312891e831317ac0c4486d812e0c32435c147282d216e019802302d5214e073933d10a51e4e1418285006d08d608483450f2608d2429c6df2152405a405c53b0ac1202654b8a2f029a29723f7c66f03151f660d9914a8faf02dc0b247c38552415418647c1856a1cf4186448580c639fa238c48508e2499a3dec60d140d1eee60d92d91a211ee635986ad0d7251ea3cdd2d918351e5686783db07c62c3a3bfc3e307be2f5a3bed16515c245941ef8bd88ef70fac83d477998aa096a3bbc6cb12291dd60ac8161006d1dbe9bf90708907047c241446587c6119222cc6d308b11db636a93288ed3129c4f347518d9a41aa3a6c20120591d2e12991da8e9313ac4a4468580621a123a3c4ed24ad1d1625c91dc8b0716fc2c1473f8df65062399c6fb13d11cae27380d88e5316cca1b44cd89f21332393c56f120d1c96038886a841f07cc1074709811e3ac2382c53b28651c0e36690e28d4b1b0c35246f18a86500236ec6c30f391aee35f89528d1316f44dc4685803e4df2341c6c50db919f61f18e5c8ce3016c83e465382ca059c02e89e48c9f08f420543d9a1fa44e491a83d88c6b019c106915e8c631ac494d44798c2e168c23c45fd8872169ca1f43a187420f1a2c6c50d0d2514d6386818a8a3f185c9ec92c323d912562eb8d9884b71254608825b180e16346128c27092a304412d8c070bae14d2277cf510815119e219920a84b713bc6138a590a3e2fec29d859f08ce2f3412d931e88cf147c5fd84ef0b3e14ec24a8c11184e29642c18f130d7e30941608bed0a2a255c4ad86d104b6307c33783bd22c60f9c23389df1cee1f5421189e48a3f) (ReplayFast.packedGroup 6 0x323e25693c8991b323c2d28c8c97e743845f985a517e944f629e938d250944ee52785a714a532466488515198544ce92c8d6700f541a60ad87929ff319b4268923f26e639bc3464b25964a2cf22fec6c520b5177e36285de805346bc01445eb8b4e17f216fc3e105bd06260c485ea8abf0f7483441398abe04e27bec8b31b6d1a1637d8ff8879300cc342433987920ce21c0c6c507011a563628f7c84df01ac137417d8d2a05f238dc1030e3540561f3938e8843150c210442b825610aa128c54304a1181608486049ccb14f47324377a6fe0dda156c6630559384e80f8ab885f70f8417d47d5a6fe1f52590d37f1c252c7e59085a70b4a2c7a592cb19113e2c92058c66501624a02229cff1096a03cc0b6901480bb0174229512f8116034259bd23f166e1342896c59f0c260512771c66d1dc5449e1ee83e117c140ee81d9146946b0f6c51a4b7f832a2dfa891c15f03e944862d882e926de3f840ad844714221e4c01b82c907ae07c41864b7f96fe44765f083dd16c120f641e8aa2a22b19b43b640d1848a0342177c2ef0d21403e06f900ea21f170412989770116420a886c2271f7544262dd89e513e214f47a39005088e12d2841d299044606ba56cc6fb04a61fb24adc95b153d2b068418ac107ba2b62880c66509c2136405b80b109461c843ea4a6794ce169c5314c4fa202313c62151018b4e169462050ff875a43f662f85a718953c1e2e08f0697872f1c2d38bc2a1f70eb453550e795ca0f945ae50e58b82448a6f8c14d1be143862d390df8b46300257ec3e315f9434e60985a717f9433e0d88133035d433622584e0a187113c02d8568a17b234c28d8165006e111c5cc451b8b7e158c2df851b0ee942ee60685a717ed42ae39e830e997b169c2d28cbc989f168c62750a9839a429c2e786b927d5429e0e685d0a1470084141942885eb4c4417a4bcb8da22f2a629c6cd18a542861f083dd17b5424e9938bf8a11f316c2d38c4696cb2d941ee83db169d2d965b283e1177d422611382230b29420e1f283df16a141f62df89e498a71b3c3688c52873f178c1cf5029a0520c3a83dcc63075a305a83ac11106213f6e2ea8fdaa00b3fc447e47858f0a401447e50738cca456a537d0ff14dd0d2e789815f048a07ec1a581f48bd717ac1cf5071822a4c12835c5b30a7600943ba81208f0b073c29e92850ba217943c250678d961bd2569cad320ce0f94574506987ca0f8456c489991321d62833c3e115a5416e1f1881ea0a316ec2a7504f86a234fa7a8c3ab25d63d42822d45715292dfe1f083db15a606545bf4713881e183c3898612a07f094c0d8413982724fea81dc0e101ea14ba817d0c720ea14ba0c4c53b0b5e0622816c5a70b463262449c5b911253f9e1ff8fe698f331dc2d28c7896434b9c5905029a60a0c42813d39b0be13c867908a9aa047289c54180a3147d407e54885a315393c661f1814d0ae136de2df88fd1e3227926a0c3e503c9043e29985d7021e35046db814702de494280ecaa30b4e2a3a80cc447184d25b647e9285284e18344b681aea02f24641d15015a50a140c7f8500f8476071490b43f58a860fd2802cfe102c93fe62de82530c253fde2df81aa9fe314f4a214fef81be4f027c1cf8311053fb60cd83a885eb0bd46614fe783020e8a11cc23902ba069a11fc23f035d3f86a18856294a3293c2d18a509fb7126c73b47438a7a1d0a7d1c22701ed11be471846f01ed3e7635c8bfb1d9f113c7674f779552169454f4f678b6a022c1298f409ea3178c9914f4b86aa102a790c5a3151d3c6622387749e2f0daca044f0d88362b9a778c5c10a9d3b662f285cb060e256425684b125e93b46045815f0b7e32da766c15b006d1d0e36393410e853ac60ad8b989d5f09dc6284e9d886625222c6c87f10ce1754386858d12b1095612a90889d3736ec3464e998cda062a74bc4330a2a482a1cfc53b073d3a562d7880a873f45ec2d7839e9d270f94a104e918bc6249a747c49b07553a3625986569d1706cc5034e89817207da1e1c3eb20561eb483d85d5078606cc9424e8783aa452a742c35111731bec8fd47b18cda213a2a7c24d22d6153c399478591724eaa25ec6190f621ecc4138785106e18b444a84bd0c9122d621988b49d0709e41ce4e8186aa0d3c07b4e7f901e0c3272ec823105e4f4a726d4270ca530460e18e008227044c0604019803230425ccc01917310c1600c830483bf00640ef454b8032152a587c019161d2b1600c8ac490df00644374671803219c23c9c0190f251dd600c87749227006448948538032214a210c0190841120e00c84828a9f00642a746078032181a0bac01902e9098e00c82628557006415549a38032268a067c019019d004600c80109c93006480b49a9803226a20bfc01902fd1f5600c87d486ef00641bb49b1803226c2479c01911e5391e00c93929c2700649cb4e018032507a6dac019221d35ee00c93f88a8f00642a34239803208e2378c0190de1359e00c93d09ac300649f4472180321c82613c019266914ae00c852a97f7006499e4a69803246d2508c01926f5281600c938093f3006490e49d7803243ea4b7c0191ff11a2600c8688901f0064407470780321c1a389c0190e2525a600c91e081ef006407b48e3803240ba01bc019006d234e00c9028919b126c2e948c38c2e1b64534446384f2)) (q (ReplayFast.packedGroup 6 0x2cf659a8b3f1d322cf2970c92317b54b7e450889d14b63f6452952dd97d610e45fc40198032464a1c0c43907014b6e566881ea5b31bec2db931697272e4c5d3416f82de140296ac0b327d94b469df830e842f084410b52c98bca12c473b4c9d993a169465152c3848a104a95dc53d1f020d1c8c952b7a072438a957c16b03614ab62af86ba88a7401447e89e50846114a120c24113d54a96983853d0ac63f8496a4e658a7a399281cc19516fe1344365825b07c22df2560c36707ee4c6c49486af123d24a61b383f71f9240e480b455f9582157c1f189289fc73f8c4f241a58b7a40120d1c1a303494a8e1fb93be8333066415a52a18d7e1b2c89b41998332102a732ce6523254a7e1129284a53b09147a0529b87ee3f2416a8376a52b08ec4f5528d89164b425cbc3f5282a463c2108e01058e0c3a5becb9717562df41ed91b2a5032d4c1ee8bd2a23b447494040d381a62d62944c77f15bd4a0e56e941b17a92bb61f183db15d92b0e1f183e115852b162df8ac4840b0c7c0848205213d4a065fe8c13216e2f3a93cc66d109549d656485a724e7499c5704ac9a4e60f8c1f08ac8a4e72d541f28adca4df05340be5265a4ca2b6a50bd26f07c60f8450b526f94620f9450c526787ca49ba487c25b07c6243a568cad30d75243e568825a921b217c81588670e1a0f941f1890f121a499a937c3e316b149a61d68bd8a4cf3fe412d526587ca0f8c5a942ad84e24a7c9ee840a846b12ac0cf80a9077e142c079830a842f0c7411a4059855a01640c74191836206b410b81908f7b12ac0cf83bf01c213fc462459d8f7a1672280c6cf0a01493653484e09727169c5c94f5f8416045424c4e5da49a291a25ac0f3096916ce2d98f5e94ff39748b7440794fe101a63bc4db094603da20ec41d15cd310635f875921c61fe434d86cf0da215646204c7398ee0bb46394a7594ea29da930cb9b174a16845d7484b8d7e212a91ec8e30c25329e91e8ca6a48f491c626525fa5e2334292dc6b50cad491e9238c56a4af10e48ac4a758b4a29d2663d2e3198d49466788d050b42336a926ca3d0b4a28ea924c18b1519491e2d08c60a47b168464f523996762ca42d08b3280df01bc7035235999610e465352318a96129c2e885cb263207c439a84dca45b478c55f522b8daa1b4c67352138d82484a913cceb19a23e4467d518ba31632d2912ccef19ae1684680521d886635aa7c2c6b11f0948665dd88751769485e7c0848b11f9165e2278f8084c700dc13181330b2d3b4e1568055031d33b62dc943499a718547694cad8dca21843fb8825206e3e546768cad25de334a80bd01707a5476e2a591daa15f0c7c857419d80e2067401b4e8d8cb6026c0388e8d006d021604280f69c1b1ac470652118d9e1b3467350918c2a0b5a6b6cc25212235b2906c6170c71453e28583be98fb1a34286914e98f331e42d185a718f9481e2ea8e76a3ff4cdc33c942d110547ee91791f389560efa8f7cdbb0d1d307e2ea8669183d47ae55e866d157d192e312864aa3d34d6c94c464b80e2192c04d865a8247048c07b51e38cde2ae28f0c1cb2343152425985d09e13185c31b8f090c55459695692aea1d30e2c7a146878d724592153c78b054e43a441492188ca3188c0cec19d2329038607080e30d0d192e33f80710ca2192c07391a0834b013c0d281faa3bb4be431751db896610c2214c42908d20efa0a7c14f061d0b5e330876b05ae195a8ebcabf157227445594cbf8d6a32fc46951d18c2e2a7a8dacd010bae33ba54fc6c125bd2a5601991b488f34a3454f8ab7152a11e4558451f95422aac54b8ab31572147c54451cf9a0a175c67851cd97760f945a551cb841e102a8e2ccfd0b4e334a64acca50b4e32528e1c9ab138a27bc2d089daa15742ac15a51b98cde44da8dac4b313a946c6206840f069e090407b51ad88be44da8d4c3550841468e2ea86f88b531b4c2d451a18c46196c8268686a3330ffc8c9519589521daa467c8cf054a0e8a467c8cf055e102a8c9d3990b9946463368d72a31f12c4396518b887233728c3d01d1f2a05da7f9c3f51fe61bc2204c40903ed460e81b8f9515690ce637583389f9b2ef468b8c8b18e23f3466e46b38d661ae42cec59d0b2d45fe330833aa2db0f748b693a68673198c19c50b78da246ca812c51527451cbe55e9025157d120e20984830819018e031872e9fe712b407b433982e6104c107833906190cee007865885af0cec16b465b8cb2196c04e807086530c6c08290b686430c8419483271fe5314e62990e2a107420c207425781c203c412b5179a3e645ba8bbc03d0076000a8b8c3990819095637d8254877b19b41de51658d6e10c28b0d3551dc50bf61f282fca263504c28585f081eb03d489848b1a05622c28afc11f0a5d3d462da8f50a2bb27c47a84c318116149c618514f904a20e490f93bb201944f629e913d08461742278ca9327a61064278923ca29b129c8a3c1c9006d45166288fdf24b201ec13292b9134505f60be90e2a0131b3c2d290e29127098c44943378d7e0cdc8714c318932199480484d8985b10cc904458b8b162daa615cc2d185e30c42f58c2aa2834cac622456583623d7c2b281ad042e4542862c62910571a7c2ad438190560e027ecc5150316381c45f86931fb20c7c10290c4a1c3168c44f480b8b66202a4e0c9c1110d) (q (ReplayFast.packedGroup 6 0xf8c5668b09162a0d444918edb20162cf242dc0c100e6303460d8be90a2a1d2e9d18c16818303041c380730e96216c1a888e107c60bdc2d38b0316262c9c04589230a2a2c8c8b2831891c301cc3a5885b06a203041c386bf0d961e2c42c83ad106a1ff44708c9511da022c15a8391192523b636585a701160ad41c88ca291c31c3441a882900e61d2c42d835101820e1c47088ed0b4a23bc0c5866f22ca311c65d89e30b1e083ca0b48ef86a2022c15a82890b3e01cc6258ce319aa0614a0b8459210a082c4f18cb091db20d43658cc901160ad41c88cc491c3169c21c91ed05ee1a7c470485b8e9601cc42d8ac90b4e3b4a42dc0c1075a1d2c03983870d7e1e2c414885b11da2e0c13c8f95192523b62d38b8704f23e54651485b8d7e01cc3c588290dce1e8c42d88f904f23e543158c47198a1a842d2838310d632ea42dc6bf0b4e10e492b925517511d2e06080730e960d4435d83db07c60bdc17086cb1db6219c42f870d2056216c58d8b0111d623a44918ff91649216e434881d10ce1c344308381164e23bc4768fd88e971aec1f183e115920bb456340c180e60e1c5e986cb01821d2c1a8839f212620c441a88330cde209444388490d1a1bcc98885f517cd1d2e5e986bf24ea207c4188847073e0d0c34785258cde424a1cfc08b0d960ad484983918512185c337863881831b2c0398bd31db61aec060886110ce217c1cf882510721c3481582e106a2248c12d92ef1ade24d47fc438780e60e1c1c885250b8f0f8c5134525a03a1aea1c8c38700e60e441f18a25143e0bb4510439180e61afc35d878b208a050c38681770cde495c924438794aa01cc1c88bd3070e44ec203c39f06a21b2c76d80c110ce0fdc49e81730f62096a1c8c39100e624ac1d68a6712420bb4530439180e60e1c50b8351227624ac36586e5018221844338923104a1c3412d92ef14990e1e039913b0d75030635f86e510c24a0c9998b5880e703041c38f6700e6094c0efc08b0b8206960d790cf03620604779885b02d600744bb83fd11c6101a039c2530df64d5c363873f0b7a171c04581af0e96433c0b081a50b8a01cc1c8897681830e1c37d80c106a2357c12a841307ce0fdc1fe83ff141614940ef846f88de287437d8479236e396a23cc47925421aec337901e88df295436586fb0d7e098c72d8a4b27b5098e35f826314a24a2476d88610fee4a0c06e8b5883bf149437d85b50bd2182a060ca1708de1bec35f80c115621f1c3c5902b0e1a2ab49b292b10a1a175472d40c183be285c23780c10d7e1aec3e387592056204c8378827147228ec4298a410c2e15be958856f136528e613c9255153e10cc35093391799214e55b898d1489077e23780c1070e1bec429855f04aa0d9c1fb8929260e4d5c1e882d32592077a429ca5508de1afc35d859f14ae1c0e4f2843322b111be0608a1708de3c8435d446f81821c0c50b846e8e0729443818262873f0e7c564426394a21aea060c3870312059c13192292046000c12a80c084c7285c1c3818904c611be35f8759104e214c2378a37131a2a12429ca39131a2a42237c43924ae495452042638d7e2934527925714ad06262dd86fb0dbe3a540c487051dd2111c0b28031005604cc13188530bd211ba5e5cad313ba1e5246ece8511ba1a22531c3e70686246a505c9f91cfd206e5848a0a8f0b03d44fc470395922b341cfc2ed24c90e1e37d83871d0a0e7c2cf892b14de09543c287030dc61bec35f892110360eb450d8a6114d60f8c92b481b84b6293440d88251dc51e161a8866313c6428c39d91708e071e14884439f870e3a1437d8d5f14de0e7c66c870314c60eb41f18a1a94c70f9c91f825a8e07298c1d6870314d5298e5e590e2873f24ac49082ed14c50e1e37d838724ce167c8d7892b0b3e0e7c3708a170d7e1d64413850f8d8e23f44f286530866143c989439f8df60e7a933c3870df616ec5bd91af84a61cfc04591e9251a3a52531ca4d07330eb45304387a35e0e644958a17070d247652883ad12390e1e49086e30d7e207c3ac8883104e29bc53191750c2e498c92b8337070e2982531d0fb14ad24864908a62a35f2dec1ccc253011617041cc4ff3867a0ad25bdca170d750e6681f90cf035e05ac7798021003a2dec8f482250b221264471834f0732246a5bdc25317d9034e5bd80d2805f00bc7f94a958a7a2a528aec5af22b90f661c983d8a32b1b1c8d251218ad62dca29fc6232329009629f8024821f1b540874bd78a7644822f0c6d50bc12e5623a87288473007411c48c38d82230a5bfc6c317291d060858740897b2dfc569423384f212f203bd1af00ed03b611980ec9227081c5eb47c3854a1f0a24ac6d50929038e071891287b30c9c1ec46078132181a726ce4d11f93b4e93382f69a07085494247858a7a1e12525ca1907be292a29ac86110ce14d45ac4bd3a5d62fba5accadb28362f4a5aacb5916a617ac5aa4c118cc6248c0c79415012e02cc608872114b21adc03881c71e61016602c8ed31f010e06412838096130f8c1ed8b08943b0f8c1ed8a1c99b31b1c9554cb19a0632c42f58cd898230b3431883d5284a1414608531787ce273a988c61726ca47b428a8bf4a5cf209412d921f0866186441c92e725e741f452d52f18cd25092977c81b25d63a645fa52eb982617ac5fe52e78cda190a971c49b1575) (ReplayFast.packedGroup 6 0x6644a58c1b15c6251c7fc83df25c2096a0cccb0907c6016459e411d818604745f480731942030480483ad193630e425f8a82823b01cc06180c10d7e09ac17087c7103e40ac4238199042e40241078319139a272c08e8ce684d71b2c03980c301821afc96d90e3108e220c10b81990b4a09ac1d683190a2a4d9463184bf19cd0c663cd84bf19d109ae60d87ef182d066610b8cf519f230343379175075a212c1f38c5906860e1c0cc421795462ab43f78ab0841f022c29d8583041e0d4415a87c10e7a02f418786eb2115083e2c79417041e0032061c26b01860d441c8808b056a0a2410b831907c62c6c58b837b1e850c6606080c306a20de41c8808b056a085c365826b0b3e0eb422a83871875085e06183510722022c15a8289042e09ac36583790b3e03042d983db07c6190c28a8319161601641f48b428c872f2c5a28b4908b220c44128d3d24c516ce06183510722022c15a8379042e09ac365859f01821afc1d6881f108e11542d98e99070e1cf43918c688b670e1c63544558d7e1d6441391591f2a10cc1ba8f550a6215821c8c379042e09ac36586bf0722287c5438a8507c619bc8b185f526d90e460618379042e09ac03980c107220f8c50e8a2d00b21454515837b1dc90e462d2859f0d7e0eb440f8759108e209c22a851526ca2a741c88a6a88ab1afc3ac88270b3e29bc7bb83918dbe143a10bc26b00e60bdc1f180c306a20b8436580c10d7e0ce404582b50512085c6528ca30c2e19bc31c881f1061085e170833905ee0f8c1d68391042e0e1c62d4391875a317c1c3c29b1ef90ce617b83e30d7e1f1c40f902b108e2a9455488bb116e0472135c3790182030c1c383510d960ce45f78a4d17d6022c135866f063220d42fa888724b90ce61bc80c101860e1c1a886cb0b3e0e441e6808b056a0a2419c851506322b941ef8bdd00b2096c1f4c6190cda26b47ed906086730d445e587951842096c9538459106220d441c942d110e04a419c8fd2879b296c52b85150cde41842ea8e4c87230e1c2d2835105c2167c35f87c7103e40ac423839101160f3428a818b1d320c64334825b12aa30144dc853b0a350f361a8808b056a0a2435f87c710263024610915908b21d44219825b08aa16cc7af89e28723296c44e88a1023a295a1c3c07306a22f9c60983910efa016412d866d079a1b2c1c38a52879b18644188833104a20e44248643243d0e464a2894105c21afc3e3881f2056211c607811d8cde4d948ba92b11cde212a061c3790b3e030403980c3023a3b4c1f183e115a62b1c28a8391159d0476061807306f203041e6811d07d216941d686bf0f8e14d4815827917162e145c48b67258a3bfa29ac6bf0eb22a7c83786a10c2e0e0c61d886b19390fa635f8a370eb209e44138f951509047608e86bf0eb2209c1bc83cd0b4a030c2cf80c1075a0fa43818b6f174212fe5ca936e87d334f492a411d879a030c35f8759104e207c42388590fd6214c28a8e9903164d943348a4114522ad413c84c5023a2a7c24d82b70c2a197a1e6c0c301820eb403983cd194a2e1c5408c3704f20fa464c935919450fa677f87290baa11541f48ca2879b01cc17b80c306f2167c06086bf079a2eb45d482178d7e207c42388590eaa1f1c815866f26ca2e4434a91752562212c25f821703d50f363ac882720de09e492a8a9f08661a841c181470ad1030e03983790b3e03040618ed315a6499428a90e7072334f41dc43198cde0c62061c6cb0d7e1f1c40980c317de29341358343109619bc5f5426b81160ad41c88bea81870f342d286bf103e211c20c80c316c214549b28b5c81871afc40f88470eb2209c3e3881301860d0c4388c210d7e1d64413926308664bca061c53501160ad414480c3013609ac6db40c38d961afc061851526ca482c6d28c048187022c6108c090c2e498c3a886390a7613d4478858301862c1229acae90a2a4d94572441994b614549b28a56879b01cc35f87c710261b2c6098a53070e0d0c425866f181d0e1e04582b50722303a1bcc6bb018201cc76d886710be1c34815838707b60f8c1f082f7079a0de458d88eb11d22c047fc805916310de61f183e1079a0d441ed8edb10be40ac43088250d961afc29a84191692192430c891522de0adc2198379061a0c3c38586eb0a624dbc2b38b31041e3dec8aa44199db621a440e885f2056219c38688610fca1b2c74c8d7d1eb6381c438818b11fe1062324cedb10c220e43658b490c322454324849b0972481c82f453586a23b6c434881d10be40ac433870d10c21f943658bcb124635f47ad8e0710e2062c4738419884a42ba1e6cedb10d22074433870d15a6236446d8fd9158d0e1e76d885f2056219c38688610d76030435f838724ca24d449b8bef16b20b847fc805904b50e1e76d8869103a217c81588670e1a21843f286cb0d76030403986bf070e0b841a892e70c7e2f2c49189e30efa14d404f8e0710e214547ad8677157613240848345083212843ee878e870f2b4c76985152746439a060c0c1070e01cc42d859f05ea42ec04583ad228250ac7a0820f001a2b34470400d86a20ad485a830d001a05cc1e6930691c3216c060807317260e1c04590bb05ea167c35f86e70f160eb43ab870d22823d04114902111da169c4708ca091db333c648936491c3169c7028b3490b70304039885b0d76)))) (q (q (ReplayFast.packedGroup 6 0x96c09488b30a7a0ac41db86cb0d823b6c48a820f10c2217c2198a6f182640ac4f2880b0f0a06846048351270e4552128c0c1018e2284477825085631bec12a83070e4246c2107cedb10ce1c3443088390d9640dc33684d11d360a5a063c1ad076e030410782b107220eb412d80c721a644ec15e92750cca1ec43e0888705cb09dc3679092857b19b436093c724f226546dd9162818f096c3658edb21c640dc430886710be09dc41c870d205635bc25e82e509a20a5c7fc80c7057912f60608a6f097a19943e0439184a243f45e1851b07220f8c54c8af48a371b2c56188ed16d246cc5b542518d9603043608edb04a2438c43386650b7a1ec412d83e315f50ac610780c1035a1b2c37d851b05620eb412d855f0bee3b8c428866d1072094c8068e8f123917de56c8a6e8abf2cdc56842b1818206b428d820f0562167c47288e085631aec15885bc8a37095437d866506a241048198d5f0aa60c1c39042b19db62b0c4868ad6841f03040d686c10cc212ac107873f05620eb418590d324ea207c441851b0baa172c35a87bc8a374ac4849430b8e7e19843658edb21c621a4769881d0a361ef2158c0c1035a1cfc3608251189e43f45e1854315863b7c40f85d511064ac484742518d963b6c871886115862b5c79f8b4e841f198482087030d521ef20d6c0c104a219940d683ad041e0ac412d855f11de0c2a2afc0c10cca1b2c360830b21a644ec3e087b10cda09dc443878b0de63b942fa877c86171b2c76d90e310ce1ec43ca42b1818209440d683ad041e15040608251035a0eb410783510cca0ac4185913b0f8209dc5659092861712ac36588d921c60f9c3be8a4b0816193c11485f706150ac65f090d311b5083e36586fb1d0a21ac8398a4b14de293c8b0825a835b0944060820f056206b43ec83918182199436586c10d761e2c87e87b111d506b606082b10956150410781ac8563083c47342518182157c474825105620e443ecc8ef0d750e461d6825b0d82447442d866d05ca512c5a842b1818212ac15880c109560eb42af86c10d761b9c40f87b721a60e4418c909287230e445ec87d9240509460608251255a23be2cf89f084a309442af86bb035a43f424d88ed23222dc2476c6cb05ca23ae62e91b3189109462af80c109560ac40d6c6bb0b3e299c62782512406022c30681ac91d3157c06088e78d76167c47289f111c123962f192c691c32b6448e48dd94da096a46dc3eb11b3425460f887e85634014158859f25f122864f885bb0a81227616a8b2090a7112c42945c58a4e112c72d85bb1ad62f3430985c52292136a381c665233e410435686a90e0521ae33290410d5208d2158c53d09560ac44ea843300624244314485b8abe2b5c56e90b715c1214e37d90331ad51f06045835121551e16569881e8e7f12ac05486310d6a03b2381c2cd1b9e29647ee8720841f2bb410745bd95fa2f3a2a0c4ab0cc214f4160844b1cee3d9411090268a371ad43118625129203b42268376879b1b2c8719421063229aa192c5d7117d030619283cd01820eb40398277186e2bbc1f18c3d1e6a508418c8c3a864b0f3406083ad187a0eb41cc8e8516ce2b0c577807304ee1b2c74988471106146c19286a1153d146e342873f0a1a17543498a630ded0c961d6807304ee1afc1928730879b03045e0807304ee2fac7ca882320561b3c5f740c1818201cc13b83cd0a360f8c1d693c7153e185c634451b80e603041e6825b0a8216f413b916f104a211c411902b105e146c6078e99184116f6365807304ee40dc2d9c70321251506039827722de4f1c41286cb0df63b8c2d9451ba61e3f6c79943cd818201cc13b86bf079a0f8c1d68f3520962a7c3ac859f086610e4350861720de0e0c0a38569188d0f3606085410b7a0f941e690e70a8216f41f283cd0f0a01cc141828506a236a4469851b14ad0f363c2807304ee3e54414882510ce3b6c3e0807304ee3e5441488671db6167c411902b0d960a141418351197e36a4429851b0799214e5e386cf18251f06939831916c11e1603982770e061d4660785eb17f11c0e7ca8823105240ac4338edb17862f4c367d0e922e916f62a0807304ee3cd48258a9f0b3e10cc30b89e5212515062a085bd00e6439c33186fb04aa0d446af9305082640a44c587848b7b150437d807304ee2c1c2d9c5b31d0a29ba2d9c3e516c1150603982771e6a412c54f859f086610e430b8bf91d2a15a42b0805b0a82443c0b2445584a61cfc2de808b23d1030603980c1075a239450d84550b662b0c324c2850c870a0c469851a8b6703041d6807304ee2a7c30b8af888ab0eb450d807304ee2bc421c85eb20962bd47428ac2818301cc13b8a190b66030446e8ae115ca3e54414882510ce3b6c18c8ae881831b2c0398add0182115444f8ae115be167c129808b1dfa171e86792928b672b94039827723a112fe14d93e288ab1b3c87043e986ea2a7a1c8d0df17e90e1e29d891f19a615821bcc4390ab50c96577814d18690c664418847064a4d92135c5d526d9083e5df83df15ad066650e8a4a823b0eb452f40c3a6e2294a060cadd0bd62b6a039c0c3023a01cc0cc8be907c62c52039c0730186085c56680c10b4a09ac18c83e3041e491218cc20f180509ae2e38a54842f2cd41f18c0c8333030c08e8acd06a20b8406080731db6219c42f870d2056) (q (ReplayFast.packedGroup 6 0x167c1d692b31465060e0218019018e030c5378129030608169c28a57149a4dbc3378515086604ea0c1c3ad14660f841e6412994de030c06081d31db6219c434870d103a04a496f8a4c82530eb41cc88a9114a3f62063c0c3018e0e642f58920818f030c49085eb149900660608ef10182010c1a580c1048a010c88582050032167c438808b1dfa433c0d7814702ba060c8c78e8108160f9c15e8bc317a62d5409482d707ba2214063883323c2072c1cf8267006d0b5e8ba9092857b1b041d6858b07c209e40cec75926a62a7a00cc2050182442c1228019033a102c1a791a8833b010c0ce82050182442c12283f907f647848d381cb038a057401b8a1105aa49fa00cc043033a0814060910b003244bc0ae91e107210066021819d040a0304885824507f6469c0e5815d0031067676d819d10c108160608043221609140ca819d10c2220c76d8871040a102c1a78355057908161f3889d20cd06761f483ad0409010e0608043033a1bec8b589810a9e1a248ca83e70b3e29bc91f88dc85a33f5c7fb419d833a2284021419d833a29bc02180c1032a237430c80cf0b3e0b0407c8a751cba4e140a38462833b010c9b480c080870304021854f0b3e34fc1a1898107ce0674537858d1db5067656c80438182010c12282490476067416b818d00d906b676d88670e1a20d443088250d96185c7ca926326ca4afc33786390c6e43d4888872a833b0304021824514de1cb446e80cf9db62cdc336886110ce1bac3868c7c808706b40678433008629bc3968edb10c2209431486151db6219c38688d9033e0f9c33484ee80870304021819d038b071c0ab81f4833b010c0ce840b07f203048858525035a033c0388661088a00dc16a833a833b0304885834f10d6010c0608525035a033c0ab8071033a21c4222854705aa45fa0cec043035a0304292815700e2157c06793d7088a0e42021c0c1035a033c28d80430a4a022c435815700e20674043819f0612099416882b50842122c7da81c5253106b60678433035a23743968776835b03040ca8043035a102c1a187790d9621c495b41ad8182065406782fb063e123443580c1032a03d424384330852100426e889d0936267412d83ad0359123610f822703ee133c2e744018866100419e808b056a09dc8ee4429899e07c4882431f880a3eec81e822726ed0bee37584d7097a216a067c2fb019e1b2c39686e510ce1c34537831f08160d0c349850d20c90c7e06782fb07ce1cb446c40cf81820bec33094110a4a033c21481f5038e01c42af831f256910a606780c10a4a0bec330941102ae01c42af831f091a0e4425484df03e20f4c2148686891b0304a0883f907f603dc057924c863f198425284ff09b1033e060886b0182149417d86612822055c038831f0816103c33093df2822146c24680ce863f030429282fb0cc25044060815700e203d426842fb818206542de81fb013e236c53788dd0cda0bec76d85f7247d0bee776831f22760ae417d48db818216f4435cefd225d16f62de8a6f0e5a1b2c76d885f205623744ff866d0bef0f9c2fb477987ea48bc74045bd828e1de404585b927fa03040ca85bd08160f9c200833d10d61b8c04582b504ee227446d91f51045236e7ca916f238922760608195113a45942d380d319fe04a462e489da1fe4472435c0c1032a022c15a86cb1db609dc430903704b60b7c5be45bd832a010c2dc808b069e3a0453485bc8ef3051c06081950d961de443886e510c221ac32783e7113a0eb416f8b6b16ca46cc5b4489d8182065412d923f223921ae4388147068621aa438cc4f075a2fca435c86b01811de6060819501161b2c94c859f0dca218442f8825205621c420583e708020cf415a8277206e3e543bc915519f921c61a1886ba072310242dd0c1081d214633091fa88e30224238484b89ae4d32405c35125851f6609a93fa88af042c22b478f849208ec1a88fdf058e03dc252852100f51cb653383ad22751c0e245849124b11b3e4568fde8bef2184412921f0866219c3868839201a1a34347849b0a1a0d0c26c86eb082116f623684988abf474c7fa82d5006d14960ae93ca8a3712ac33080af0a52137227bc4ab22ad11c6057835524450636255819f287a072c854818c85af1ad433084ab1dbe3d940f793d5242a1374238873480db1984255819f010e0b5c1828e4700420efc03685cf246e4802268c66123e512367da819e819f1984255819f1dbe108404381c50b9e45444eb80cf2402123426c41c5895607142e744bd843e07da250d1f90e410bce1f382f2868b1b04412800b14f629d46d29262863f29cc53b42058d82002c61541098fca4ccc45f8d7d10e2062c703893909ee0812005c3db103d000645f8e0710e235f474c818b0bb6042418f8345213e1e3c000800b0fba03fc2508aba889321a440e88670e1a21843f28d7d1fb10fa65aa88f72842031c5aa928111ee0bb45ea4391913a35ea179c1cb0892058c5ce8f8085cb21a440e88670e1a21843f29127117e21c42ea82f325c639da06ecc0117ea03745f342bd811616e477e81af030603dc236872d005e13e402e8498856312ac80241e78452027c0f3425187d23d520d6cc490b4e3172094c6c1103e220c41883ad02520d0c172839e8253149442540c797b2169c5ea40c18182031c47780c7018206b44508251075a) (ReplayFast.packedGroup 6 0x20c442388830c721a3c9589175064e04f20a4c1770cde1b0428a831922c620941bd91868213022c2dc929c81bb003400d82e102920d4469f86cb028a3b6c430882501ba314482e82770086460a06ec1451db621a440e885f2056219c38688610fee20940c18bd301ba04240cc8bea830705140bdc6bb06f60df47ca818315210526006801b01160d4469f92951016273c12286eb02921c0c6288fdf08e23f1429290cf0506026c4b79231209905261f3814917e62f4c95f875117d505261fb83e702921b2c372885f2056218441286c121c6002c1bd8c7322aa32020a4c3f701160e142cf8c79035e0f6c83f82b504ee0632091c831110615ba006c01b02f60524006821b0ad6048c13f421b86a2199412a86fb0b6a086a13fd13b1db61aec430885f107240ac13f879518420d9c49e8fd304b509fe76d885f2056219c38681ad05c2130c4a78ae51ff20dd213acbfd035a2fe2091c3510cca0ce42cf812304aa1bec10dc5271abe104c305821b07fa17a413a41238d8228940bb904507c6207c1558319151900362c7800d054a048a006c261282e06141a88d5101161b7c00682b5012e02dc407829b1125052600d817b029209fc37d8d5f07ee0f9c3608337073e292c35d439f8d82006c0a4817b04fe1bec6af83e707ee0cdc19cc6cb06710cde365895b1c26294450e91b884ff0d4433286cb028a1b94434881d10be40ac43088390fee1aec12f839f03c209dc18782b714b64e2c12d893d03321df212fc37b066d05260bd8ad906a2354404586cb0cca12dc00d82e10d820e140a486e510c2219c43488250fee20d440e8339075e1e9c3d287cb0ece1f3c1cf827701620c3c15a87250512138c87181e10c2e498c31d804d0882036413f853304be21520f0cc0f180a2fe457285d703c23e421cfc6e510c220947ca9421206e2b941bac3df04b624f45ee43398dca218419b837b21c50cde3fb88251f2a18aca10869f07c60df42ac8b22829305ec56c8665096e006c58f8ce317e60f8c1a886c10eb21e2c3e3885920de209c3d887ad0eaa031c49e8c79084e052413b837f216a0c3c04f82b703d6477c8b941498c5e3e54315839d0c3618742aa804b029226dc3e442ab8d9a185c1f18b91153e0dd419b427582ea203c26e4199a76e06b20bdc01b05c201cc1418285054a05ec36f81231116066412a86fb1abe0ff41ff826301324fc2131c5b501ee26a42f4846d05564b040f9c6b9161d06660cc807304ee3cd4a108177208a44ec18c833882f705ec74286fb1abe0f9c1fb8263143a11e20bdc6cb00e609dc0f98145195a3cd449e817a83e71b2c0398277070a06340bd893d195a2c7c1f18bf282f71e540bd840716060df40c1418d9e6a2fcc29a8a9f2096185c21c8cc5201232ea0bdc77d163e16943bf41238dbe505c78b929281f31c0c4f8401b82f6018407c8ed106a209d423f848b092e12442d8801b056a0f3414d835111a62e640ad803702460634209840b0dd60fdc968418d83e607b498387c282470d44331807113c65054187843103e612bc4f5896f0815006e6c082a505060d440c688d31732233c1fe83ff07ee006c2ee8431232612b495d81f1024509d607c817b06a2018413a86df26de14ec174848f08ea111c0ad85930b3208941cf800d056a07cc83f439f85061e4c4d1904d0132481213ac17b06a23b440308275073e0d141e6c09b10d90e7e14d83911c1a0ad213ac0f902f601841418d810689020e35886af0ac209d421982b725ad018605982850106113c0b18060872300c41b4829b27710d1680c88f282f703e41a883910cca0b04225941110f627c429e88a1242e125c248817b09c2440405b92cf068a0e66187905505690e4607c807305060a1415288b3217a0dac1a286df28190d1629e9217119e04d48cc40f98b760d142a78e8506a21bec07c92a5031210341f3846e81f316ec160844b211a03e40a98c310fad0d162dd84870a4e35ac35886b50d72153c7428cd900e641c495287c328890c7e00f81c902ae4e7217dc15f11f90bb605c8fc50fb207da057c66109ba195c3b580af06090b5e132828685a3453c32b4205895200da0c6c283050a3ac43c9412989ee1ad40c640c7997a331a03bd2b900ed010e05c866106a242d47ef82c7004a112ca1188af095241a2012c0b90cc242d43c78ffc8033030400c904f00320b440618351004a031c5378129040a0eb445585a501820eb45328bd7068a0c6487d402580320b441a880c101723f7c628809b04ca09dc142804305ae167c0128c2685af1b2c372903710c22374412862f08664852021c2d101820064365835118a209dc7ef809b0e5a010c81b878f11b90b46060824505ae057c78982d122450b5e16b80190182091417083511016102c37583e705da1b2c17d87c104ee16ca17dcbd30182074c76d9095257e218443388690cea1f94386881d17d6227c0008bf485db0304122801905ae0d4420583e710161bac1d682ed21fa1f0413b89d1211d0bb61d682ed0d96312c44f8c3c85db0eb417d831f05da310a18fc0c103a617ac365896b0613112437242fb875a30d40c1837d0d750b5e00c80c1057b091402141838d963b6c8718ef510c20dec34f8eb2808702e40fb83510d9e161200cc0c10306153c2dd80430032060c15e8a4d0182153c2cf86cb113e293a15ec0c10a9e))) (q (ReplayFast.packedGroup 6 0x9461f083db1701066666b8bff05ba2e6a0a5c035030a0034185814b182a339468085330db209420a5c00d070a0ecc3d3814b01160034360819906a200341c283b30f521d7c36083370d821d643fc87c71026185c54f827706fe0ad47c8828919e619bc8948638866f33bc91291b50a66043c9768f192136042c101822e861700343608cd719ba33047d38cca830b16e40c2414b801a052a16ec27923a1052e3608759104e052c60a8baf131a34020a5c6c1029606666148c0b1f4e308a0a5c6c10eb21fe4182819905ba10dc21e86c10eb2209c0a8862b1f2a052c30e84c314061c02182ccd719ba33045ff8ccb1736185c9db8279224a18aa172c2450a490b7e7c1876c85bb1b0415392250c2e484a155c66f22c5094630b8250833309e41bf8198854314cc9978986853b4494931427f8bae4db213acc1513ea2ffa11fc1790a2a42c20c0c6c10f161d6441487f924c60602107c6c11ff62644858817883333e445d2418199ae155c61140358d1200d20b0c181047d020e71e8ebb1f323ea44a98fae806b0a74768803510f6020c2df8f7d08a60b247e4408384fe24f454a403590f63b4401a800d08be16fc7be845303320da414d8fc9264247340d88082806b3b4414e816102b209d401a419f833e0ad201ac5bf1efa083c01a929a853b16fc47e427584ea1ca4235803684ff05640b087750f262fec44741e18506223a0cfc27702a1021e76f819f010e3d947f7822106090546360878b10523e540a88c22833341f4069c43301031b0404091591771033e29e919281031b0467091591845003604080d31146003404080d311360264983891103c2033c35d40d381a60034040801d005a0a1c8b5813c81a7020400e802b03c206644d580d3021226aa0ccc081001a06620f0c8b30101066604c930712221aea069c16b282d033e360878b105209e467081511f2a1554548408181a6066404080cf0b3e09ec528800d0a9e285c0f0427b8a9e1bec36f85e327e2150c748860f26ea3d1c3068ec9053a222a0f0c6c10f1620a48e382791f2a384a0ccc199010200345bd4199819e052637d8d3f130216241a783ff01ee1794471895881a70204067800d01a6167c2a786fb0b8a05242cf807321860a1c018839102ca3e120bbc54f0a7a23f47f0827a81a7033c040800d20a2052495686c70df60d9c82083f71582405c0b991a5054201ca067c0cf01020034069913b1dda0f8413c81510d2a05da069c081001a2dec0f0800d059e1aec0698edb10be40ac00682ab03310786040800d059e4acc51a86ba83332d840cc8b5c819f14f4067859f1fc223f4040800d03c209ee3298031050e27c403941e1819e167c4f2843311fa020400682cf11de403c0f08e5d04c228c451a887514850786067859f11fa27942198081001a403c670938504c2096c90f8825108e294c20c8a4c819f020400682dd019e4ab44508ac0819f0b7416082dd010200340678edb10be40ac51e8a3b148a4edc52040cf9db6218441c86cb059e12dc29e854d04fe15040f0825b206e033c13d8be1057213c216ec081001a0b7403982770e864d0436482870062059445a8f8085bb020400682cf1db6218441286bb01a60b749b785b1088e3e741c342dd9db621a440e82dd146a2d5c5a985d7117e2d8216ec3e105ca4a02130c15b02c61b7c167853d0d8e463c43780711d0212cc90187b903da3cda12fc5f108d2476a0c6d02d191904f656c80728103020409e868904a61bec0c6859f0c1e24942f285e71d02246c1fe852b11f6067603985c7207d063609e800d01021bec1299357255904f6040800d033a04f42cf8385030a2e3c58f8bf307ca09e40c6929119c2031c2198232830b1b7c0c28261124e42142f685ef01ed04f60ce8081001a04f418b92ac827b3b6c434881d10be40ac4308839104a218c00692ad06ce04f47ca8fd304ee01cc35d830b121d0676040800d04be06742cf820f1f9206c443d8072841f23f40ac853d1fc2279473290051fce0a6c6b3419d9db6218441c800d04be02040ce92ad1f920adc0d880731142096c95393d283634d0416b419d8a7a3b6c42f902b10c20034360827f255a0edc7e48785041e067445082d500e64d04143419d976e2eac9db8ba282a31b040ce40819de23b44122800d02a2167c0d8818504ea098494e81ab210a02040ab802f006d06c62cf82450d822e3c5f9808b07c209e40d88147033905460848ed10d763b6c42f87ff10c21b2c0e9800d070a0b3c06982ab16ee3e3c21e82dd075e2d5c3d38ef70bae42cc4a8815085bb0f6c1be8ef716f10aae35d80d31db6217c8158861224e4acc47b819917b90526382917b02ca00c4143814884ff209416f934324a909d61b484be84bf0b0478986df0e8601ca119c6610956419429083bf0d6a3d9476f82210e6907863728861104a245492a825a835b4a9c12d4183857208cc16e417b8cb61974282801082930b0403941438136025c188413d8fee1b043ac825f03c10186030834481bb03dc7008b3880f3142424c401ba46200da006c2e10036003406e856b0dbe0d4469f8109027a31447ef905d05060a14152804311164efc985807922661e4c24384a70a8904f609e8edb10c2050c5e982751f1e06b496e4143904a05ea09ec6e3028644ec0bb90450cde185c0a488b7151a22ec21c83810772) (q (ReplayFast.packedGroup 6 0x1b400680870d82207c4418759104e01dc1a880350056117c0aa8181030e0b3c08b41878866051c55c81e11fbe02e4628942304ca07e4142914c82ab2ae40ed8eaf1f29045e360875920de207c423888302aa060421c815104ee31448c5928b144626944d0811718e905563608bff137e270c66e8c7b19ae045e15592b10d1e061c84b4077810e01b401a802b001a0654360881f11061d64419882708be01dc55c86d3212e3e5408b920c80ef0664360875920de21643fe80771f221b0440f88830eb220cc0a880812232411c31386d30c6e425c7ad920d01b2444487a40b597fe31ec7418b9a810f0034015803500da021c0b386c10cfe202422f8759103e0544413888303b6060478a847f092e462c02691630b863c2c708856b0529021e01a802b00da003404386c1103e220c3c586651012059c33f845f016a3c5455f8ab92562458c42785f51a0902d6404866506a2167c0c0843302a209dc24b8491061e067c481910120a9021e03680350056003440481670d8219fc22f8759103e209c4198883010e3c5455f8ab91dda3e548ba86170da618e413c8edc810f0034015845f10121b042cf85c30dbe4c840cc85710a861a6c135859c80db01b436f80350056003436080870a860fd48c78e81070e1bac3748269016a1d6440f88271106076c0c0928b14463e5413b837f172e055205ac2cf004a3d9432880b5228d07865958a2283b71b0455f8ab924c64ac491a85f5055505563608759104e054488c904724c6076c91a411786fe3b72043c06d006a00ac006808707ce1b0440f8883157e2ae48f19096810f045c1a8840b20a6095c4048086822f150c36f815506ce0fdc7e4930705a60e9c0e6918f01ee3a047a58117023e103437492210caa172c2c3859101a612620aac8090a861b7c0f084ab1dbe04444ea92e902a90786360875920de01dc0a89119208e076e11f82aa82233d9476f860d044224cc1d340879abe1ba4331815104ee278c08890431d921acc7ba406d806a01b404386c10056003440f88830eb2209c0a2818123164a2c5118f9506fe09e49d9840b03b60d445d24087805600d40068145046610cc0c0406d805600d40f0800d0a3e092411d82cf0f1e01b405a86b5010d0786006802b006a20240a28a97130e2a820edc14508160d444c3830482b74c0c7ca413f876643ac82c4035801a1b0401a813f1f920adc22f881f132a220c6828d130eda2e446d28cf0827f00d4015800d027e056c015800d08be14f45009443093635cc55e415b88a61b0422f881f0b62220c555876d154104fe015813f058228040ed815a827f00d4006802b04f6117c360881f11061b1c1e48391027e1b7c2d8936f068a111c1b4829b1ac20e944ae83e7234504fe1c8813e83930c4418a8265254504fe0ed80cf08be1b0409f83e7225244da09fc53d0746501c14d8037242e111c1a3840b191e3a0201ac8a1006901de60a8baf04f227a201ac077005607241ff803507fe076c1d1813f055227aa09fc13f1a050726015807703920fdc0f086df0d821d6441385b10a1d07260158077001a00d436081e106ce4c1c6e781cf036624640e492170ca6501c0a3859f10b21d5412f84b11d02102c114815103ca411c1078b3a84bf0b4473b41e1819e05b490b41c98dd605cc20790531d0101de0158076836316c4767834482c70da40f0408982c62e742b3407784be0ffc1fe853d0d8e1b0440f888300ee1b7c8c7842104d23c3c2c486eb01122e5c60c934103923a32044c26105d101de1ff83fd059e033c1c881c900e20ab4044866306760b2c03b84891d1902261c883ff019e072403883fd036212c425980f7006e0a6c04441b187fe033c73b82d10dd6104c0f692168113162404486eb03610ab61ff83e70a7a1b1c1a884031d0212c473b85d50912197c15686c90ded097e29e825f08a2021a12fc25f04f74a541a8900e84bf00d40ed80cf0746501c1c881c904bd09c62da827a83bf00ac82886fb22ba44241fb8d5f1251056e22582c10a7a0b3c0ad829b07460ff41ff8a6923264aec0f8847118ed021e330838103be021a05ac44d016a4852134c369053609a4138887c84bf0a6c01b8077088e097a0d8c33b03620ad21c8c1630b2d0e1e2c4840d07fa10820c4c5af0a9e06221c0c66110a2077e7b281c90c95076e48c929f019d056e7c0853d08a2056c01b84a7246239dc2e8931910961cd426d4187873a0fb41f78279138d05ae1ca926282971b047d340358b6214ec9b78fe1088e39240c3886e8057003401a802b1a3e24441a881430dd64b0c4f38998805700d404e8097005600740168099001a4c1c0a5916b1d0a094c48592ff050e05ac0ed414b806a0264983800d1412259c04e802b003a052c084941702d73fc40b5414b93b61b6430b86c1116627148e182a0806b052c7b380350296094c77881de8673179497e890685131b04825875906fe209c3fc90c4829700d4006814b030a0a241fb8fc9056e0ce41a8893d139e05cc22f8375182a302c12d89c10ed90dd61bd83e314fe2d2a19cc00d251e0c1419c8373859e2baa19cc3e106fa2ee45d78ba5177a0cde33787f48513022c006825105120d4419b8289182a09d46058be3021e4c5c4f3433786f60f6c1b98c8718fe14cc461430b93ce2f8c1f18b1085132ffc1ed8c7a84a309445b183dd17c5) (ReplayFast.packedGroup 6 0x10c00186bf15622a8c3658025150614540008aaf0cda3a648b188471092211441c886320561b942cf901d14aa00341ed8aad1fa629e2000c00315460094541814905c2058c49e80d51036074c000859f00c24072000c5150d961b9482f886110ce21a42ec800081ab063c55640018fca1c3440e8000804b000c0a486cb06a22a8c00d8025155e19b41608a8f203a46cc372927b10c2219c2ea88390e1a0354586914481ab000c80e8a8f24523bd440d869f274a3f22012c14900360354160802481ab000c3658aa305822a3c914901d1dea3b6c298886110d21fdc40e8e9d0ab9010e00d818502a9006e02181491d0a006c00183850222035467c8ce913ee32a468889df199e1b2c3728533137a4d8443f886120be2064280832b09d61fdc28b8425025e43da06ac1110036010c0a4800301aa33ac66f8c9b19ce0bd481240d58006043c6068cfb19860bd406a410f800648ac045815106a2043a0a8c2f50b423342087c5d7000605444e783e71b32043c6484151800605dc0a8816f199904460218ed10036010c0a480030c9201cc688819919f5006e02181491d0a0524021801b022105de6c181508223010c0a4887b0006022c0888ce918362cfc6888ccf029a3bda088c003022233ac65c8c03165a0bd41f1926e8223000c08882f502a1044636a800302a21b9443087f7022205dc0b78c0d1be22cd20b7c533033e175c0b74177998645949b041118cca24f411a88d90d6a1abc088415199f630745a08cd11a16053419b401b8172199412282e5216a3f1414181570035010e021814900061bec1a88d5f1a7e0fdc0bb86fb19b24422021c1510292000c1a880431546060441e8ab28303000c55881810452102c1f38199111a2a6a0ccd2e5195633ac68585150bae4d9a0c0cab103022a6c76d85d710d21bfc54141819956342c337806e80870d4433280b9008631440e482a5119e0e8c48c81f882a305440018ab300062ac441e8a9b1db621a440e86bb042e0c945414151800605440bbd2291566000c54d8ef7151d05460a486650006112c9728ab3156220f454d8edb10be40ac2a08aad276e066467b414982a205240c0868904a63bc456c85c1011606720a4c151029205441388003159a06040bb8a8f24523c840d24177830205442dd8176834b261c54d418182a209c40a8815504a63bc42e0808b0d1206920a8c18100062a8c0c28181000605446068aa3174e0f8467c800319ea19bc66f86cd01161afc35d936d103e167c17a81230baa0bec4f2861f12da113c223929b19ed067e36585d71dee494c40c418f8d7e063a0ccc6e510ce1c346b6418f8d76207c18c418182a206040c28003147e295436586bf07c22ac455691b3151e0b0454181878a2a0aaa0c0c151000606040c783e1030d063e60d8c031b06305a0c3d2110d7e438c40f900919d20c64673418197662e7c6c18bb082a3000c67d8151000630720a8c151000634440018bb507c21b1468592e50cde05542dc936d068244da0aac0031565054600192d3183a34440018bb507c2000c6758fa71a1504461f381108277187c8a141178cda3a6434789a7068619940a140eb9696053466d40dd99ae05345a340d3828e220205ad28f269d02ce5cd814d15a9021e18080eb135900ae21c8288801b1ae41b4836b1fc2158c1a281648007003401588d7000502061a88da880e3188c0e380710f2602cc0c740359f2a19bc4e88f4310462094193902b108e4ac4346868f0bb6271a001c035001a000c37d808106a2357c69f83f706150206947825107ee26049a78aea800700340408351010e000c60a825b01a60f9c61480b501ba199428a8bf081a700341a88173016b30a43368c23285a034c418888308b23b748ba4003806a0204043800d06f60f6c00183e707ee02d2001c3e306fa0f6c1bd835105c200ac006840b022e0d9c7e49307056e085422f867f06ea071c0f681ef0fa63c047828ef900060c7415180ff22ee384208bc35102e6320c6458c89190e034e33686d323fe3b948bc8f090bae14544644087810200d4015800d127a0c2c0438c151852034c1f3804317e2145406ecc290b52308a069c00d070a021c1d887a50f9e00d46148c1501020d4449e830b0056102c114804318462fc430b86d30cde1454037818b0276418439381a8810f0034040893d006a0f6c6458c8306f60c2c0158043190e31d47ca866f1179020601a800d251e09441b9800d07c20b3c56a406d8df6442201ac035029200d4015800d00da02044048cd903bd0206006802b006a01b437d83510482095406e84e31abe0fdc87c822907ce17cc3608385010221643ac881f0f8e1d5483788830f5a034c043825b18520ec457589ff0cda1e940f281b50daa203437c40d399163224588869703ca126c0d98906810f0d441ce917304ee0adc186809f03d62d348ba8b46810329740408277010e02d664589d1190d021e36088988103198c1a886c113c60c3c04f82b701023b5c58840818d82084a03bc66300ee0e7413b8315061e027c15b81eb0e9e45ca03bc7990f421eb43aa917303d60adc04f919a80db0034015803500da20240a380d3179901b601a86fb00da0fdc206827100560d9c154901680db003401a807700561b043ac906f016a09c452e815104f23b9c0364077806a00342dd8d3d010101b64c38ba4806b))))) (q (q (q (ReplayFast.packedGroup 6 0x39b42fd85ad003209cc8a040978eb6141c2858e7103a650ec70f8201036a204471881cb065603d472f4015821613940458005048a074c1a88355069e3a040fe822704420894117840f035e08e43ae86eb0812435c3ee80bf096e1364239849d1c6200540de4075803e00140e980752216022c7398e690216141c74081fd044208941178e33036a388203ac097003e00140e9808b0b7239cc73a8fb50bf639e406480750ebd025e000808b012e08940414097803e00140e9910b011639cc710810b040208bc3af80751cf2142c7408221036a38ca03ad1bd0552394a00fc0050196007c03a8355069e000488586f10107134c068401f819601d4002824503a60d441aa81a702ba007c066810301f6041c0ef8fb91d86025c0f880bf1d023dc425b85070a163edc7df841b01061f4486b87dd0376127c1db863f0c824f847d24083837e0aa47cf401f848a01d40d781a7019600140e98355232e1c4438e801f0106031404c81f11d021c1c09f8507014e3ee4760841f09163ec2053c12b00764004053821d09163eca095cebf22060aa475c40c5a20e020c00f91970e1e47dc12280cb000a074c1aa80971d021c1c2718507018a3dbc7948207025503161a88075048a069c0ae8355017e12dc20283e7232e1c643f9870f0f8a47dc39b87cf226a074c1a78343018a05dc20d92770b56054424f857b0aee267c7b98d890c3e05bc82c917d03760aec19a832c82ef3db48be82a91f35054625b841b24ee127c31f866b0c8214747d287ed02a103167958f271e5a147420d92770cd6127a041c01f232e1c543b087110e3a1c3c3e2824500ea06bc0d3815d019600140e9835106aa08bc3a681ff018a3c748858e810e0e141c0418f1b02af02fc25b8746818b465c38a876103a61d3400f87110e3a091403a81af034e032c0028355013207c474087070a0e020c7ae8ea9083e122c7a9408381063ab4753910305523a82041c03b014e122c752401fa32e1c543b087110e3a01d412281a7019600140e98355069e26044d885070a16007c10481f101061d341018ea31e9a40047a74083810608347948f2b20023a7a041c0750552020a00fc34f01960d544c082451362142c28384e3232e1c543b087110e3a1c3c3e287cf00ea069c032800503a608bc00f81f1027e03147d58fa91f5a3aec408841b24ee12ec33d849e827f3ef4762803b1ffe3efa062c065065611744088ec0803f074c1a780cb06aa260412289b10a16141c03a81af0b3e00142ea80c50552007a065c075000a09141a88355069e03cc1138221044a103c0d782390dd6102405f848b09b1031606280cb020605dc08381df07263dc47db813f11ea124a062d1970e1e1c5489a87370ec208bc062832724e23ca40b78f26818b3c948be8f6a800b09140e9835106aa0d3c04e85031d0207f41138221044a2604207840903ea0a4c05f8005099a055c0e38075035e0aa42dc847f1f6a08cc2538151006e09640ed81e1003e0c848fe810302ee041c0628f70803f007c08181071f3d007e03291970e2a44d43b0822f1f323e7c7b4801f1f4107860ef91970e2a1d840f0822f1e4507861908681122e0e2c319889083bf040c0838f2a83b7076c08391970e1e1c5486c876103be42947cc8f691e4610ac7cb41db83b63c7c7a78f3923ce3d120edc1db03be3e7c7bc81b50e99077e190829083b71dc486c87610e1e1d3403e80411f65071e04581c683b331c400c8c64838f074c122809d0a063a040fe8227044208944c0840f0812133415481c703b2076c70d8e191c2a43d486490a483b7076c7148e2f1c5a42941ec875e83b706d48528e3d1cb238ea0ecce551cc6388c72c8e34838f091404e85031d02089411382211302103c20484cd0552071c1578e4e838f074c1578e4b1c8a385c71584571c7106d63ae90d7025704ac0de40859d0202120d4c0b316c5069612480f6816b02d49478aea833f15fc1c69154833b19bc36b902b102645d41c5920c83331c840e58c1883132c7c91c418586622dd20c0cca7192d05de08381031f5905be035809509da445a0b1c31b24d905460ca82da8293000400c413d8e420f4a06acc71027a2bfc06a84ab0cc2410496686a90bca0efa09ecc71027a035663080d502923b7c0a885d50866319c6368155853a4ac20a8cedf0baa419428693b118d9052629e8543189a315c2eb85a10eda0b7c4448433103a3b1c832413d83a6052435a813d1dbd052633082350f7904f6255866105a21aa482040a99e621adc05440af8cc212ac27b943d21521aac35a8609015d04be36283e30f150446335884e809714cc36985d70b421db416f8dd11106221444487f7100620747c8857d0bfe012c300845b0885043e13c8bd081ab19bc63640778a4e4332030ca47057229f2021c5e317d900b61e58370804b024c868401f8122076200ed45b148d000e018801f050d000601280431d0a00048b5801d005a000c4fe82870279010e0008099260e000c4a6898f07b6000400189fd13c227cc36688b3236626d2012c0031182000200dc901157d00362019075205100060a48001209e006c00081490df60d441208255081a0ff4006802500e60a0c1428262804b052410d801a801b006c00081491d0a062440483510df610341fb830b082608a41f38003183a2d04642807704363d42000c01b030a) (q (ReplayFast.packedGroup 6 0x2fe33680be82bb1eb49544157915a0c42061c00101862aaa0a9c001003224aa085c6d50bae14cc2d086c325da261c9fa885926da44ac101810b100a13ac19581270afd007e00f8ab282a30b141fc83d4827f052460d405580aa04d40f88164818f031c928412b9996000462183ad17e903ee61483db19150386032909d24f903360328103213a033206ec8730c0a1e32066c04124f903166a480fb0371025e5f9827480ef093405c866515b201dc1768152810f186405c88970a1a021a041c35b04f245bc15c87e110460d0c3d683c1081901d6094819480e3475461440479846020c64380971a2a01c403a8b47008e143406280cb0bfa211c22f868c818b025c0418c8700e201d406980470a1a308c5a383e30d8a2ae41a88e850816340411490791ff61b9c2ea91b50b3e1d5c50384cb0366119466b40478106321c04b8047058a0374504807100ea03140698b47000231b461186c5019a0f8c55c87c72056102c327824f01ee117c36b86f3245e46d2023c0dd1846031404b866500e2020c64383d50622011c20540dd86a2025a069cdcf059a5094318853f07aa14142cd8606818b0314066c07112ee2ae2062c0970106321c03880750196344c68a8caf18462d1c1f186c51a0214543c58837019a08a4062907907a60f542ea86b9056e233478140cd80ea34546578c230d8a2d1c1f187c720561e2c3868d010a2a025c0418c8700e2032c68982e1000231b450184c308be19fc36b89ff1eb61a447df83f107e608b484f40cb8cc60b34a1286310a0a0326070859b205103160d9807518462d1c1f18caf1a2a1b1468088590eaa08a44c8846503ca167c66b814711f901d60388083190e025c03a82c5069a0f5406281ef165d0316038809700ea0d34205407580e234540418c87012e031433f807501be03cc0e1823b130234047448caf0a5e1454064407580e2260403a40c9812e020c643807103860f5416680010e7a0f4c35c8c6d08be3fac80d83931ec6089477d40c58cc6373c16686b7067501d60388083190e025c504931503961ae460c91931df617b407b40719a16020c64383f9012e28240628663059a01d419d86b50c2a1adc312862307ae01c40008c6d18460d643628a09168e0f8c37392130f4610cc1c18ab9158a0372062cd15000231b436b83e718460d643628d1308be18644ff88831072215480685310936308c0418c870bfa455c5a340bf93fe221c3869233289247bc1de40839a16020c66b86c1000231b461183db0189020e61180c91a160f6c360800118da1b9c3db80832296051c55c81b322cd020e1ed80bf000231b41b08083012d032668583db0a9a02fc360800118da0d8404b80dd0dce020e3d187b70706020ca1740bf9a16308c360800118da0f6c05f40c587861f1a04bc0cb012e2d1c0628d0117720f940008c6d1a2a032465780a30a2a308c36283591572342c88c80cd0706051c904808b0b7e10cc2b240cd9772025c5a383e518461b143ce40c98196025c5a3800118da342c611835922321b045dc83e50eb241bc1c180d3157103165dc8097168e0f940008c6d18461b141ac8d0b2232032437d85c50d8e031483640cb9a1644645dc800118da308c1ac86c5012e2d1c1f280c8818b342c88c8bb9000231b461183590d8a1bec04b8b4707ca031465791950193037439840c59a1644645dc800118da308c1ac8097168e0f9450480c50d122ae2062c4b719ae0374945838326021e8431687fd105502fe36b83eb2359029e1a780050a56091a04bc0971de22ae204bcd0b014e335c5dc8c2307c21b1404b800118da446494582a715724894122879d07c20d649c18382814f025c000834b1571025e5dc809718460f843628d01000231b40538129190d029e36b85e107d644ac67780998baa0cba04bcbb91a2606546438c230d8a000476a8c6c81070adc03ac27706a21c8a023c2290d8a06cc04f81ef168e0f8c3f3400b8d8a002a012caff029a313200fc0011255005e2eb8fe90ed9002627e8fa2800f13d431980092482005c00391d908c1005600087ba800b00141a782452216022c4b48225092206ba002c005048a007c00a910b0116025c7208e3f08363ed472182af055238e443b8e3a802b0d3c1618015011601d4122835106aa0d3c023875d0fba009407982270442089420784090472055a012c2450002022c00a8075008e1d7c88985ab0ad647a404c801f0106167c3af911324ee1d943f9875d0fba1ea43ad810b09da01ac04a82a90916029c10087db017e399c72b8eb70e8a0e3c0128943076502fe3af911324ee1d943f991bd0ce63adc72840a79c4e46f470c4047813200540458001003e09140e990a503fa080405385b90106069c4dd8e2703e2380c02391bd05523862023c71f008e122c70e40a7a216022c002824506aa0d3c37891e8813301d400a841b0116007c04c850b1cfa0abc1548e4f10ee395204cc08b221609141a88355069e3a041138221044a103c7318e350472388c204838d017e416425b87390fba1d1a00ad10b0116025c00f80151cd5025e002824506a20d541a785071d02089c1108225081e06bc11c86eb081211cc87740158216022c000910b00ea007c0e9801501e6141c04b822f019208042fd8e1f1cda161c04140978a0e03cc085808b1da200043af8807012e020c2c3856b05b2) (ReplayFast.packedGroup 6 0x4de6a98d4f0d16355204dc09b013a039c074913e805f30640a8802e824347943368699135901562058f3702ad007e9b7844f08660324000801f0032011c02a82e902ca04dc09a81411e6204820a0c2e901924dbc227805502ca04d4000801f0032011c369844708660504502845f07ce47d400c80471046498a0a0c0470243498c18592d32091015629d85b10ac60b0445981b102420d4402a412187ea198c8c789b91c023c3c8e580f4803f032400f4055a6de113c22380c9058244f46da805503da3cdc07ad1810629032683e80f50cc614ec2c182e902b2192c7be80f50cc63c4c16082cb1372197425880c881eb3c4c2d8814101ea111c29d85830fa903d678985b10582000423a90890242053c07a8198829f11d409082e903a216c4223853b0b063c4c16087750592053c37581d520ae43e20ebce011e6d07562ca85ed21161c82090c12102b2111c459879283a30d441e64199a1323eec3df896f061905fe04e820482630f8416e412da3da1a7c1bc412782fe404c2f6819882372b2c1bd8115833a4aa2015c3e3005503863f58842814b2f240a68af6814302940508152819b0d0c45c40a5800203342d280a4819b000400c8aa6814b080c1d6806281430004887406ba0f2426c114859f03f615a404f8c2c80cf0524023406398c2006462c404b96da00645ba401387be175c36a856b0be6012c25b8515044e08bc33786750cee018c4c1912b28361f1c42c85e120f20fbc40087ad0eaa1fac1168d7d00ce004c0d983bb03ae244c0968abb0a622332009c5d7009614542f9856b0daa0f7c25b8227045e19d433b8063130644ac2f0907907de1f1c3d688590fd608b46be866f0eaa019c035941b1002074c1db8013157613240f4849b019a2d7c0938581026214c430685d28027175c02585150be615ac36a83df096e089c11786750cee018c4c1912b0bc241e41f787c70f5a21643f5822d1afa19bc3aa806700d6506c400875903a60edc05080a3014a03840098115023604b42b681310c1a38dc23e8f8882633d6423e8e24825b160420e870a8237175c33b866f0daa1a8c1b1858116be09bc88f41158a720d94098406b87be074c1db806b0146075c7c9860d1ec2004e31a90f7230a004c09682bf078d01ae25b84c91dc2033439d8e7a80cf12dc0e983b70ad6257c7f780670be2140c283806b03ae132421980cd16be2f7c39d8e6a80d701ac08a860d1f163c347c341159eba3c347ab406b8ae643dc7c3812503a1019e25b83df044208940358f1f00ce049c87b81e9002604b405183a080d7074c0ea81d712263bac1058eaa80c70f7c02584b70a2a08bc33b86750be615ac36a85d7044e04544af811b045a08ac03180ad0be2374c110822507d635c44898d6280c7140c2838ded1bbe0254035841b00c5046e2b585f3022a012c25b895f07be145411786750cde1b542eb82271afe090c28185071bda046c6ef411587be012c25b8515045e19dc33a866f0be615ac36a85d7044e37cc08a8d8522be13ec27c8de51bde046e20d90cb24ed04562f9822d0456045427d84f91bca37bc20d809515cd045629790c7023604546e48d371a9601946a49135135d08be2eb86d520c1089e31f866d26da089c4af91311be9089e6fe903b1be5012e02583df2012011a10ec00118cd012e10e83df2012074c1db866f276e052c44188890f5e1fdc40e804b044e334406182b0844f4edc44187f70f5e0f7c0a5866f11122074025821d2012074c1db85d70ad619fc68791c11f4e37f43b486211bd2116c3a387df0f9a10fc6ed844b19a108761ef90091956052c023404b87be175c2d085330096156474385fe836b072c0da421b847a4ff210bc49b261d08568b7827903c1047653e81e1000204720a0c53d211a114a062c3eb217d00ee01d80c482030404800402d828200b2094c6c7208102be0578128827f04fc61442138e26104a107d4112499082636086e6840f00043cd417f87ea404c2f681cb02a205fa0b1c03f090a058a101c2031819034e1f380cb81a6032a101c149182906c629d81b084031b1499d41ff845235020fecc83000249a461741df93a61a3a00bc66d002d043e0878b74818716fc06181df151216ec55f859f03c216c402c81fd155622fc40b800b14fa20548158aa103fe2af4550800122420bcc37b41ff917e2054815911483bf030c2df8ab30b7e16c42dd8059089607f40618aa11556077c55e8619157e47ac36a91152436220c24d883922d2508c030829683fb030c2df85bb155616c42eb8aa080b3030c2df85b1154216ec55585d7018616fc2dd8a2f0b3e016452383e515661b045558477213641bc00d8a01028e07840f8c01d03dd016606185bf0b622a845178ab300b21b048f581e10daa0f8c9b64059818616fc55986c10b7628bc555859f0cc6016453e83df2136143400d844b20c5016655f8ab315561cfc02c8a8904ee22fc40b88251f2a011a0f7c38300020d6453840c38b7e030c0008a6e818716ec2df80c30292167c36586e510be40ac2d885bf15364edc55641e182a62972091c4390c2e498c24088250245077e90a853d1f0201547b241db8b8247a20e3c02517a106fe0008c6e837b0fec208410f821e319a0ddc6ad07ad06e618a8fc1016e0b2401b41b5846e0f5a043c66d0cca021a0bbc6d50a6646ea0b7cfd3008d))) (q (ReplayFast.packedGroup 6 0x4db44198847042248343478327024d02fe36980be82ef19b40bb418185aa0f420bbc83b110a4c7414b416986da301a0b3c6170c3e343a0aec251032a02d206ac0d518dd055e0c68180829f321413c8be28283433c9574139959a314a06ec0052585023604680dc821702340854035811a00d209bc08d1ff104c60468230825b02343a04129811a3752093c08d138d047604686fc81ff02344c940af811a1c02049c08d222d023e046909e8107069c0054077853e1cf4136927e80c3178c96c405da21a3f0a028c54308da25d2021c04305d60bc46d940439b1e0b9c6c8403993be19ac063402781e20fec0e181bd03ea07dc4bd90ad07a9007636b8d8680372d343368b4a80170784057800b003614f401c83e307b628bc08e893f22ae030c7f1401b815e2af45598619157e002c0138aab03c20b04061908d154214c488a8001110a1a0c538400b803607840058a2f07c6202436286e70f4607c200dc1e1001628bc1f188090d8a006c00e866503c2002c51783e3015e2af45598351061e0adc8f58994803b2acc54481e1001628bc1f186c50eb21fe44138809025a2a5a00dc2770261002e55f800b015e2af4013819500c2291c0f083e10d8a1e2c41b938b008d002e00e849b11ae002c05c807b085a0bb411d801b056e3f7c1a68a688037002c00e849b015e2af4559861903c21b1400d811d07b647ac8a1401b817210b47bf813922ad002e0138abf15660b8400e849b152e02bc55e81e11512006c21c800b008604748ab81cb215221e42a1815127ce46fc2e181450e5d010e00e849b004e2a5c55581e10d8a0f6c707875903661fe490193d91541002e30c81d309361b1415b8641036a04741ed82bb0016484c904884704fa03fc348401d957e02bc55e8043056e00740138a97155607841a88051107620fc41b88270fd604bc4cd8a2f023a01741628ab300ee24ec54440778cca31447fe827704764044219820e80bb009c555809f1576454a028c0af157a2a4c5594043803a2a5c0138aab03c2235c0218277157e2acc1a88773061a3f04544801b013e10e45bf87fb07c60f6c5508a2f024e0472021c01d03c22acc1a8805107b6010c08e4051815e2af454b81e10d8a1b9c98687a3151207bc7ef880880872acc7e48a71015e2af430c81e123d61b5c6b9921b07c617544268a2e803b078452383e1004e02bc55e86c5003a065403091eb0c8d00764048a47003a07841f086c50261009e0138a2f03c20f8c01cc0931565009e01c8ab3049a009c54486fb015e2af40f088d70a7a456c76c81b7008606cc0e5811d0306075c5234043807214f401380af227a35aa01cc24d0072027c0fb8ab3004e2a2454b843900864b2c0a380af157a18640f086c5039604741ad81771542178c1d592f512b100e60218027259601745598a89152e10e412681d30be602bc1e493c300a205a475e8e0b00721c6a021c0af157a2acc30c80271512500c04f81571f1a2a5c21c811d049a01dc2da804280ef009c5448a9703c20d6c12686fb154214cc36a86a50bbe44b43f1850d0991009e37d80af157a07840418077148e0f840138ab2810704a40418a47145e2acc0f083e30d8a09e409840838252020c37d80af0cca40cc429816720820c1c1a8830f0a4e2afc8d581368107053c04186fb015e023c82791091011023e0a0882703c21b140ae808f145d05760a7814702af09348d3414f810609dc0f08141105a1e8c0f783e3209e28ba0a0cab304ee02bc8b78abc82631e740f7408383c2291c1f080af157a2acc13b808303de1e7c41482148107291c55986fb015e2af40f0808310121b1c82085c50ccd020e1f086fb004f009c041811c815f02bc5594129828e280440440af811a2afc0f088d101260f841f183db148e28bc08e8c1104ee011c8eb83e7028200d455540938126023455f81e10d8a2344a1088471106011c91692b122ea0aac09881de812b40347ed86f281270004538409197e22bac0518b62811b0234000801912fa02341d6894a811f0f8c3ac408d93f6078c0468a0d015e35bc41f80910252270a046c1e3011a24b40479041015d023e04780930d8e25944e189fb01221e1c44a408d811a242405786fb011e024c66c8663138602443da8095132e0b3437781bb1a8a25940e78f3b029a353204ac42712c9024604689090122023c3aa867d12c90236057808d0122024c0ab815d12ca025450692ab0d52053c52c81658cc60b34250409592ca055c1f38095012627ec6b788410f6e109c4cb83f713121b5c91d8a1282bb24b40ab80af049a1bec046808f012627ec000896513120f8444a827906b21e0c3c0906f0f5a0e0c21388d5028e265c10988b904aa16dc00280d10e42256429181a282af26040574141a5561ab46e740af812a024c4b280af141a05044cb84270f6620dc7818a12828302bc5068141121227b40ca82cf13121b5c50981cb0122025404780930cda055c91d89a507ce02e421783d5252e3ad2057c965028224244f6808d02ba47840e580af134a284c6be87eb040224b41668c111e621c2402b8a1082bb27ec4b28997084e0f6c0ae4157812a023c0498821157505064b286c507c6055c49686e70f1205020abc3e30d8a437436289ed012a023c0498a13157626940ab88df1419055e04880930e7e053e70789968283023c049889513f5) (q (ReplayFast.packedGroup 6 0x14376800d000e34cc007810d0066346402f80430012349418d83490f2e1fcc01f831112621d242728d3b252e34c2021c2e105ce0b5c6934041810a000468c80071a66003c00286c70dda1a2c69d92970622349c1738053117201045d7403b806602140038d330d8e11d469784e7091634d40068d19001e0024692831b000a1ba43768e611f963cf44d182e1062234c425d8931211622e420681dd047a1a2c4b781571a76142c42e400d810a00ec0038d331dde34c4272803300be003c0048d250636001437486ed009a0c0c0218931096e0032021c033000e017c02683031dde1bb4354865d001e34cc345867f1a750036961840d001a077201dc03300be0b840284033801202b2007c00f000a1ba49618084801f003c00380051a5200246d18551232e1c3c39b86c7056a016c9499003026635a48be8d5a801f021400380051b8a34a40048da30aa2015c01d8d4f000200cc03280c1001e00c4052838b075a4afc60b403b800a351c8cb87110e3a44d436381d303f2219420f803b02020b846df84b71b86108c73094690502372c02184e901fe3f546de4033800a1ba496180010d8e00cc06088c6806700040028d4f0d8e33740198c4c80af00146a786c7010a000402b807d00e2071c03280338002001c0028dc50d8e00cc28988b90255019601e86c70002071c00380050012368c0248389056a14cc13b88c3008d00f6363946b19a100ce0028d29007a001c2a891970e1e01940048da300920e2c1c7856b1b7a356c7f28fd7008e00cc0928d69051a0a2c4ab81291b96116c3108dc080fb001437492c280af001437492c3000e00146948551232e1c3c86c80091b461ba4363800100920ad4060856b00ae00540268d5f11720c0c1f381611b664afc88d40318d8e04fc667814d167d003e2d180ba8013001c0078009000a37142a882a51b36463400087170e7a43cc8ce8db880130a94000873d00120014376830f000e1aa4374808522e2154c20681dd049e4b0c45c8021006205ec2638041016a05e484092188083012c00c907680130a94000873d00820022028c085009b001437481dd2586131a020c0050dda1cf418786e922e210340ee80210532086491b8076801f001c69980051a521aa437682a51a46000439e8d27061e0b8c0208d3b067e003a020c68b007f2ef40a48bb2807305248234009800a010c6a38d4305c63512003c4910d56041c01c8041000e1a9c37686ab009a3674243847b1bb200fc6d6833d010a01f429494110012164c081403f807e00146e387630e1e1f3c6f18417226a041403286a70d560c6c0b18857023a0e146fd8125091237e42c984f31fca024c06c81711ac9013623d8041000e0014363804d00a205148e182b502070cf408181af023e086407b410384460e5c1cd803109a60642028c04d00824224374902f090e010400380050dda50447f98a68809b001c0208f0f000a14b402680511fe60022026c52d0072010400286a90d4e1ba437686ab0b26183c028821913f2238c32c833d009a0284082845f1b9900e602081131e1e11ec0898103090e34d402086a90d4e1b1c37686ab1a76063419e800100fa1cf429385292822196400485930071044e3558106820734d400286c7010a019c45c9020815b001415a404d8cfe001c35386ab090e11ec248804d0b26462438787cf015a117c0508de3220636b2056cdeb1bf637743938dfe80a31aaca07404d80a234b40268d2280830014374840c800f01042438d2d0002001423d8dd7054a369c0038ddd0aa602b2020c2a502061aac020810789f213f42e54041800a021437492c30002154c209811f081a143435486ed13f201f43908659096e11ec020845f0032081c0d3866d1a11010600286bd1b9a34ec6d88deb020a01041948417249e00641859162820710cc37684ff00fa5044056c0050dd2120a03ec085000a1ba445c902e80a3010401f8d94800b06c41548139020e021402886e903760abc20781130002420c056859f091611fc24880051b36348c6c68d751b2e382400387151b421d8424484151b3d00160288b73037a00146928d2d1a5e215c69d4005807e01f438790d9020600146bb8d79000e362a081cdab0332490c6fb4005820600fc03e87150f561d84363835506a2014435e86ed082a070c0028503036e23140398047076a05e40ae816704f233ac1508cd0838737fc6d791031bcd06f624485050d56172a0ddc08b0109058617a925e8273041c3748333081d044e37485c10c1e076c0b0923c820f08a404280510d8e100c11e8253048a00040dd810701160aa415783511a46356408780c1189e04e2083c0010d8e014415482af069e0d447408b731ab2138c083810f1392030462788cb1031041e6c98d571b1a0834938832708ba041c6a18d9b14d2044a0ddc00104a608f402886ab1fae464a0dbc6a90dda092a056c0510dd21aac740823d081e02b410f85cc8363000435681b0810b054c005405180a2054c028835506a20d3c15982a9055e1a9c35686ed0d564f8c2dc821b036e02142368593000a25a428188c500e506de35693ef1789014615486ad00164f8c02881b1a7de3572028c2af05520acc1a7800b0b72086c35380510109069e33c8d0c834734bc2848d3a833336ac6fb86331bc106366928d2f0c6634ea0c1c66f0da61d6489b942122c6) (ReplayFast.packedGroup 6 0x2fdc2d3894705c204fc368801503a61b94433885f0e1a40ac09b825b029204fc60b8575257e034c5ed4027802a05240008bc907c61b2c01382f9005e00ec8d98c44805f000400a8149004e0be46328bc918721454097870d26ca318a013c0010292054c045801503a61afc56c82531d0a17048878c3900e6433c77e804b00124a4a00ac001002a009c0a48af6804f000400a814902a63bc4768914105f21b2c013802f17ca012a017c0010292054c6328ef11da24504365897906120af461c4027800205245e4401582920eb40f080151de2080c0138ed1027e14545fb85a70e95009e1d681e11de23b441d6820303c21b44000814917d22fdc15e85a716b6438c03a90a0802b0eb40a48ae2800f094c12280c1000e0324566801505f2009c1d6818f182d009e0c78c62800f091406082f9048a030411480272282311457b8bc9000e0f8c0be40278da20eb45fb85a7182e306c76d88190cde4afc43385d500de0e2c41a8be908b2150c76f825a8033000463380191682011c0138c85183a1b140068d10804f307402a8bb500322d04013854313fa00bc91782010eaa0184668814d007a12ac7b280ed214e06cc74090b91a8100f600c8b4100c233440a6800118ce01545da802f1a224b4c4fe8f3f110608043aa8027245e1b5c687803d275e27fc2ea83e7140e102c0d981fe80c300645a089fd005e04bc41b805525a62ed479f88830016009c83588a106da05bc6874055804e002c02a831718cd015600c8b41004e150c4fe86d725a63074017805507c648bc687878b103e344441b88830cda1bcc4ff85d507ce281c2e581cd0936129c7008f030c0e3f3a013c06119d6009c2998cd1114200ba013c06500324b4c5da8b4107ca01840008c6719d61b540138cfb0bae1d649b68669183a00bc453868280c34b4c675802719f6175c0328bb500322d041f28d0f0daa0182032cceb0daa4b4c60e80551a1e00640138b4119f60f8c2eb8061a75a344202ac73f005f021400c8b41183a0f8c9698cab004e33ec02a8cd1029a1b9c82d812f10b201843ab87a311061fa43fe9227062e319c0178359070609dc0458d11043601945da84c509362924962804680cb022c1a881510f820ad403b817280c3167c66889870b7233aa02ac5bf0a7a00645a08c1d07c64b4c65588fd13ca3f840a3815900aa1b9c3ab8001005f0f8c01740558a7a174489e81691acd00be0d981e903ca027c0518229176a0d4402a402780161bec129935700c2443a00cc21d004e00640178075190a4b4c67d80671769009e00c8bb500021bec63392d3183a01941ac80051a1e47c40138c8480cb00bc02fcef1010900be00c89fd19f601e464281cb032a47840b48085048a0c7c1498036803300640428001057900668278cfb183a27f49698cab010a09140468019190a072c77d915700be448c9d5802f02c2019200cc245209e33ec68883db13361f1c3f487ad06a2102c79b83e712fe00640d9809f25c61742046d04f19f632ac68885150a7a150c6758161011a32141ed93f4811b413c29e854302c2019467d407d83660adc2048fde804f1bec126802713fa01f455980a7117101f68278667008501e65da800125a6319c033c6d707d60f748b685e1225606cc9f28cea80cb3444655851513fa072c02f8d0f002e33ac80992030baa126c090405f83960b341ea8c1901c61c8202dc1cb03820f5202bc0010f81014e332804280a331bc1f58c88800b00148d2404d800a19c2024c0052061010e002904080830014377403d86aa3a041a78721039a1dba01dc0c313e100ce00286b503e500c60c08376803307dc1e28310802319bc023400f9f4e011a006c66f2895002622a86851d2a1434233400583760012003c0a5188900160078005000e003400482b5010a09dc0028551232e1c543d586e9000a10341f388b9000200440a4907b02921b1c0008019075a080c5fb85a7257d00663639141257d004600286e9081a0f9c9618047076a0ecc1ac8011168200f41f1838324d61e62008c0050dd203bc206400f800a002415a8277027e001437486c70002021400a81d900324b0c0338359169a47541f1815a801b002435386ad1a4a00440068d1b010a003c0c98d1d075200c2007c00503b90036042800d001e00440048d250d4e1ab47f6819b1a3a00c61c781d8801b00440068d2d0d8e34d42aa80bb19ba15ac050400f801a051c00880071a6600246928069001e0c6c690812d1a7200cc69684b91a6204fc36385c903ea47540a48030806700440038d3300123494034800f063634840968d390dd21b1c0198d2f08fe34d40d586130b22277a019c011000e34cc0048d2500d2003c18d812d1a72043427382ff011a1fc469591bd091234ea008c00d1a5a003c0048d25063601a40038d33000a1ba43458d3b006634c425c80111a42035c69c84890821004601d8d1b010a001c699800d1a5a00cc69884b90dda1364007868b1a76001437486c7000201242a9908b117210342b580110912055c0d18d391a6a15e40cd8d1c80770214003800d001e34cc3458d3b000a1ba40008553211610340ee8011034201e2019c00f000e34cc3458d3b000a1ba4545840c801b001c376800d0066122c01d8d3500821372019c00f0066017c0068d190086001c69986c7007e0a0c02684b709763f2c4d18d30809b)))) (q (q (ReplayFast.packedGroup 6 0x1ccc2da8001028e500c37d824d01ba1844827804309aa013c0fa8fd70105037637d80dd010904160a38f8c81df1e2417e405381de0f9c01880b5005e014c04886e70eae07ac0a3917b12ee0482077c031016a04fc3e3902b02c5025636b86f5010f004409f407b8956173a018c13f0062049a029c5270b6a3d22020d3af011900c601880c3002219940208019020e011c03d800b010e0444099888700a64ac410185d50bae4bdc068922f0a86281c2e581cd0936129c700917904ee06e203dc4ab0e7e04cca118c5500f500c625b80c30032011c0188133209e080c28a93b10772175c219812926de0342018c0470cde00640618105006203bc03c81290016048c1dc815502d64b5c28a85110a32084419181308063030c00c80ef001606b400f80d10daa02540238031108a3a641014127a5a6207c441884700321d6441982e1020a011c36986170cde0aac31c917525621a3c1938211024d05d62ea85d7065e03420b8d2b1008d05be28a80c282cf0f9c0b1d175008d03be09f816301970d4449182770032011c07780ca82c70b840828019209e3044101803584ee00d40234007859a248c52c800682c319147e889fe82bf09e400c4095a05620bc04a40318a7a057c1f388b30b7635ac7f08433088e28449318155104617544178e770936401c018800a82bf48740b5415d870601861ad835900c105660618279018d000e00194628033000c00c40118006004206ac00301a9053e001814e82af000c93041538006491a048c0030121052600193628107000c04141458006071a00dc003003503ee00180fa821f000c0874141800606a2012c003004904e6001818480e3000c03840478006011a09bc00304a1045e00181168167000c05940b5800602d2099c003061504b600191d48253000c511412580063f32090c0031011047e0018178823b000c80a41138006269a083c00312cd041600189608207000c4c241018006241207fc003121503e600189ee81db000c50a40eb80060eca071c003198103660018cf281af000c62b40d380063392068c0031815033e0018c968193000c61f40c780062e32061c00317e103060018c9e8177000c65a40ad80062682053c003163902960018b4c8143000c56a409380062f8a046c00317a101e60018bfe80ef000c626407580062e6a039c003175d01be001892e80db000c683406b800631d2033c003170101960018c8a80c3000c619405b800631ea02bc003133101460018b10807b000c5d2402f80062baa015c003166500a60018afe8043000c594400f80063372005c0030016000c0148b4b0032003c66d8021196600ac12d4021804200f43328056801f000c0148b4b04b60f8c01e8d1700321b0450786891a0a007c0078cf08043000c010803d141e00bc3218084805f000c13b80190d8200a412d800316960f8c07586e700021e8c9848c6e804300f40108285005d0086001800b00423df2017c00300522d2c12d802f0366006436083e30dce1d5c01e8cdb1d96119404f822906a2016a017c003007a014401780ab06a6002c127828500b73cdc85a402f800600bc01e8151141e1c8407b800b06a2193a028c00300a21bec19c82530015014607980510bda281a028c00300522d2c8c980cf0a62336c0638f1904b500a6001802f007a283c0e58051005243c45ce92d5001500a6001802f007a283c01481b522ae0b242a54029800600f401781cb02a200a460c8a0f00b3140c0ba87211d12016c2054051839630640a8828f04ce00a42a591570a0605d439081f706060f52017c0031a2e00bc0288c891696336c361800118de00340234051800600bc66d86c31912016401e80b904b60f6c3e387ad00aa014202cc003007a345c017904f1a0a336c3618c8919661454042824504b60f6c3e387ad00a2027c5bf801880a3000c1ed81f70366452c0df402f8006322401e8d1700a2413c00f8d0504b6473c36283db00b232cc28a802f00d5016607c803c80a3000c01e8d1719122d2c0368d050026007c678403d800600f46448bbb07ba096c00c827900a2000c1ad86c50dce1f1c3d18001070631bc1e180ea80ab091404240518006017c0df80031a0a096c5dd86c5007a32241ee838500a217846784051800631bc36b803d00a2096c3628bbb19120f74895916d0baa3a2a01ec00300aa34140008c6f1776096c1f0801500061b5c362913707ce00f202ac00104b6000c2f98195239a0154075800318de0d643628bbb0eb241bc02c40558006015202cc38304f2006202ac5f318de06548e68b4b17761b141ac800b003209e437387a30706051c68b803b00b2022c6598e970ac900f64bb800a805f057c0054027800631bc3368c70802f000c5de866d17750056001845e8013022c65b85b901a1001e1a98e010e4207341ea4003804e0eb40f08003000e3a141014007802a000c0178027075a04fc0e9814917d214540038c030b4a1254804801726d60f9c40d92f104b5001e00a81d3005e01cc00182850002009c1d681e1011616e4003801f0281000e00a81d3005e01cc01383ad027e078400081490d7e2fa45ad8acd0006207c4238009040600f460b400983a6094c00492931e0d00f6337818f03164992017c02f004e0eb40f08ad9040600ec368801503a605245fb8acd236500be01383ad03c22b64101803b0292) (q (ReplayFast.packedGroup 6 0x764a17807d229501ee032807b0002049203dc03f001e1b0c00d808322da06cc03d4039819a006e00780bb0072005c03686c310b21ff400c93d901b20004007813f00720b84361881f11061b9c3db80ed03b2150c034806500de001c13b801a80d3452c3bd81b31e2100e600786c3017621643fe86e70f4604fc0348089010a019400c8039073a051c03880010011022601b8005014a022406c407b8956198403d85d10d6a0b42047c6d7002244da046c5e1021502260a680ee810700040ec40238a7a16fc47e8561088e0394011406988720062022c00101b900d601382f70032009c08080ff05c200d40034043852e0062016c11301fe041c021870d025d006e05281d9001e01c41f183590db9001e00381cd01be03cc09e86b9005a0fec1ea82cd00160adc018930701e2009c2e885cd022a126c2ea8b7300322a4c843883707c6221c00d86f2805b179c2e64007800e0d341fc82c51f8d001e003801786a222e40424007808a005c1a883670d6e020c003836d0d7201a43758023005a357a034c6b9061e0f3c011c5d12756173200bc3510046011435c80270112005c07b80bd095a01a418640179246002c0188019002e3f0486a830c802f1ae401382b7079e17442e6849b1fde421c549801f07c620fc05282f7014e005c0704089808a1ae43328083094e17442e583cf061e25a4222920e81070124332836f0d7228440dc80b71c020c4c2518069879e1742022c9dd008a00c401380a5001604bc2fe883711063f4c023404593ba002c1708019008e187c36980450cda0edc0bb8827106602fc22c916f184a1a3c4d98069063640d408684e70f22023c89c83f3250d01fe331809b00fe0b34a1286310a0a198c2cd84ab205101fe16683d10c6202ac2598a10808b211c42288392056058200bc0210872029a002c037002e0014000801f025a02d4362875920de036a00bc001002e01fc0028041001619b40224041816a08043fe801f0c7e057c017c6c50eb241bc1c1835906ba0d7c081807701aa03ac06492fb0f4e10ec21a80ae802f01fc0028017005e0044039804b0dae02d4362936d0baa0cbc0634017802e010203fc005016a007c0a286c50f8e011c0ce801880f3033c0a680a6808b011402340538d420d5c34e8160808b001436280b50eb241bc3e3882f103e220c423813b008a0e0c171868e808b1b4c30f835702c101060058005016a1b1400f80a100ea02cc023861f0002012c1ac86db025e21643ac813b21b602249b69137106a20dc3aa906f0a6e06cc10883f10716401c1c1867d08ca18f412e80fd008a09ba002c005027e007c05a91c90f8e40ac0178203010a0c5c04686d702e247243c5870d0f8e40ac114813f0bf2021c17786f4805f178c96c8084800b04fc01780b5003e472442c87c70eaa40ac03c86fb009e014c0f280910baa06cc00293070082002a03cc0b5040601e42ea8543003e47243e3882f10b22074041860300fe05d400585cb042e011a041c01f239204fc2fa82ab008d01e600f8079239225cc4ec8083062e1b5c04640e7821e04e41f5814e81cb04d44b184b502d9007e051801e81b7031406d8018803f007c06292d30032011c1748147007600043ac805920de031c06dc039027e4c240ec40c7808e006406292d30f161c343f78104818b04dc061c037016902561db81370d82207c4418001011a0fac04a40a98022031204bc051029a016a03fc0c30405010e076818b01f100de02f8037018e017c00c806f00860f8403f802700021b0404b80c901ae076428a93f50152054a04bc01900de010c13c83e10002025a063c05f0002018c00c806f008609e41f08097812e0d641c18085028e002204bc01900de0f843d18208808702740218096818705bc09f4043804e017c0ca8107008502a61a58084812f027403f805f0032025c068812900f2030c92587f7102e080c192813e813b017c01b407f810a017c01381952216091404e403780fe00da04ec1cb234205a41498546811319e4369813b269244da037c05f00de009c03a8073006e01fc01f80c7023e006421c8089007a055c9ec87fb0fee126c40b939f10f102260138195006e0064037807500fe031c21c811f0396000402585430b9a17442ea849b0c9a13041ea88b10fc501be013806f032a00ec021c1cb0a7a02240e591a102d23b349ce4037839600dc06d80e501ce03a402189b0806f010c0138195013a00dc25888790ba2142c92d409d92e20f5c1ea86b715e500de0138195234205a404e8293006e0714042409d8476069202cc07305ba080a013d04f00320274005861903961b040a893071832046c5b9805907ce02a443c85d10baa14c435c8f2f07ae0adc919803106b2009a054c05907ce0274005849b267e011a02cc1cb26fe0f4c35c8058813b072c16680a907aa0274258816480b3054460c85d100b2173208dc5430b9a04562f785ed136103be299855a8147028c066cad90109028e0428e85008e00640278105014600fc01c8f9500be22e441680a5068603ba051c001008e03340518019022a0232066c0851d0a3bc405a40a3810a3a1400c86170002017c08d810f009600a405180cd032d0416063815901860f84000815b06b2032206ed10f0109028e02580a30191024605a802f01223b5a041c08726d9013e0278105028e4394090404f81ba) (ReplayFast.packedGroup 5 0x5cc18881e7081500ae015800b0d8a1b9c3d1878b106e207c4418847004e004c007803500a6445408b80e3029a00be1c18277000d00ae00486c50eb21fe440f8883004e0004007863f010200443b680e300560534003802984ee00ba013c0170026002436280b500e600143a98026802f057c00b82e1000a0f8400986c5001e00a409580e31f4e011a014c00905c2005c0028029005614cc009818905ee0f843628201103e201444186d50bae067c0854029802e0b8400283e100261b140a6820108ee1ff48378001257a0e0c1ac8152802f0f8400b8021801a002404b86c50eb241bc000815c802f00340a74013802e000400680210026019a010c009016a1b143ac906f009e003406e800500c2053c1c14013800a0372006c085001a094c37d8001076e104c02e8976801b002436280130002003c17b800d00c5000e004804f0005004e04286c507b6207c44180130002017a009c001001e002400983db0d8a00a41f5808e8027008436283db001e1b9c3d1835b029a0e0c0008013001619b4a25810e8027003c000814d0026008400486c507b60edc0208139011e012a009c02100121b141ed86e70f4621643fe835b004e004c046802b029a057c1c140218d8a0f6c004800f0066004c046802b0002035c006c00d008d004e00780210026038a019c3db0d8a003c3c58351007219940a18019011616e410d804723a2044413b800b01621dcc18a87c1058e0b2c07b80b7006611b4676403987b6006401c827723a2011a01cc01905c2003c1ed86c5007202b40c180468073003c1a880190d8a0f6c40f88830a2a458c00a80010232017c04f8b7e804f002403a81411f2200f2004c039004e002402d904f001e006402a806b009210e41dc804680ab00e4013800900ae02141a88c51050a199405c80f5048a0af47e2840b1d1204d40e4879302fe15248e984890b95002636283db0dce1e8c02a8277073a051c00080090109015601c802706a20154042824501163cdc1cc405580720d4436283db0f8e1eb439182b722e60f9c02a840a80d30004031405f801e02a403b404983fa1454035403980720214062801904121e8c01b800100c24ce4004403980be00dc00c827900ce003c03a80c50d8a01cc042808d007a042408780e7011d003e007801b827e03ec1f183e100de0292007c01b0092027401c806d001e1b0c42c87fd00d203640388f9080d30124002800103b2003c36186e70f46006c04e80ed000e09dc09f80712611012609f8065001e012401c806d0d8621643fe881f11061b9c3db812d1f22000406c81d90a8601a2024c0650036003c36186e70f6e01ec05c80490002))) (q (ReplayFast.packedGroup 4 0x4fc0ec876d22aa0d6433483e70a7a50949a2803e801b002c01b8003007600649698009000a011c065814b00b1002e001803b25a60024002800b00da01942f080828017000c01d8009008e1b4c969866f00164db4023866f000600ec9698009000a17542eb928503660074034400b8006007c0054009800600ec023801f0036031401883db0012002e024814927610026062801b006e032a002c0470006007c06080d3030e0362001c0090016030c00280450006034436a91c90406207c2eb8883010e1bca005c0030012024c04a8018800b000c00c8009000a025404940098062000e00b800d0006019c1a8800b001e0024028809702661b14010881f0dce09dc441875713c6027c0f5822902ce102a005c017001a000c0338013001e016c00481330d8a002c3c5883706a20064010829704ee0adc1868773013e01ac0248b7e8007000c1f18027001e004c01a4003804e000400986c50dce1e8c008800301f2018c1ac802e80230024362881f108e009c000800f005600cc014802500221b5c9b6913701320f9c03c807f0a2a43b44c54029806618fc36287590ff2009c00083510052248a019c6c50dce1e8c3ab878b106e207c4418847004e0004007800b00a6004c01a8009022e001c13b8383029a009402186d7056e27fc1a883e7023a) (q (ReplayFast.packedGroup 2 0x16fc00280010dc2001c9b6800d0012028c01b80470da6005400580050062006c1f18034800f000c2ea92850a7a23f40e78e77000e01342118560800b4b4c00c8047016a001413f8058801b002c00480031da2008a005c03b0005002605180470006006430b92d300760024002800b00021f1c815800d00da) (ReplayFast.packedGroup 0 0x10a028c00480470006007c00680370da60054005802d25a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38933 : (runProg 6 (evenMask 217) (s38933,get4 s38933 0) p38933).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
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
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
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
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 54] [57] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6625 := (m.poolC false [33, 54] [57] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 54] [57] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h46 h54 h63 h64 h84 h90 h94 h96 h100 h109 h110 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38933 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,Z7677,(R u1 Z3 1)⟩,⟨(R u7 Z710 7),(R (R Z4699 u115 115) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1605 u127 127),(R Z5383 u90 90),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6713,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u84 Z181 84),Z3881,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z888 u20 20),(R Z4852 u12 12),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u100 Z1853 100),(R Z5567 u115 115),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),Z6884,(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4107,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1105,Z4968,Z1105,Z1105⟩,⟨(R u71 Z2016 71),(R (R Z5845 u115 115) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,Z7127,Z3319,Z3319⟩⟩,⟨⟨Z525,(R Z4351 u115 115),Z525,Z525⟩,⟨Z1305,(R Z5233 u124 124),Z1305,Z1305⟩,⟨Z2215,Z6330,Z2215,Z2215⟩,⟨Z3527,Z7364,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3764,Z7827,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),(R Z4741 u12 12),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5409 u90 90) u115 115) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6758,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z265,(R (R Z3987 u12 12) u90 90),Z265,Z265⟩,⟨(R u84 Z997 84),(R (R Z4874 u12 12) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1897 u45 45),(R Z5732 u114 114),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2946 57),Z6904,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4227,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1141 7),Z5014,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2057 100),Z5970,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z3376,Z7187,Z3376,Z3376⟩⟩,⟨⟨Z585,(R Z4545 u124 124),Z585,Z585⟩,⟨Z1387,(R Z5280 u115 115),Z1387,Z1387⟩,⟨Z2243,Z6398,Z2243,Z2243⟩,⟨Z3569,Z7422,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3809,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u96 Z794 96),(R (R Z4779 u12 12) u115 115),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1734 u36 36),Z5464,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2735,Z6787,Z2735,Z2735⟩⟩,⟨⟨Z297,(R (R Z4028 u12 12) u114 114),Z297,Z297⟩,⟨Z1047,(R Z4921 u90 90),Z1047,Z1047⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5759 u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6940,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4285 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),(R (R Z5045 u114 114) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6038,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3430,Z7231,Z3430,Z3430⟩⟩,⟨⟨(R Z625 u45 45),(R Z4582 u124 124),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1469 u61 61),(R Z5316 u90 90),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u100 Z2286 100),Z6506,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3611,Z7483,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z87,Z3859,Z87,Z87⟩,⟨(R u1 Z823 1),(R Z4802 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1788 u36 36),(R Z5492 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2806 126),Z6850,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4060 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R Z4945 u90 90),Z1076,Z1076⟩,⟨(R Z1976 u110 110),Z5798,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7028,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z481,(R (R Z4305 u90 90) u124 124),Z481,Z481⟩,⟨(R u57 Z1248 57),(R (R Z5205 u90 90) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u110 110),Z6210,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3472,Z7284,Z3472,Z3472⟩⟩,⟨⟨Z664,(R Z4652 u114 114),Z664,Z664⟩,⟨(R u62 Z1518 62),(R (R Z5337 u90 90) u120 120),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2423 u45 45),Z6634,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3670,Z7612,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3729,Z7712,(R u1 Z7 1)⟩,⟨(R u7 Z719 7),(R (R Z4704 u115 115) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1652 96),(R (R Z5387 u90 90) u120 120),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2488,Z6720,Z2488,Z2488⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),Z3885,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z917,(R (R Z4857 u12 12) u124 124),Z917,Z917⟩,⟨(R u100 Z1857 100),(R Z5582 u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R Z2877 u115 115) u127 127),Z6888,(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4115 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1118,(R Z4973 u114 114),Z1118,Z1118⟩,⟨(R u71 Z2022 71),(R (R Z5853 u114 114) u115 115),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,Z7155,Z3326,Z3326⟩⟩,⟨⟨Z538,(R Z4363 u124 124),Z538,Z538⟩,⟨(R u28 Z1343 28),(R Z5263 u115 115),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2224,Z6345,Z2224,Z2224⟩,⟨Z3534,Z7380,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3780,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z758,(R (R Z4746 u12 12) u115 115),Z758,Z758⟩,⟨(R u65 Z1698 65),(R (R (R Z5415 u90 90) u120 120) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6764,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z270,(R Z3991 u12 12),Z270,Z270⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z4886 u12 12) u120 120),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1903,(R (R Z5740 u114 114) u120 120),Z1903,Z1903⟩,⟨(R u121 Z2951 121),Z6911,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4243 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5019 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2069 100),Z5986,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z3385,Z7196,Z3385,Z3385⟩⟩,⟨⟨Z594,Z4554,Z594,Z594⟩,⟨(R Z1391 u92 92),(R Z5293 u115 115),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6426,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3583,Z7454,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u96 Z798 96),(R (R Z4784 u12 12) u90 90),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1743,Z5469,Z1743,Z1743⟩,⟨(R (R Z2744 u54 54) u61 61),Z6795,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4035 u12 12),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1054,Z4927,Z1054,Z1054⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5771 u120 120),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3018,Z6965,Z3018,Z3018⟩⟩,⟨⟨Z446,(R (R Z4290 u90 90) u114 114),Z446,Z446⟩,⟨(R Z1205 u20 20),(R Z5051 u120 120),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6077,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3446,Z7242,Z3446,Z3446⟩⟩,⟨⟨(R u109 Z632 109),Z4596,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1484,(R (R Z5321 u90 90) u114 114),Z1484,Z1484⟩,⟨(R u109 Z2336 109),Z6521,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3632,Z7533,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z847 65),(R (R Z4807 u12 12) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1792 100),(R Z5499 u115 115),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2825,Z6863,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4077,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1081,(R (R Z4949 u90 90) u120 120),Z1081,Z1081⟩,⟨(R u7 Z1986 7),(R (R Z5804 u114 114) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),Z7047,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z490 u90 90),Z4316,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u121 Z1276 121),Z5212,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u110 110),Z6250,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3491,Z7294,Z3491,Z3491⟩⟩,⟨⟨(R Z677 u46 46),(R Z4662 u120 120),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1565,(R (R Z5367 u90 90) u114 114),Z1565,Z1565⟩,⟨Z2432,Z6649,Z2432,Z2432⟩,⟨Z3675,Z7622,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3756,Z7722,(R u1 Z14 1)⟩,⟨(R u7 Z725 7),(R (R Z4722 u120 120) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5399 u90 90),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R Z2504 u110 110),Z6747,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3967 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4863 u12 12) u115 115),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5711 u114 114),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6893,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4192 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1126 u94 94),(R Z4977 u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2033,(R (R (R Z5860 u114 114) u120 120) u124 124),Z2033,Z2033⟩,⟨Z3352,Z7162,Z3352,Z3352⟩⟩,⟨⟨Z545,(R Z4403 u115 115),Z545,Z545⟩,⟨(R u28 Z1350 28),Z5270,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2233,Z6358,Z2233,Z2233⟩,⟨Z3547,Z7387,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z780 u12 12),(R (R Z4768 u12 12) u90 90),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,(R Z5425 u114 114),Z1706,Z1706⟩,⟨Z2629,Z6772,Z2629,Z2629⟩⟩,⟨⟨Z289,(R Z4011 u12 12),Z289,Z289⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R (R Z4891 u12 12) u114 114) u120 120),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u109 Z1911 109),(R Z5747 u120 120),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u121 Z2956 121),Z6920,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z410,(R Z4254 u90 90),Z410,Z410⟩,⟨(R u71 Z1161 71),(R Z5026 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z6006,Z2083,Z2083⟩,⟨Z3405,Z7209,Z3405,Z3405⟩⟩,⟨⟨(R Z598 u92 92),Z4564,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R Z5298 u114 114) u115 115),(R (R u28 (R Z1416 u20 20) 28) u32 32),(R (R u28 (R Z1416 u20 20) 28) u32 32)⟩,⟨(R u100 Z2270 100),Z6446,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3593,Z7462,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3832,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z802,(R (R Z4790 u12 12) u90 90),Z802,Z802⟩,⟨Z1756,(R Z5475 u114 114),Z1756,Z1756⟩,⟨Z2758,Z6810,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4041 u12 12) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1062,Z4933,Z1062,Z1062⟩,⟨Z1960,(R (R Z5777 u114 114) u124 124),Z1960,Z1960⟩,⟨(R u57 Z3022 57),Z7001,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4294 u90 90) u115 115),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u96 (R u84 Z1219 84) 96),(R Z5194 u90 90),(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,⟨Z2140,Z6146,Z2140,Z2140⟩,⟨Z3452,Z7264,Z3452,Z3452⟩⟩,⟨⟨Z646,(R Z4603 u115 115),Z646,Z646⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5325 u90 90) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6578,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3644,Z7552,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3873,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z4811 u12 12) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1845 100),(R (R Z5506 u120 120) u124 124),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2831,Z6868,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z330 71),Z4086,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z4956,Z1088,Z1088⟩,⟨(R u7 Z1993 7),(R Z5812 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),Z7062,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z512,Z4334,Z512,Z512⟩,⟨(R Z1282 u90 90),Z5218,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2196,Z6273,Z2196,Z2196⟩,⟨Z3503,Z7302,Z3503,Z3503⟩⟩,⟨⟨Z683,(R (R Z4675 u114 114) u115 115),Z683,Z683⟩,⟨(R u63 Z1571 63),(R (R Z5371 u90 90) u124 124),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2452 u127 127),Z6674,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,Z7654,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,Z7784,(R u1 Z18 1)⟩,⟨(R u71 Z739 71),(R (R Z4735 u12 12) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),(R (R Z5404 u90 90) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6751,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3982 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z944 84),(R Z4869 u12 12),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u100 Z1866 100),Z5718,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2939 57),Z6897,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4199,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1132 7),Z5008,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2046,Z5954,Z2046,Z2046⟩,⟨Z3359,Z7179,Z3359,Z3359⟩⟩,⟨⟨Z577,(R Z4416 u124 124),Z577,Z577⟩,⟨Z1381,(R Z5274 u120 120),Z1381,Z1381⟩,⟨Z2239,Z6377,Z2239,Z2239⟩,⟨Z3563,Z7414,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨Z785,(R Z4774 u12 12),Z785,Z785⟩,⟨Z1729,(R Z5458 u114 114),Z1729,Z1729⟩,⟨(R Z2635 u52 52),Z6779,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z293,(R Z4022 u12 12),Z293,Z293⟩,⟨Z1032,(R (R (R Z4896 u12 12) u115 115) u124 124),Z1032,Z1032⟩,⟨Z1925,(R Z5755 u114 114),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z6933,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4273 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),(R Z5039 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2099 57),Z6018,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3424,Z7222,Z3424,Z3424⟩⟩,⟨⟨Z611,(R Z4571 u115 115),Z611,Z611⟩,⟨Z1455,(R (R Z5305 u115 115) u124 124),Z1455,Z1455⟩,⟨(R u100 Z2277 100),Z6474,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3606,Z7474,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3839,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z811,(R (R Z4795 u12 12) u90 90),Z811,Z811⟩,⟨Z1777,(R Z5488 u114 114),Z1777,Z1777⟩,⟨(R Z2767 u125 125),Z6818,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z317 7),Z4053,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1072,(R Z4938 u90 90),Z1072,Z1072⟩,⟨(R Z1971 u110 110),(R Z5783 u120 120),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3032 57),Z7017,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z470,(R Z4299 u90 90),Z470,Z470⟩,⟨(R u57 Z1239 57),(R Z5201 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2159 u46 46),Z6182,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3465,Z7275,Z3465,Z3465⟩⟩,⟨⟨Z655,(R Z4615 u124 124),Z655,Z655⟩,⟨(R Z1499 u125 125),(R Z5333 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2409 63),Z6614,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3877,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z882,(R (R Z4820 u12 12) u114 114),Z882,Z882⟩,⟨(R u100 Z1849 100),Z5544,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u63 Z2836 63),Z6873,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z334,(R Z4099 u114 114),Z334,Z334⟩,⟨(R Z1100 u54 54),(R Z4961 u115 115),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u71 Z2007 71),(R (R Z5840 u114 114) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7094,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4345 u114 114),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1293,Z5226,Z1293,Z1293⟩,⟨Z2207,Z6322,Z2207,Z2207⟩,⟨Z3519,Z7327,Z3519,Z3519⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4686 u114 114) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u96 Z1581 96),(R (R Z5377 u90 90) u115 115),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2463,Z6690,Z2463,Z2463⟩,⟨Z3710,Z7667,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3719,Z7699,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),(R (R Z4701 u115 115) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1640 96),(R (R Z5384 u90 90) u114 114),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6714,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z3882,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z891 84),(R (R Z4853 u12 12) u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5570 u124 124),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2874 u115 115) u120 120),Z6885,(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4111 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1108,Z4969,Z1108,Z1108⟩,⟨(R u71 Z2018 71),(R Z5847 u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3321,Z7139,Z3321,Z3321⟩⟩,⟨⟨Z526,(R Z4352 u115 115),Z526,Z526⟩,⟨Z1313,Z5258,Z1313,Z1313⟩,⟨Z2219,Z6334,Z2219,Z2219⟩,⟨Z3530,Z7371,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3775,Z7831,(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R Z4742 u12 12),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2550 121),Z6759,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z267,(R (R Z3988 u12 12) u90 90),Z267,Z267⟩,⟨(R u84 Z999 84),(R (R Z4883 u12 12) u114 114),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u109 Z1899 109),(R Z5733 u115 115),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u57 Z2947 57),Z6908,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z386,(R Z4231 u114 114),Z386,Z386⟩,⟨(R u7 Z1143 7),(R Z5016 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,Z5974,Z2058,Z2058⟩,⟨Z3378,Z7189,Z3378,Z3378⟩⟩,⟨⟨Z587,(R Z4546 u124 124),Z587,Z587⟩,⟨(R Z1388 u92 92),Z5281,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2245,Z6406,Z2245,Z2245⟩,⟨Z3570,Z7428,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R Z4780 u12 12),Z795,Z795⟩,⟨(R Z1735 u36 36),Z5466,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6792,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z298,(R (R Z4030 u12 12) u115 115),Z298,Z298⟩,⟨Z1049,Z4922,Z1049,Z1049⟩,⟨(R Z1946 u46 46),(R Z5768 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6941,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4286 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,(R Z5047 u115 115),Z1182,Z1182⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6046,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3441,Z7232,Z3441,Z3441⟩⟩,⟨⟨Z628,(R Z4583 u124 124),Z628,Z628⟩,⟨(R Z1470 u61 61),(R Z5317 u90 90),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2291 u124 124),Z6510,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3613,Z7495,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,Z3860,Z88,Z88⟩,⟨(R u65 Z840 65),(R Z4803 u12 12),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1789 u36 36),(R (R Z5494 u114 114) u115 115),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2807 126),Z6851,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4062,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R Z4946 u90 90) u114 114),Z1077,Z1077⟩,⟨Z1977,(R Z5799 u120 120),Z1977,Z1977⟩,⟨(R u28 Z3081 28),Z7031,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z484,(R (R Z4306 u90 90) u124 124),Z484,Z484⟩,⟨(R u57 Z1253 57),(R (R Z5206 u90 90) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u110 110),Z6213,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3473,Z7286,Z3473,Z3473⟩⟩,⟨⟨(R Z674 u46 46),(R Z4654 u115 115),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 Z1519 62),(R (R Z5338 u90 90) u124 124),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u109 Z2428 109),Z6638,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3671,Z7618,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3732,Z7718,(R u1 Z11 1)⟩,⟨(R u7 Z720 7),(R Z4711 u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R (R Z5388 u90 90) u124 124),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R Z2501 u110 110),Z6723,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R Z3911 u90 90),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z932,(R Z4859 u12 12),Z932,Z932⟩,⟨(R u116 (R u100 Z1858 100) 116),(R (R Z5584 u120 120) u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2888,Z6889,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z343 7),(R Z4116 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1121,(R Z4974 u115 115),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3327,Z7157,Z3327,Z3327⟩⟩,⟨⟨Z540,(R Z4364 u124 124),Z540,Z540⟩,⟨(R u28 Z1346 28),(R Z5265 u120 120),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2226,Z6346,Z2226,Z2226⟩,⟨Z3538,Z7383,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3782,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z762,(R Z4747 u12 12),Z762,Z762⟩,⟨(R u65 Z1700 65),Z5420,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2582 u52 52) u54 54),Z6765,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z285,(R Z3992 u12 12),Z285,Z285⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z4887 u12 12) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u109 Z1905 109),(R (R Z5741 u114 114) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u121 Z2952 121),Z6912,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4246 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),Z5022,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,Z5994,Z2071,Z2071⟩,⟨Z3386,Z7197,Z3386,Z3386⟩⟩,⟨⟨(R Z595 u92 92),Z4556,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1392 u92 92),Z5294,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6430,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3585,Z7455,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3829,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z799,(R (R Z4785 u12 12) u90 90),Z799,Z799⟩,⟨(R u100 Z1749 100),(R Z5470 u120 120),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2746,Z6797,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z305 7),(R Z4036 u12 12),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1056,Z4930,Z1056,Z1056⟩,⟨Z1951,(R Z5772 u124 124),Z1951,Z1951⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6976,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z450,(R (R Z4291 u90 90) u114 114),Z450,Z450⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5052 u124 124),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6089,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3447,Z7258,Z3447,Z3447⟩⟩,⟨⟨(R u109 Z635 109),(R Z4597 u114 114),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1485,(R (R Z5322 u90 90) u115 115),Z1485,Z1485⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6522,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3633,Z7540,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z849 65),(R (R Z4808 u12 12) u115 115),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1793 100),(R (R Z5500 u115 115) u120 120),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2826,Z6864,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z327 71),Z4079,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1082,(R (R Z4950 u90 90) u124 124),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R (R Z5805 u114 114) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3201 126),Z7048,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z491 u90 90),Z4329,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u121 Z1277 121),Z5215,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6258,Z2189,Z2189⟩,⟨Z3498,Z7298,Z3498,Z3498⟩⟩,⟨⟨(R Z678 u46 46),(R Z4666 u124 124),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u63 Z1566 63),(R (R Z5368 u90 90) u115 115),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2434,Z6650,Z2434,Z2434⟩,⟨Z3677,Z7626,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,Z7770,(R u1 Z15 1)⟩,⟨Z728,(R (R Z4723 u120 120) u124 124),Z728,Z728⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),(R (R Z5400 u90 90) u120 120),(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R Z2506 u110 110),Z6748,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3974 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),(R Z4864 u12 12),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u100 Z1862 100),(R Z5712 u115 115),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6894,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4194,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1127 u94 94),Z5002,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,(R (R Z5864 u115 115) u124 124),Z2038,Z2038⟩,⟨Z3353,Z7167,Z3353,Z3353⟩⟩,⟨⟨Z573,Z4407,Z573,Z573⟩,⟨Z1358,(R Z5271 u114 114),Z1358,Z1358⟩,⟨Z2236,Z6366,Z2236,Z2236⟩,⟨Z3548,Z7389,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z781 u12 12) u32 32),(R Z4769 u12 12),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1712,(R Z5429 u124 124),Z1712,Z1712⟩,⟨Z2632,Z6773,Z2632,Z2632⟩⟩,⟨⟨Z290,(R Z4012 u12 12),Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z4892 u12 12) u114 114) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u109 Z1914 109),(R Z5748 u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4260 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),(R Z5027 u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),Z6010,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,Z7219,Z3412,Z3412⟩⟩,⟨⟨Z599,(R Z4567 u114 114),Z599,Z599⟩,⟨(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R Z5300 u114 114) u120 120),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1419 u12 12) u20 20) 28) u32 32)⟩,⟨Z2272,Z6450,Z2272,Z2272⟩,⟨Z3594,Z7463,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3833,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z803 96),(R (R Z4792 u12 12) u90 90),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R Z1763 u114 114),(R Z5476 u115 115),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2761,Z6812,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4042 u12 12) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1064,(R Z4934 u120 120),Z1064,Z1064⟩,⟨Z1963,(R Z5779 u115 115),Z1963,Z1963⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7003,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4295 u90 90) u115 115),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u96 Z1222 96),(R Z5197 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2145,Z6150,Z2145,Z2145⟩,⟨Z3455,Z7266,Z3455,Z3455⟩⟩,⟨⟨Z652,Z4607,Z652,Z652⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5329 u90 90),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6581,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3645,Z7553,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3874,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z856 65),(R Z4816 u12 12),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1846 100),Z5533,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2832,Z6869,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z331 71),Z4093,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1090,Z4957,Z1090,Z1090⟩,⟨(R u7 Z1995 7),(R (R Z5814 u120 120) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7068,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),Z4336,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1289 28),(R Z5219 u120 120),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2198,Z6278,Z2198,Z2198⟩,⟨Z3505,Z7306,Z3505,Z3505⟩⟩,⟨⟨Z689,(R (R Z4676 u114 114) u115 115),Z689,Z689⟩,⟨(R u63 Z1572 63),(R Z5373 u90 90),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2454,Z6677,Z2454,Z2454⟩,⟨Z3696,Z7659,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,Z7790,(R u65 Z19 65)⟩,⟨(R u71 Z740 71),(R Z4736 u12 12),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z5405 u90 90) u114 114) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),Z6755,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3984 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z4870 u12 12) u114 114),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1871,(R Z5719 u114 114),Z1871,Z1871⟩,⟨(R u57 Z2940 57),Z6898,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4200,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1135 7),(R Z5009 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),Z5958,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z3372,Z7181,Z3372,Z3372⟩⟩,⟨⟨Z579,(R Z4531 u114 114),Z579,Z579⟩,⟨Z1384,(R Z5275 u124 124),Z1384,Z1384⟩,⟨Z2240,Z6382,Z2240,Z2240⟩,⟨Z3564,Z7416,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z787 96),(R Z4775 u12 12),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1730,(R Z5459 u115 115),Z1730,Z1730⟩,⟨(R Z2637 u52 52),Z6780,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,(R Z4023 u12 12),Z294,Z294⟩,⟨Z1038,(R (R Z4898 u12 12) u120 120),Z1038,Z1038⟩,⟨Z1928,(R Z5756 u115 115),Z1928,Z1928⟩,⟨(R (R u121 Z2964 121) u125 125),Z6937,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4275 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),(R Z5040 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2112 121),Z6026,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3425,Z7223,Z3425,Z3425⟩⟩,⟨⟨Z620,Z4575,Z620,Z620⟩,⟨Z1459,(R Z5308 u124 124),Z1459,Z1459⟩,⟨(R u100 Z2279 100),Z6478,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3608,Z7476,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4796 u12 12) u90 90) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1779,(R Z5489 u115 115),Z1779,Z1779⟩,⟨(R Z2769 u125 125),Z6823,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4055,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1073,(R Z4941 u90 90),Z1073,Z1073⟩,⟨(R Z1972 u110 110),(R Z5784 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z3033 57),Z7022,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4300 u90 90),Z473,Z473⟩,⟨(R u57 Z1242 57),(R (R Z5202 u90 90) u114 114),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2161 u46 46),Z6190,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3469,Z7277,Z3469,Z3469⟩⟩,⟨⟨Z657,(R Z4616 u124 124),Z657,Z657⟩,⟨(R u62 Z1507 62),(R (R Z5334 u90 90) u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u63 Z2411 63),Z6625,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3661,Z7599,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3878,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z883,(R (R Z4821 u12 12) u115 115),Z883,Z883⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5549 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨Z2838,Z6875,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z335 7),(R Z4102 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1101 u54 54),Z4962,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u71 Z2010 71),(R (R Z5841 u114 114) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u96 Z3306 96) 126),Z7101,(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z519,(R Z4346 u114 114),Z519,Z519⟩,⟨(R u28 Z1299 28),Z5228,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2209,Z6325,Z2209,Z2209⟩,⟨Z3521,Z7337,Z3521,Z3521⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4687 u114 114) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u96 Z1582 96),(R Z5378 u90 90),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2472,Z6698,Z2472,Z2472⟩,⟨Z3712,Z7673,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3722,Z7706,(R u1 Z5 1)⟩,⟨(R u7 Z714 7),(R (R Z4702 u115 115) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1641 96),(R (R Z5385 u90 90) u115 115),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨Z2485,Z6717,Z2485,Z2485⟩⟩,⟨⟨(R u84 Z184 84),Z3883,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z902 84),(R (R Z4854 u12 12) u115 115),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1855 100),(R (R Z5575 u114 114) u124 124),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R Z2875 u120 120) u127 127),Z6886,(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4113 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1112,Z4970,Z1112,Z1112⟩,⟨(R u71 Z2019 71),(R Z5848 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3322,Z7144,Z3322,Z3322⟩⟩,⟨⟨Z529,(R Z4361 u124 124),Z529,Z529⟩,⟨Z1341,Z5259,Z1341,Z1341⟩,⟨Z2220,Z6337,Z2220,Z2220⟩,⟨Z3531,Z7377,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3776,Z7845,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R Z4744 u12 12),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R Z5412 u90 90) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2551 121),Z6761,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z268,(R Z3989 u12 12),Z268,Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z4884 u12 12) u115 115),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1900,(R Z5735 u120 120),Z1900,Z1900⟩,⟨(R (R u57 Z2948 57) u61 61),Z6909,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z387,(R Z4235 u115 115),Z387,Z387⟩,⟨(R u7 Z1145 7),Z5017,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2061 100),Z5978,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z3382,Z7193,Z3382,Z3382⟩⟩,⟨⟨Z590,(R Z4547 u124 124),Z590,Z590⟩,⟨(R Z1389 u92 92),(R Z5283 u124 124),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2248,Z6414,Z2248,Z2248⟩,⟨Z3581,Z7429,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z796 96),(R (R Z4781 u12 12) u120 120),(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u100 Z1739 100),(R Z5467 u114 114),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6793,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4031 u12 12) u115 115),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1051,Z4923,Z1051,Z1051⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5769 u115 115),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6945,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z436,(R Z4287 u90 90),Z436,Z436⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z5048 u115 115) u120 120),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z6054,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3443,Z7233,Z3443,Z3443⟩⟩,⟨⟨(R u109 Z629 109),(R Z4584 u124 124),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1471 u61 61),(R Z5318 u90 90),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u109 Z2332 109),Z6514,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3620,Z7506,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z843 65),(R Z4804 u12 12),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1790 u36 36),(R (R Z5496 u114 114) u120 120),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2818 126),Z6857,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4064,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1078,(R (R Z4947 u90 90) u115 115),Z1078,Z1078⟩,⟨(R u7 Z1981 7),(R Z5800 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7040,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4307 u90 90) u124 124),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u57 Z1254 57),Z5208,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2186,Z6218,Z2186,Z2186⟩,⟨Z3475,Z7287,Z3475,Z3475⟩⟩,⟨⟨(R Z675 u46 46),(R Z4655 u115 115),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u62 Z1520 62),(R Z5363 u90 90),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u109 Z2429 109),Z6641,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3672,Z7619,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z7719,(R u1 Z12 1)⟩,⟨(R u7 Z722 7),(R Z4715 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R (R Z5397 u90 90) u114 114),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨(R Z2502 u110 110),Z6725,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨Z194,Z3947,Z194,Z194⟩,⟨Z935,(R Z4861 u12 12),Z935,Z935⟩,⟨(R u100 Z1859 100),Z5708,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6890,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4189 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1123 u94 94),Z4975,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2030,(R (R Z5857 u114 114) u120 120),Z2030,Z2030⟩,⟨Z3335,Z7158,Z3335,Z3335⟩⟩,⟨⟨Z541,Z4394,Z541,Z541⟩,⟨(R u28 Z1347 28),(R Z5266 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2228,Z6350,Z2228,Z2228⟩,⟨Z3545,Z7384,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3783,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z773,(R (R Z4748 u12 12) u120 120),Z773,Z773⟩,⟨(R u65 Z1701 65),Z5421,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u54 54),Z6766,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z287,(R Z3996 u12 12),Z287,Z287⟩,⟨(R u84 Z1008 84),(R (R (R Z4889 u12 12) u114 114) u115 115),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u109 Z1908 109),(R Z5743 u115 115),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u121 Z2953 121),Z6916,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4247 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1151,(R Z5023 u114 114),Z1151,Z1151⟩,⟨(R u100 Z2074 100),Z5998,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z3388,Z7201,Z3388,Z3388⟩⟩,⟨⟨(R Z596 u92 92),Z4562,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u28 Z1398 28),(R Z5295 u120 120),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6434,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3589,Z7456,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z800 96),(R (R Z4788 u12 12) u90 90),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1751 100),(R Z5471 u124 124),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2755,Z6800,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4038 u12 12) u120 120),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1058,(R Z4931 u114 114),Z1058,Z1058⟩,⟨Z1954,(R (R Z5774 u114 114) u115 115),Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z6986,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R (R Z4292 u90 90) u114 114),Z459,Z459⟩,⟨(R u96 Z1210 96),(R (R Z5054 u120 120) u124 124),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2136,Z6122,Z2136,Z2136⟩,⟨Z3449,Z7259,Z3449,Z3449⟩⟩,⟨⟨(R u109 Z641 109),(R Z4599 u114 114),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1487,(R Z5323 u90 90),Z1487,Z1487⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6530,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3635,Z7541,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3866,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z851 65),(R Z4809 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1796 100),(R (R Z5501 u115 115) u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2827 63),Z6865,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4081,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1084,Z4952,Z1084,Z1084⟩,⟨(R u7 Z1990 7),(R Z5807 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3204 126),Z7050,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z492 u90 90),Z4330,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u121 Z1279 121),(R Z5216 u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z6269,Z2191,Z2191⟩,⟨Z3500,Z7300,Z3500,Z3500⟩⟩,⟨⟨Z679,(R Z4667 u124 124),Z679,Z679⟩,⟨(R u63 Z1568 63),(R Z5369 u90 90),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u109 Z2438 109),Z6653,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3679,Z7627,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3758,Z7782,(R u1 Z16 1)⟩,⟨(R u71 Z733 71),(R (R Z4724 u120 120) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1659,(R (R Z5401 u90 90) u124 124),Z1659,Z1659⟩,⟨Z2507,Z6749,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3975 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z4865 u12 12) u120 120),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5714 u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2933 57),Z6895,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4195,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1128 u94 94),(R Z5006 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,(R (R (R Z5866 u115 115) u120 120) u124 124),Z2044,Z2044⟩,⟨Z3355,Z7169,Z3355,Z3355⟩⟩,⟨⟨Z574,(R Z4414 u124 124),Z574,Z574⟩,⟨Z1378,(R Z5272 u115 115),Z1378,Z1378⟩,⟨Z2237,Z6370,Z2237,Z2237⟩,⟨Z3550,Z7405,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z783 u12 12) u32 32),(R Z4770 u12 12),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1717,Z5454,Z1717,Z1717⟩,⟨Z2633,Z6774,Z2633,Z2633⟩⟩,⟨⟨Z291,(R Z4014 u12 12),Z291,Z291⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z4894 u12 12) u115 115),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1920,(R (R Z5750 u120 120) u124 124),Z1920,Z1920⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4269 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),(R Z5036 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z6014,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3413,Z7220,Z3413,Z3413⟩⟩,⟨⟨Z602,(R Z4568 u114 114),Z602,Z602⟩,⟨(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R Z5301 u114 114) u124 124),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1420 u12 12) u20 20) 28) u32 32)⟩,⟨(R u100 Z2273 100),Z6469,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3595,Z7468,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3835,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z804 96),(R (R (R Z4793 u12 12) u90 90) u114 114),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1765,Z5477,Z1765,Z1765⟩,⟨Z2764,Z6813,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4043 u12 12) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1067,(R Z4935 u124 124),Z1067,Z1067⟩,⟨Z1966,(R (R Z5780 u115 115) u120 120),Z1966,Z1966⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7011,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4296 u90 90) u115 115),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5198 u90 90),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨Z2151,Z6166,Z2151,Z2151⟩,⟨Z3456,Z7267,Z3456,Z3456⟩⟩,⟨⟨Z653,(R Z4610 u120 120),Z653,Z653⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5330 u90 90),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2401,Z6586,Z2401,Z2401⟩,⟨Z3647,Z7572,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨Z859,(R Z4817 u12 12),Z859,Z859⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5540 u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u63 Z2833 63),Z6870,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z332 71),Z4094,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1093,Z4959,Z1093,Z1093⟩,⟨(R u7 Z1996 7),(R (R Z5838 u114 114) u115 115),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7076,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),Z4342,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1290 28),(R Z5220 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2200,Z6294,Z2200,Z2200⟩,⟨Z3506,Z7314,Z3506,Z3506⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4679 u114 114),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1574 u32 32),(R Z5375 u90 90),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2459,Z6685,Z2459,Z2459⟩,⟨Z3707,Z7661,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7798,(R u65 Z20 65)⟩,⟨(R u71 Z742 71),(R Z4737 u12 12),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z5406 u90 90) u114 114) u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2516 57),Z6756,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3985 u12 12) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z4871 u12 12) u115 115),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1893 u45 45),(R Z5720 u115 115),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z2941 57),Z6900,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4211,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1137 7),(R Z5010 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),Z5962,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3373,Z7182,Z3373,Z3373⟩⟩,⟨⟨Z581,(R Z4535 u115 115),Z581,Z581⟩,⟨Z1385,Z5278,Z1385,Z1385⟩,⟨Z2241,Z6386,Z2241,Z2241⟩,⟨Z3566,Z7417,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u96 Z790 96),(R Z4777 u12 12),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1732,(R Z5461 u120 120),Z1732,Z1732⟩,⟨Z2639,Z6784,Z2639,Z2639⟩⟩,⟨⟨Z295,(R (R Z4026 u12 12) u114 114),Z295,Z295⟩,⟨Z1044,(R (R Z4899 u12 12) u124 124),Z1044,Z1044⟩,⟨Z1931,Z5757,Z1931,Z1931⟩,⟨Z2965,Z6938,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z427 65),(R Z4278 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),(R Z5043 u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6029,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3427,Z7224,Z3427,Z3427⟩⟩,⟨⟨(R Z621 u45 45),(R Z4579 u120 120),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1461,(R (R Z5310 u120 120) u124 124),Z1461,Z1461⟩,⟨Z2281,Z6498,Z2281,Z2281⟩,⟨Z3609,Z7478,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4797 u12 12) u90 90) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1782,Z5490,Z1782,Z1782⟩,⟨(R Z2770 u125 125),Z6833,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4056,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1074,(R Z4942 u90 90),Z1074,Z1074⟩,⟨(R Z1974 u110 110),(R (R Z5786 u120 120) u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3034 57),Z7024,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z477,(R (R Z4302 u90 90) u120 120),Z477,Z477⟩,⟨(R u57 Z1244 57),(R (R Z5203 u90 90) u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2162 u46 46),Z6198,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3470,Z7278,Z3470,Z3470⟩⟩,⟨⟨Z658,(R Z4650 u114 114),Z658,Z658⟩,⟨(R u62 Z1509 62),(R (R Z5335 u90 90) u115 115),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u63 Z2418 63),Z6626,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3663,Z7606,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3879,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z884,(R (R Z4824 u12 12) u124 124),Z884,Z884⟩,⟨(R u100 Z1851 100),Z5552,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2842 63),Z6877,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4103 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1102 u54 54),(R Z4963 u120 120),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u71 Z2012 71),(R Z5843 u115 115),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3317,Z7112,Z3317,Z3317⟩⟩,⟨⟨Z522,(R Z4347 u114 114),Z522,Z522⟩,⟨(R u28 Z1300 28),Z5231,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2210,Z6326,Z2210,Z2210⟩,⟨Z3522,Z7338,Z3522,Z3522⟩⟩,⟨⟨Z705,(R (R Z4688 u114 114) u124 124),Z705,Z705⟩,⟨(R u96 Z1584 96),(R (R Z5379 u90 90) u120 120),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6705,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3713,Z7674,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3727,Z7707,(R u1 Z6 1)⟩,⟨(R u7 Z716 7),(R (R Z4703 u115 115) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 Z1642 96),(R Z5386 u90 90),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2487,Z6719,Z2487,Z2487⟩⟩,⟨⟨(R u100 Z185 100),Z3884,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z915 u90 90) u114 114),(R (R Z4856 u12 12) u120 120),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5579 u115 115) u124 124),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),Z6887,(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4114 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,Z4972,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R (R Z5850 u120 120) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z7146,Z3325,Z3325⟩⟩,⟨⟨Z535,(R Z4362 u124 124),Z535,Z535⟩,⟨(R u28 Z1342 28),Z5261,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2222,Z6338,Z2222,Z2222⟩,⟨Z3533,Z7378,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3778,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),(R (R Z4745 u12 12) u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R Z5413 u90 90) u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2570,Z6763,Z2570,Z2570⟩⟩,⟨⟨Z269,(R Z3990 u12 12),Z269,Z269⟩,⟨(R u84 Z1002 84),(R Z4885 u12 12),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u109 Z1902 109),(R Z5736 u124 124),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 Z2949 121),Z6910,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4239,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5018 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2067 100),Z5982,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z3384,Z7195,Z3384,Z3384⟩⟩,⟨⟨(R Z593 u92 92),(R Z4548 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R Z1390 u92 92),(R Z5292 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2254,Z6418,Z2254,Z2254⟩,⟨Z3582,Z7438,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3827,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z797,(R (R Z4782 u12 12) u124 124),Z797,Z797⟩,⟨(R u100 Z1740 100),(R Z5468 u115 115),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6794,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4034 u12 12),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1053,Z4926,Z1053,Z1053⟩,⟨(R (R Z1949 u46 46) u54 54),Z5770,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6953,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4289 u90 90) u114 114),Z440,Z440⟩,⟨(R (R Z1204 u20 20) u32 32),(R (R Z5049 u115 115) u124 124),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z6058,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3445,Z7241,Z3445,Z3445⟩⟩,⟨⟨Z631,Z4594,Z631,Z631⟩,⟨(R Z1472 u61 61),(R Z5320 u90 90),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u109 Z2334 109),Z6518,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3627,Z7516,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z845 65),(R Z4806 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1791,(R (R Z5497 u114 114) u124 124),Z1791,Z1791⟩,⟨(R (R Z2821 u114 114) u120 120),Z6862,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4065,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z4948 u90 90),Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R (R Z5802 u114 114) u115 115),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z7046,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4308 u90 90) u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u121 Z1274 121),Z5211,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2187 u110 110),Z6238,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3489,Z7293,Z3489,Z3489⟩⟩,⟨⟨(R Z676 u46 46),Z4659,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1553,(R Z5366 u90 90),Z1553,Z1553⟩,⟨(R u109 Z2431 109),Z6642,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3674,Z7620,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3754,Z7720,(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R Z4716 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R Z5398 u90 90) u115 115),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨(R Z2503 u110 110),Z6742,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3955 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4862 u12 12) u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5710,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6892,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4191 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1124 u94 94),(R Z4976 u120 120),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2032,(R (R Z5858 u114 114) u124 124),Z2032,Z2032⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨Z544,(R Z4400 u114 114),Z544,Z544⟩,⟨(R u28 Z1349 28),Z5268,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2232,Z6354,Z2232,Z2232⟩,⟨Z3546,Z7385,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3784,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z779 u12 12) u32 32),(R (R Z4749 u12 12) u124 124),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1704 65),Z5424,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6770,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z288,(R Z4010 u12 12),Z288,Z288⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z4890 u12 12) u114 114),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1909,(R (R Z5745 u115 115) u124 124),Z1909,Z1909⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4248 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1158 71),(R Z5024 u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2080 u120 120),Z6002,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3390,Z7208,Z3390,Z3390⟩⟩,⟨⟨(R Z597 u92 92),Z4563,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R Z5296 u124 124),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32),(R (R u28 (R (R Z1415 u12 12) u20 20) 28) u32 32)⟩,⟨Z2269,Z6438,Z2269,Z2269⟩,⟨Z3591,Z7460,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3831,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u96 Z801 96),(R (R Z4789 u12 12) u90 90),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1753 100),Z5474,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2757,Z6801,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4039 u12 12) u120 120),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1060,(R Z4932 u115 115),Z1060,Z1060⟩,⟨Z1957,(R (R Z5776 u114 114) u120 120),Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z6987,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z460,(R (R Z4293 u90 90) u115 115),Z460,Z460⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5193 u90 90),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z2138,Z6126,Z2138,Z2138⟩,⟨Z3451,Z7260,Z3451,Z3451⟩⟩,⟨⟨(R u109 Z644 109),(R Z4602 u115 115),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1490,(R (R Z5324 u90 90) u120 120),Z1490,Z1490⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6577,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3642,Z7546,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3868,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z4810 u12 12) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1817 u115 115),(R Z5504 u124 124),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u63 Z2830 63),Z6866,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4083,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1087,Z4955,Z1087,Z1087⟩,⟨(R u7 Z1992 7),(R (R Z5809 u115 115) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7054,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z493,Z4332,Z493,Z493⟩,⟨(R u121 Z1280 121),(R Z5217 u115 115),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z6270,Z2194,Z2194⟩,⟨Z3501,Z7301,Z3501,Z3501⟩⟩,⟨⟨Z680,(R Z4668 u124 124),Z680,Z680⟩,⟨(R u63 Z1569 63),(R (R Z5370 u90 90) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u109 Z2440 109),Z6661,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3689,Z7637,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3759,Z7783,(R u1 Z17 1)⟩,⟨(R u71 Z736 71),(R Z4734 u12 12),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5403 u90 90) u114 114) u115 115),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6750,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3976 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z943,(R (R Z4866 u12 12) u124 124),Z943,Z943⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z5715 u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z2935 57),Z6896,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4196,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1129,(R Z5007 u115 115),Z1129,Z1129⟩,⟨Z2045,(R (R Z5869 u120 120) u124 124),Z2045,Z2045⟩,⟨Z3357,Z7173,Z3357,Z3357⟩⟩,⟨⟨Z576,(R Z4415 u124 124),Z576,Z576⟩,⟨Z1379,Z5273,Z1379,Z1379⟩,⟨Z2238,Z6374,Z2238,Z2238⟩,⟨Z3551,Z7411,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z784 u12 12) u32 32),(R Z4773 u12 12),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨Z1720,Z5457,Z1720,Z1720⟩,⟨(R Z2634 u52 52),Z6776,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,(R Z4021 u12 12),Z292,Z292⟩,⟨Z1023,(R (R (R Z4895 u12 12) u115 115) u120 120),Z1023,Z1023⟩,⟨Z1924,Z5754,Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z6932,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4271 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),(R Z5037 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z6017,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3422,Z7221,Z3422,Z3422⟩⟩,⟨⟨Z605,(R Z4569 u115 115),Z605,Z605⟩,⟨Z1447,(R Z5303 u115 115),Z1447,Z1447⟩,⟨Z2275,Z6470,Z2275,Z2275⟩,⟨Z3596,Z7469,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3837,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z806,(R (R (R Z4794 u12 12) u90 90) u115 115),Z806,Z806⟩,⟨Z1776,(R Z5479 u124 124),Z1776,Z1776⟩,⟨(R Z2766 u125 125),Z6817,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4044 u12 12) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1070,(R Z4937 u90 90),Z1070,Z1070⟩,⟨Z1969,(R (R Z5781 u115 115) u124 124),Z1969,Z1969⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7016,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z467,(R Z4298 u90 90),Z467,Z467⟩,⟨Z1235,(R Z5199 u90 90),Z1235,Z1235⟩,⟨(R Z2157 u46 46),Z6178,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,Z7273,Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z4614 u124 124),Z654,Z654⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5331 u90 90),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 Z2407 63),Z6602,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3649,Z7582,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3876,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z864,(R Z4819 u12 12),Z864,Z864⟩,⟨(R u100 Z1848 100),Z5542,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u63 Z2834 63),Z6871,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z333 71),Z4095,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1098 u54 54),(R Z4960 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u7 Z1997 7),(R Z5839 u114 114),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7089,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),Z4344,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1291 28),Z5225,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2204,Z6298,Z2204,Z2204⟩,⟨Z3517,Z7326,Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4683 u114 114) u120 120),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u96 Z1580 96),(R (R Z5376 u90 90) u114 114),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2461,Z6686,Z2461,Z2461⟩,⟨Z3708,Z7662,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,Z7818,(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R Z4740 u12 12),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,(R (R Z5408 u90 90) u115 115),Z1680,Z1680⟩,⟨(R u57 Z2518 57),Z6757,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z247,(R (R Z3986 u12 12) u90 90),Z247,Z247⟩,⟨(R Z969 u115 115),(R (R Z4873 u12 12) u120 120),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1894,(R Z5723 u124 124),Z1894,Z1894⟩,⟨(R u57 Z2945 57),Z6902,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4215,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1139 7),Z5012,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2055 u36 36),Z5966,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z3375,Z7183,Z3375,Z3375⟩⟩,⟨⟨Z583,Z4539,Z583,Z583⟩,⟨Z1386,(R Z5279 u114 114),Z1386,Z1386⟩,⟨Z2242,Z6390,Z2242,Z2242⟩,⟨Z3568,Z7418,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3808,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z791,(R (R Z4778 u12 12) u114 114),Z791,Z791⟩,⟨(R Z1733 u36 36),(R Z5462 u124 124),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2719,Z6786,Z2719,Z2719⟩⟩,⟨⟨Z296,(R (R Z4027 u12 12) u114 114),Z296,Z296⟩,⟨Z1046,(R (R (R Z4901 u12 12) u120 120) u124 124),Z1046,Z1046⟩,⟨Z1937,(R Z5758 u120 120),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6939,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4279 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),(R (R Z5044 u114 114) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6030,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7226,Z3428,Z3428⟩⟩,⟨⟨(R Z623 u45 45),(R Z4581 u124 124),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1464,(R Z5313 u90 90),Z1464,Z1464⟩,⟨(R u100 Z2283 100),Z6502,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3610,Z7482,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3858,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u1 Z819 1),(R Z4799 u12 12),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1787 u36 36),(R Z5491 u120 120),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2771 u125 125),Z6849,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4059 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,(R Z4943 u90 90),Z1075,Z1075⟩,⟨(R Z1975 u110 110),(R Z5796 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3060 121),Z7026,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z479,(R (R Z4303 u90 90) u120 120),Z479,Z479⟩,⟨(R u57 Z1245 57),(R Z5204 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2171,Z6209,Z2171,Z2171⟩,⟨Z3471,Z7282,Z3471,Z3471⟩⟩,⟨⟨Z663,(R Z4651 u114 114),Z663,Z663⟩,⟨(R u62 Z1510 62),(R Z5336 u90 90),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u63 Z2420 63),Z6633,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3665,Z7607,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3880,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z885 u20 20),(R Z4849 u12 12),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5557 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),Z6878,(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z337 7),Z4105,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1103,(R Z4964 u124 124),Z1103,Z1103⟩,⟨(R u71 Z2013 71),(R (R Z5844 u115 115) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨Z523,(R Z4350 u115 115),Z523,Z523⟩,⟨(R u28 Z1302 28),(R Z5232 u120 120),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2212,Z6329,Z2212,Z2212⟩,⟨Z3524,Z7347,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R Z4695 u115 115),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1585 96),(R (R Z5380 u90 90) u124 124),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6706,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3716,Z7675,Z3716,Z3716⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38933 ok38933)
