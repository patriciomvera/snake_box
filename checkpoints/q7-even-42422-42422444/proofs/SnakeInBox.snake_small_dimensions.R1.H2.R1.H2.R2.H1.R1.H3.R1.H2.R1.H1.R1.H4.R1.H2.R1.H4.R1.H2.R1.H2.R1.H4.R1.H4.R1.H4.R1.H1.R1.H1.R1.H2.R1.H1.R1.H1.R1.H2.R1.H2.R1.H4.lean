import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s31325 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 57349) (lf 57349)) (node (lf 106113677910173) (lf 8265123215508996046876) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 882806691161735176) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526599) (lf 891817186803892286) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 109960357789828) (lf 102258474024971) (lf 109960357789828) (lf 109960357789828)) (node (lf 90673421238059478307651596) (lf 7822338316140471222316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7449731143) (lf 7969759128750899150860) (lf 7449731143) (lf 7449731143)) (lf 1648378493358686254)) (node (node (lf 9731940489) (lf 14630871130) (lf 9731940489) (lf 9731940489)) (node (lf 12416508055) (lf 8486421118188385828936) (lf 12416508055) (lf 12416508055)) (node (lf 122060287918230) (lf 882787995705966614) (lf 122060287918230) (lf 122060287918230)) (lf 17248952513)) (node (node (lf 120409073868947) (lf 14227767320) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 131956831289446) (lf 13624713411) (lf 13624713411)) (node (lf 14832803997) (lf 792724800862027814) (lf 14832803997) (lf 14832803997)) (lf 3391789))) (node (node (node (lf 1204359) (lf 3441009) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 12885426216) (lf 1400995) (lf 1400995)) (node (lf 118760746303624) (lf 891787499989942280) (lf 118760746303624) (lf 118760746303624)) (node (lf 66527500754985) (lf 8781650087062056714310) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112709673787525) (lf 954857684640038923) (lf 112709673787525) (lf 112709673787525)) (node (lf 3154468903) (lf 8855464070661142249516) (lf 3154468903) (lf 3154468903)) (node (lf 53331750363153) (lf 891789699013197836) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107185)) (node (node (lf 14161240211) (lf 1117019160485757030) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 8412670172889455689804) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691900403601361141784) (lf 765696604417376282) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195149)) (node (node (lf 85837127663781805736230924) (lf 1080949679992406044) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 112713432342723) (lf 96765278486576) (lf 112713432342723) (lf 112713432342723)) (node (lf 1008928926708908190) (lf 891803992664358950) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881))) (node (node (node (lf 9463472261) (lf 3473789) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794660253702) (lf 1117009263874179112) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921869) (lf 828743704692031500) (lf 44535388921869) (lf 44535388921869)) (lf 16040878283)) (node (node (lf 385035) (lf 918844284206678088) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 119859250413626) (lf 1450033) (lf 1450033)) (node (lf 14698569923) (lf 6125039689778361270292) (lf 14698569923) (lf 14698569923)) (lf 1851602)) (node (node (lf 10256524826167014998022) (lf 1026906483658555416) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106115691405487) (lf 126457528238156) (lf 106115691405487) (lf 106115691405487)) (node (lf 122610379350219) (lf 1071941381092147226) (lf 122610379350219) (lf 122610379350219)) (lf 3293463)) (node (node (lf 1302559) (lf 7379535384781250838556) (lf 1302559) (lf 1302559)) (node (lf 7822338331541218279556) (lf 6493920521460625080328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1153045214564942040) (lf 7305793455477668479024) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3440973))) (node (node (node (lf 1237127) (lf 123154631229464) (lf 1237127) (lf 1237127)) (node (lf 10994520702000933650442) (lf 16643981352) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 6272586616372495335436) (lf 130305886822541) (lf 130305886822541)) (lf 1974509)) (node (node (lf 1695879) (lf 1080976069815566412) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 116561118134336) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573217476) (lf 972858889278717972) (lf 990910679573217476) (lf 990910679573217476)) (lf 1007675)) (node (node (lf 10330573015638421454868) (lf 900825483422728216) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 141300197744817) (lf 125358956118106) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869901) (lf 7305793446681575456800) (lf 6241869901) (lf 6241869901)) (lf 3178785)) (node (node (lf 12819095707) (lf 7527172387765978988572) (lf 12819095707) (lf 12819095707)) (node (lf 15503777987) (lf 6493974564656153624584) (lf 15503777987) (lf 15503777987)) (node (lf 1859747) (lf 107764488208452) (lf 1859747) (lf 1859747)) (lf 3227993)))) (node (node (node (node (lf 548869) (lf 3457381) (lf 548869) (lf 548869)) (node (lf 123705863938193) (lf 8412724189696705167388) (lf 123705863938193) (lf 123705863938193)) (node (lf 57730333810761) (lf 7305766411889671651336) (lf 57730333810761) (lf 57730333810761)) (node (lf 130857387704518) (lf 972885277557784644) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 221195) (lf 125353654517800) (lf 221195) (lf 221195)) (node (lf 97318390292621) (lf 9150503889449974857772) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714443) (lf 8191147079233580695564) (lf 16040714443) (lf 16040714443)) (lf 132507192058063)) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 12752191638) (lf 116561655005256) (lf 12752191638) (lf 12752191638)) (node (lf 1777753) (lf 8191246163922941165590) (lf 1777753) (lf 1777753)) (lf 3318163)) (node (node (lf 8043618171440365453450) (lf 1035951066443415576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14161600707) (lf 666609718919331852) (lf 14161600707) (lf 14161600707)) (node (lf 53332690034719) (lf 909828290939273254) (lf 53332690034719) (lf 53332690034719)) (lf 3244337))) (node (node (node (lf 1335435) (lf 3408249) (lf 1335435) (lf 1335435)) (node (lf 15235113123) (lf 1026930672914726952) (lf 15235113123) (lf 15235113123)) (node (lf 12175202411205714526218) (lf 999873890375827464) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129454227497) (lf 1071975465952673872) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 95118293049477) (lf 1080958476085460999) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 9150666019036560490540) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 909804097522712588) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507124990128)) (node (node (lf 10182728842672787832836) (lf 1117024658043895920) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4094124077) (lf 116561923440716) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 8781415875692177211418) (lf 16711885013) (lf 16711885013)) (lf 3326221)) (node (node (lf 86322065875085) (lf 7084324429206577840156) (lf 86322065875085) (lf 86322065875085)) (node (lf 125907840311491) (lf 5460866824533992112136) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332689952801) (lf 8781650069469870669862) (lf 53332689952801) (lf 53332689952801)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 9059893259) (lf 10000375941) (lf 10000375941)) (node (lf 1035923583015338118) (lf 1035951066443415592) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 7453151215494289850380) (lf 51132458639373) (lf 51132458639373)) (lf 130857723248842)) (node (node (lf 647215) (lf 1026930675263766600) (lf 647215) (lf 647215)) (node (lf 62126769446959) (lf 136351925076026) (lf 62126769446959) (lf 62126769446959)) (node (lf 48933972254741) (lf 6494001592850987663380) (lf 48933972254741) (lf 48933972254741)) (lf 8121147495)) (node (node (lf 1237139) (lf 123151745089560) (lf 1237139) (lf 1237139)) (node (lf 12819325103) (lf 8412697198885266473044) (lf 12819325103) (lf 12819325103)) (node (lf 122610245066955) (lf 828753601639006240) (lf 122610245066955) (lf 122610245066955)) (lf 3522841)) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172896167501956) (lf 666607518621007880) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1153045214430691488) (lf 891809490222497840) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 131948911722507) (lf 22541666164741) (lf 22541666164741)) (node (lf 11611234467) (lf 102266124582956) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464460) (lf 693631313797922828) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175177957)) (node (node (lf 7600842271574581133446) (lf 1026937272333533268) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 8855446067257749012544) (lf 132503030833297) (lf 132503030833297)) (node (lf 990910679573102740) (lf 6125039690877872898070) (lf 990910679573102740) (lf 990910679573102740)) (lf 893021)) (node (node (lf 50031738724379) (lf 1080969471201902616) (lf 50031738724379) (lf 50031738724379)) (node (lf 141300197695649) (lf 125359358771296) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510321693) (lf 7969885240535582031904) (lf 6510321693) (lf 6510321693)) (lf 3326241)) (node (node (lf 14966841503) (lf 9150485866255372320796) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 8191075019440519381000) (lf 44535120453701) (lf 44535120453701)) (node (lf 13134604255219359170628) (lf 108864000032838) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3391835)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 1008894837821505680) (lf 126454307012636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 119310502125765) (lf 7453367386077380771848) (lf 119310502125765) (lf 119310502125765)) (node (lf 1071983720075411622) (lf 999906876395864132) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1269899) (lf 131950724382760) (lf 1269899) (lf 1269899)) (node (lf 130304007577741) (lf 8412670155297269645356) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412365) (lf 101164465651724) (lf 53331750412365) (lf 53331750412365)) (lf 1974385)) (node (node (lf 1543675923) (lf 1080989263955099748) (lf 1543675923) (lf 1543675923)) (node (lf 2039993) (lf 8855464086054305038408) (lf 2039993) (lf 2039993)) (node (lf 66526426865737) (lf 972859989864153110) (lf 66526426865737) (lf 66526426865737)) (lf 3514795)) (node (node (lf 18143888236557) (lf 1080989262411497496) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 909804098797781004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1576312102422429726) (lf 101166210678822) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3244351))) (node (node (node (lf 1597603) (lf 3506553) (lf 1597603) (lf 1597603)) (node (lf 1876141) (lf 13422362664) (lf 1876141) (lf 1876141)) (node (lf 120410282221763) (lf 999873891047030792) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642313) (lf 999917871512141912) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 6346382602072256233604) (lf 11543863340) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819243183) (lf 8412580091001303466042) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 1071933684510752780) (lf 5704933443) (lf 5704933443)) (lf 1007735)) (node (node (lf 14295408787) (lf 16643981319) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 8412724216084984234060) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 909828290133966874) (lf 123709622493385) (lf 123709622493385)) (lf 3260687)) (node (node (lf 121506840682645) (lf 8043555121041219354652) (lf 121506840682645) (lf 121506840682645)) (node (lf 112713432342661) (lf 7231754255613330292744) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944727638820388896) (lf 93465468338218) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260743))) (node (node (node (lf 13221666949) (lf 94560952975371) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128457) (lf 1080989262411497512) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939107644646129676) (lf 666609717644263436) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 130857051963562)) (node (node (lf 1302673) (lf 1117002667811340360) (lf 1302673) (lf 1302673)) (node (lf 35737416572945) (lf 9150485886046581620800) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400518164) (lf 891813891221798932) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1693419988264583256)) (node (node (lf 48929945346069) (lf 1008900880973791256) (lf 48929945346069) (lf 48929945346069)) (node (lf 35738356162593) (lf 8486511196778003169364) (lf 35738356162593) (lf 35738356162593)) (node (lf 999920078253867210) (lf 828759099197227040) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083)) (node (node (lf 4228112407) (lf 7822284264148849655836) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 7305586267904576503816) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15504023779) (lf 96764003221552) (lf 15504023779) (lf 15504023779)) (lf 3342673))) (node (node (node (lf 79790579942186610048679940) (lf 774704900767711243) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550791339) (lf 8486367059599694495788) (lf 12550791339) (lf 12550791339)) (node (lf 5436465227) (lf 720652913172807692) (lf 5436465227) (lf 5436465227)) (lf 15906676909)) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 125357211287616) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14967054535) (lf 720658410730946582) (lf 14967054535) (lf 14967054535)) (lf 2105581)) (node (node (lf 87421711769747) (lf 13422362648) (lf 87421711769747) (lf 87421711769747)) (node (lf 1153027620231119008) (lf 136354475212896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15101305051) (lf 1071944679627030560) (lf 15101305051) (lf 15101305051)) (lf 3260711)) (node (node (lf 53330676293661) (lf 8265060165114212745244) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 7305658325498614562824) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906676933) (lf 122058139484240) (lf 15906676933) (lf 15906676933)) (lf 3162463)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062800) (lf 11543085096) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118760746303684) (lf 7453376393276635529224) (lf 118760746303684) (lf 118760746303684)) (node (lf 57731273498665) (lf 999907975236288582) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 42334217805837) (lf 327691) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 119858310889516) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 7453367388276404027404) (lf 53331750395977) (lf 53331750395977)) (lf 62129454063665)) (node (node (lf 10403094675) (lf 15301640203) (lf 10403094675) (lf 10403094675)) (node (lf 94905178115550791936065562) (lf 126457259802696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332287234073) (lf 828753601236353050) (lf 53332287234073) (lf 53332287234073)) (lf 3260681)) (node (node (lf 51129505521677) (lf 16643981336) (lf 51129505521677) (lf 51129505521677)) (node (lf 55531042054213) (lf 792721503602212896) (lf 55531042054213) (lf 55531042054213)) (node (lf 15101321423) (lf 882796791798988838) (lf 15101321423) (lf 15101321423)) (lf 3408193))) (node (node (node (lf 1409359877) (lf 3375485) (lf 1409359877) (lf 1409359877)) (node (lf 56628003282983) (lf 1080976068271767592) (lf 56628003282983) (lf 56628003282983)) (node (lf 14698504387) (lf 5903624713299868942348) (lf 14698504387) (lf 14698504387)) (lf 108807456308923179341512744)) (node (node (lf 7527046286980775231620) (lf 900825487919087680) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452267) (lf 112162668904506) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 6124994653782087483412) (lf 14295916691) (lf 14295916691)) (lf 1007699)) (node (node (lf 14295408773) (lf 837755296490422296) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893935505438) (lf 8855464088253328293964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1794139) (lf 891797395594592282) (lf 1794139) (lf 1794139)) (lf 3162391)) (node (node (lf 990879889489084564) (lf 8855211860285916020764) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 125908377247941) (lf 630578721601978376) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 101166881767472) (lf 123710025179297) (lf 123710025179297)) (lf 3195211))) (node (node (node (lf 188423) (lf 116557292929048) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 1117019159478976552) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 7231799293808627335180) (lf 112713566560397) (lf 112713566560397)) (lf 7584194605)) (node (node (lf 1433739) (lf 981896878281670732) (lf 1433739) (lf 1433739)) (node (lf 91882494582086001678942224) (lf 9150503900445091135552) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 117112149942421) (lf 882786897804951572) (lf 117112149942421) (lf 117112149942421)) (lf 17181909176)) (node (node (lf 18143619751945) (lf 11543085080) (lf 18143619751945) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 126458065109076) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999919527894007962) (lf 8781442900588476366880) (lf 999919527894007962) (lf 999919527894007962)) (lf 3440925)) (node (node (lf 10805829783) (lf 8486367050803601473564) (lf 10805829783) (lf 10805829783)) (node (lf 127007083520195) (lf 8781325793804024987656) (lf 127007083520195) (lf 127007083520195)) (node (lf 1892579) (lf 1071953475720249392) (lf 1892579) (lf 1892579)) (lf 3473749))) (node (node (node (lf 110510650499205) (lf 1026906486276390940) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131661) (lf 7527172396562072010796) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 7453232280287582666764) (lf 5302214727) (lf 5302214727)) (lf 1648379043718676526)) (node (node (lf 5435957257) (lf 1026940571136852058) (lf 5435957257) (lf 5435957257)) (node (lf 1515669) (lf 136352327729216) (lf 1515669) (lf 1515669)) (node (lf 14967005335) (lf 101165136740374) (lf 14967005335) (lf 14967005335)) (lf 17249018097)) (node (node (lf 120407060603027) (lf 1117004865827602456) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 9150666049822886068324) (lf 4765294659) (lf 4765294659)) (node (lf 15101305045) (lf 828755801064947750) (lf 15101305045) (lf 15101305045)) (lf 3522857)) (node (node (lf 87045020344130017658339344) (lf 8412670146501176623132) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 48933166964745) (lf 828759097586614280) (lf 48933166964745) (lf 48933166964745)) (node (lf 61029942616103) (lf 122058139566174) (lf 61029942616103) (lf 61029942616103)) (lf 3342687))))) (node (node (node (node (node (lf 90117) (lf 3539297) (lf 90117) (lf 90117)) (node (lf 123705863954589) (lf 8412697168098940895260) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745221) (lf 891813890416492552) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407143526567) (lf 972881980096708670) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 109960827576452) (lf 109960223064104) (lf 109960827576452) (lf 109960827576452)) (node (lf 11068532865973856059404) (lf 8265060173910305767468) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7449862223) (lf 8191120057635816423436) (lf 7449862223) (lf 7449862223)) (lf 16175194343)) (node (node (lf 10805715085) (lf 1026943869671735392) (lf 10805715085) (lf 10805715085)) (node (lf 12819161239) (lf 9150503904843137646664) (lf 12819161239) (lf 12819161239)) (node (lf 118761350283414) (lf 882787997316579350) (lf 118761350283414) (lf 118761350283414)) (lf 17248821441)) (node (node (lf 6862900449933387776138) (lf 1008926169741606936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14161584323) (lf 136354877866086) (lf 14161584323) (lf 14161584323)) (node (lf 14832738461) (lf 855785095410728998) (lf 14832738461) (lf 14832738461)) (lf 3457325))) (node (node (node (lf 1335431) (lf 3457393) (lf 1335431) (lf 1335431)) (node (lf 1859747) (lf 918844280247222312) (lf 1859747) (lf 1859747)) (node (lf 118760746287240) (lf 909801896888844296) (lf 118760746287240) (lf 118760746287240)) (node (lf 57731273269289) (lf 111057654382666) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 95118293082253) (lf 981879282806915083) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243499) (lf 9150611975841031946284) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 909804095912099852) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 141303419363505)) (node (node (lf 945840594210685075) (lf 1117019160754192486) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12550750362) (lf 8486457149184428113996) (lf 12550750362) (lf 12550750362)) (node (lf 12691900407449987383320) (lf 7969759136447480545306) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244301)) (node (node (lf 88521223397525) (lf 1116978477548240924) (lf 88521223397525) (lf 88521223397525)) (node (lf 117111478853827) (lf 107760394567748) (lf 117111478853827) (lf 117111478853827)) (node (lf 1843297) (lf 91266445082662) (lf 1843297) (lf 1843297)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 3506557) (lf 10000343173) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 14227767336) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (lf 16040878251)) (node (node (lf 647179) (lf 954873081225707592) (lf 647179) (lf 647179)) (node (lf 26941189365801) (lf 123157785346106) (lf 26941189365801) (lf 26941189365801)) (node (lf 14698569875) (lf 6493974571253223391252) (lf 14698569875) (lf 14698569875)) (lf 991349)) (node (node (lf 1252013892092182534) (lf 1080949679992307736) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 106115691405471) (lf 9150666036628746534988) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610379350171) (lf 972862188887408666) (lf 122610379350171) (lf 122610379350171)) (lf 3326231)) (node (node (lf 2214846491) (lf 7822257242551085383708) (lf 2214846491) (lf 2214846491)) (node (lf 8412634141899923931268) (lf 7305577260705321746440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 882802290967740464) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457357))) (node (node (node (lf 1368199) (lf 125353386082328) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 7084387488397454164012) (lf 102816082665643) (lf 102816082665643)) (node (lf 1062970472097464516) (lf 828747003226963980) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1941733)) (node (node (lf 1433759) (lf 13690830855) (lf 1433759) (lf 1433759)) (node (lf 132504104607919) (lf 8265123235300205346880) (lf 132504104607919) (lf 132504104607919)) (node (lf 990910679573217428) (lf 81370840432660) (lf 990910679573217428) (lf 990910679573217428)) (lf 1007725)) (node (node (lf 10330573015638421454856) (lf 954868679756480536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 141300197744801) (lf 126458467762266) (lf 141300197744801) (lf 141300197744801)) (node (lf 6241869853) (lf 882793493264105504) (lf 6241869853) (lf 6241869853)) (lf 3211553)) (node (node (lf 14966579355) (lf 7822320292945868685340) (lf 14966579355) (lf 14966579355)) (node (lf 15503843527) (lf 7305631303900850290696) (lf 15503843527) (lf 15503843527)) (node (lf 1876069) (lf 107764488405060) (lf 1876069) (lf 1876069)) (lf 3277145)))) (node (node (node (node (lf 155659) (lf 3506533) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 8855446047466539712540) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933703852041) (lf 855758701360300040) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857387704486) (lf 107759119499332) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 352267) (lf 126453166161960) (lf 352267) (lf 352267)) (node (lf 11611234445) (lf 112161729380396) (lf 11611234445) (lf 11611234445)) (node (lf 14966972615) (lf 792710507210866700) (lf 14966972615) (lf 14966972615)) (lf 16040911055)) (node (node (lf 11879587985) (lf 15033491552) (lf 11879587985) (lf 11879587985)) (node (lf 12349390998) (lf 119860189937736) (lf 12349390998) (lf 12349390998)) (node (lf 53332287332425) (lf 891795196571336726) (lf 53332287332425) (lf 53332287332425)) (lf 3350935)) (node (node (lf 8043618172539877081226) (lf 1080987063388209176) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15235342531) (lf 765688910721662988) (lf 15235342531) (lf 15235342531)) (node (lf 12913153249393756454942) (lf 101166210482214) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3309873))) (node (node (node (lf 1597579) (lf 3424633) (lf 1597579) (lf 1597579)) (node (lf 1417379) (lf 1035937872303685672) (lf 1417379) (lf 1417379)) (node (lf 12175256455500754599946) (lf 74773770665992) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 66527500738633) (lf 122052770775120) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112710479093893) (lf 1080958476085461003) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449600047) (lf 131952938975276) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 8781559983183671934988) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 1153054011731837104)) (node (node (lf 83418980732527781374738436) (lf 16107233392) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094124061) (lf 8265123241897275113548) (lf 4094124061) (lf 4094124061)) (node (lf 15101272265) (lf 792718202181648410) (lf 15101272265) (lf 15101272265)) (lf 3162383)) (node (node (lf 121506572230805) (lf 7379472334386467536924) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377182403) (lf 5682227753418909384712) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332287299617) (lf 7305703380186586021930) (lf 53332287299617) (lf 53332287299617)) (lf 3162439))) (node (node (node (lf 1155205) (lf 85770966892568) (lf 1155205) (lf 1155205)) (node (lf 26940786663433) (lf 1080987063388209192) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551661581) (lf 666609716033650700) (lf 59928551661581) (lf 59928551661581)) (lf 130857723248810)) (node (node (lf 81605370723245044590002182) (lf 1035937874518523976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 7822320312737077985344) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 828753600833699860) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2039929)) (node (node (lf 1302679) (lf 131948911853592) (lf 1302679) (lf 1302679)) (node (lf 12819325087) (lf 8855419056655101018196) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066907) (lf 747685504442744864) (lf 122610245066907) (lf 122610245066907)) (lf 3162395)) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 1630279) (lf 5903633718300100444168) (lf 1630279) (lf 1630279)) (node (lf 1859683) (lf 909823888732012592) (lf 1859683) (lf 1859683)) (lf 3244369))) (node (node (node (lf 22541666230281) (lf 136348502523928) (lf 22541666230281) (lf 22541666230281)) (node (lf 12550774955) (lf 7379562415175108132908) (lf 12550774955) (lf 12550774955)) (node (lf 8707854107422429315212) (lf 8191048000041778364428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16175177933)) (node (node (lf 1187857) (lf 1026937272601968724) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 9150593972437638709312) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967054547) (lf 6493974572352735019030) (lf 14967054547) (lf 14967054547)) (lf 892989)) (node (node (lf 85231410240267290920763402) (lf 12885426200) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 141300197630113) (lf 8855473106447699329120) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241820749) (lf 8191246169420499304480) (lf 6241820749) (lf 6241820749)) (lf 3162407)) (node (node (lf 1318945) (lf 109961632350236) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 720650714149552136) (lf 48933166964805) (lf 48933166964805)) (node (lf 13134604257418382426180) (lf 1071965575314260038) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3440987)))) (node (node (node (node (lf 548883) (lf 3162479) (lf 548883) (lf 548883)) (node (lf 1008911880453079196) (lf 136349911810076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 110514274869385) (lf 882780299124572168) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129454243941) (lf 1071964470836527172) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1400971) (lf 136348770959400) (lf 1400971) (lf 1400971)) (node (lf 15906218125) (lf 8855392013067104190508) (lf 15906218125) (lf 15906218125)) (node (lf 53331750412361) (lf 101164465848332) (lf 53331750412361) (lf 53331750412361)) (lf 62129856913489)) (node (node (lf 1812111379) (lf 1080989264223535204) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 9150611991234194735176) (lf 16711688377) (lf 16711688377)) (node (lf 48933972287513) (lf 999881587628425238) (lf 48933972287513) (lf 48933972287513)) (lf 3178761)) (node (node (lf 15944730714125) (lf 15301640216) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 76974068989964) (lf 1613893) (lf 1613893)) (node (lf 15101321435) (lf 1071957877524906022) (lf 15101321435) (lf 15101321435)) (lf 3277119))) (node (node (node (lf 7158066364012550996100) (lf 3539321) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1876101) (lf 954875276826345512) (lf 1876101) (lf 1876101)) (node (lf 13758980291) (lf 1071931485487693832) (lf 13758980291) (lf 13758980291)) (node (lf 66528037642281) (lf 1071975465952804952) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 7526974222789667537028) (lf 12482723851) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 9150449853951027707962) (lf 16040468655) (lf 16040468655)) (node (lf 1745107) (lf 972854492306014220) (lf 1745107) (lf 1745107)) (lf 974947)) (node (node (lf 10537312389) (lf 16644104312) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 9150593979034708475980) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 101165405372442) (lf 136904298930389) (lf 136904298930389)) (lf 3293455)) (node (node (lf 121506840682637) (lf 8264916049926136627228) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377215173) (lf 7305541231908302716936) (lf 125908377215173) (lf 125908377215173)) (node (lf 123710025212121) (lf 972870984980430890) (lf 123710025212121) (lf 123710025212121)) (lf 3293511))) (node (node (node (lf 1613957) (lf 105557411430411) (lf 1613957) (lf 1613957)) (node (lf 1333122667527872550) (lf 1117018059967332392) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 100344827939109294114897932) (lf 8781316788803793485836) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 1941613)) (node (node (lf 1433745) (lf 13422878792) (lf 1433745) (lf 1433745)) (node (lf 62126769446953) (lf 109964048269376) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530437) (lf 855765300040679444) (lf 119311307530437) (lf 119311307530437)) (lf 1693419988130267224)) (node (node (lf 18143619768329) (lf 1026915279751708696) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187619047702576) (lf 123159530176596) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 999920078253867162) (lf 792721500716531744) (lf 999920078253867162) (lf 999920078253867162)) (lf 3326235)) (node (node (lf 6375596055) (lf 8043645193033766928412) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 675614716265152520) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1876195) (lf 972874283515314224) (lf 1876195) (lf 1876195)) (lf 3375445))) (node (node (node (lf 79791760533807327459983364) (lf 900805696441352220) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550758563) (lf 8855301941074556616748) (lf 12550758563) (lf 12550758563)) (node (lf 5436465223) (lf 8781370831999322030092) (lf 5436465223) (lf 5436465223)) (lf 15906480301)) (node (node (lf 5435957261) (lf 14227767307) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967054487) (lf 828753600967917590) (lf 14967054487) (lf 14967054487)) (lf 2105565)) (node (node (lf 102815008792731) (lf 1008918473160097816) (lf 102815008792731) (lf 102815008792731)) (node (lf 1153027620231053472) (lf 8855473108646722584676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832853205) (lf 972865487422292000) (lf 14832853205) (lf 14832853205)) (lf 3309863)) (node (node (lf 35736342700049) (lf 8412634117704157593628) (lf 35736342700049) (lf 35736342700049)) (node (lf 57729796874311) (lf 747672310303211528) (lf 57729796874311) (lf 57729796874311)) (node (lf 129757741859012) (lf 12348883024) (lf 129757741859012) (lf 129757741859012)) (lf 3244383)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 12482723880) (lf 1335331) (lf 1335331)) (node (lf 972888033719779464) (lf 891787498379329544) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642343) (lf 108858631127110) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 80999653353768227677749252) (lf 1138728) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8412724198492798189612) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 882782499758440460) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510992464)) (node (node (lf 14161191059) (lf 15301959780) (lf 14161191059) (lf 14161191059)) (node (lf 105015911211163) (lf 9150666034429723279432) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769369) (lf 747682207518474266) (lf 66526963769369) (lf 66526963769369)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 900805692213231644) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 55531042086981) (lf 101166881873968) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321375) (lf 882796793409601574) (lf 15101321375) (lf 15101321375)) (lf 3440961))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 10846892702916925472774) (lf 1117004865827602472) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 8043708269824413548682) (lf 6124985642184786214924) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16040960227)) (node (node (lf 139275) (lf 1080969471201902603) (lf 139275) (lf 139275)) (node (lf 12819226791) (lf 8265096210403906191418) (lf 12819226791) (lf 12819226791)) (node (lf 1794259) (lf 6493929535256949604372) (lf 1794259) (lf 1794259)) (lf 811091)) (node (node (lf 954848892909928580) (lf 864776894657298456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1432179870104141854) (lf 9150611993433217990732) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 52232909840411) (lf 909811792493494298) (lf 52232909840411) (lf 52232909840411)) (lf 3211543)) (node (node (lf 990879889489084556) (lf 9150359765465805717532) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111747289221) (lf 5534689829625983565832) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345490593) (lf 1071957878195994672) (lf 141302345490593) (lf 141302345490593)) (lf 3244363))) (node (node (node (lf 319495) (lf 116557561364504) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 15435874344) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849485) (lf 7453160222693544607756) (lf 121509793849485) (lf 121509793849485)) (lf 7315693645)) (node (node (lf 1695883) (lf 1008918476045942860) (lf 1695883) (lf 1695883)) (node (lf 91882494649641645491159056) (lf 112163071557696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510599237829) (lf 891794095449096212) (lf 121510599237829) (lf 121510599237829)) (lf 140754200232120)) (node (node (lf 48930482233365) (lf 864793387331960856) (lf 48930482233365) (lf 48930482233365)) (node (lf 1441187618913386528) (lf 131955623329876) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1810525) (lf 101165807829024) (lf 1810525) (lf 1810525)) (lf 3473693)) (node (node (lf 12819112095) (lf 8855301932278463594524) (lf 12819112095) (lf 12819112095)) (node (lf 13893181639) (lf 7305604282303086018568) (lf 13893181639) (lf 13893181639)) (node (lf 15504007363) (lf 104465953521726) (lf 15504007363) (lf 15504007363)) (lf 3490133))) (node (node (node (lf 79174032212100) (lf 1035913685262712860) (lf 79174032212100) (lf 79174032212100)) (node (lf 11068316686594672508940) (lf 8265042159511796252716) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6375989323) (lf 747674510937079820) (lf 6375989323) (lf 6375989323)) (lf 13503521126143398363182)) (node (node (lf 3288604689) (lf 14630469639) (lf 3288604689) (lf 3288604689)) (node (lf 1507476) (lf 8043699260418551283784) (lf 1507476) (lf 1507476)) (node (lf 14161600663) (lf 101165136936982) (lf 14161600663) (lf 14161600663)) (lf 17249018081)) (node (node (lf 120409073885339) (lf 13690830872) (lf 120409073885339) (lf 120409073885339)) (node (lf 5033730115) (lf 131956697071716) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 828759099599880230) (lf 15101305037) (lf 15101305037)) (lf 3195179)) (node (node (lf 87046200935750735069642768) (lf 8855392004271011168284) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57729259986953) (lf 7010555456314998652936) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731273252903) (lf 130854232637544) (lf 57731273252903) (lf 57731273252903)) (lf 3408225))))) (node (node (node (node (node (lf 155653) (lf 3391845) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 8855419025868775440412) (lf 123708011454623) (lf 123708011454623)) (node (lf 48933166948361) (lf 101164197216264) (lf 48933166948361) (lf 48933166948361)) (node (lf 127008828350631) (lf 891820483728162884) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1138699) (lf 112155286634503) (lf 1138699) (lf 1138699)) (node (lf 11068532865974057410572) (lf 8412634126500250615852) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 13893198023) (lf 7453277316283856453644) (lf 13893198023) (lf 13893198023)) (lf 16175194319)) (node (node (lf 11879456909) (lf 1035951068926492768) (lf 11879456909) (lf 11879456909)) (node (lf 104465954029718) (lf 112163608428616) (lf 104465954029718) (lf 104465954029718)) (node (lf 122060287819926) (lf 891795194960723990) (lf 122060287819926) (lf 122060287819926)) (lf 1157561459784024256)) (node (node (lf 8043492070650799079562) (lf 14630469656) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15235326147) (lf 136355548954736) (lf 15235326147) (lf 15235326147)) (node (lf 1826911) (lf 882806693175001126) (lf 1826911) (lf 1826911)) (lf 3522861))) (node (node (node (lf 1597575) (lf 3482023) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 954873077803057192) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 909801898499457032) (lf 1663051) (lf 1663051)) (node (lf 66528037642341) (lf 972888577166475338) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112710479126669) (lf 1008900880973791243) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 125355869110316) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 7969903243938975268876) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140753663541484)) (node (node (lf 1220629) (lf 15435874315) (lf 1220629) (lf 1220629)) (node (lf 104466155389082) (lf 8855392030659290234956) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272277) (lf 8191120065332397817882) (lf 15101272277) (lf 15101272277)) (lf 3260685)) (node (node (lf 88521223397517) (lf 10469310492) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907571876035) (lf 118755510911056) (lf 125907571876035) (lf 125907571876035)) (node (lf 53332690018385) (lf 972868785957175334) (lf 53332690018385) (lf 53332690018385)) (lf 3178821))) (node (node (node (lf 1122437) (lf 3539325) (lf 1122437) (lf 1122437)) (node (lf 15503515811) (lf 1008926169741606952) (lf 15503515811) (lf 15503515811)) (node (lf 59928820162629) (lf 7231790286609372577804) (lf 59928820162629) (lf 59928820162629)) (lf 16040681643)) (node (node (lf 385055) (lf 1008916274136809479) (lf 385055) (lf 385055)) (node (lf 35737416622121) (lf 125356808634426) (lf 35737416622121) (lf 35737416622121)) (node (lf 1744981) (lf 7969714097152671875092) (lf 1744981) (lf 1744981)) (lf 958565)) (node (node (lf 1252017190694215686) (lf 10469212184) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 12953575599) (lf 131955086458956) (lf 12953575599) (lf 12953575599)) (node (lf 121510733439179) (lf 8781650062872800903194) (lf 121510733439179) (lf 121510733439179)) (lf 3408153)) (node (node (lf 2214846487) (lf 8264979100320919928860) (lf 2214846487) (lf 2214846487)) (node (lf 8412670170696942895236) (lf 666607517010395144) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1153045214564941984) (lf 7453376415266868084784) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3490125))) (node (node (node (lf 1630343) (lf 125353654517784) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 8412553061706957799468) (lf 11745468587) (lf 11745468587)) (node (lf 990904631520952460) (lf 7305604284502109274124) (lf 990904631520952460) (lf 990904631520952460)) (lf 1941709)) (node (node (lf 1695903) (lf 13690830859) (lf 1695903) (lf 1695903)) (node (lf 106114751766673) (lf 119859653066816) (lf 106114751766673) (lf 106114751766673)) (node (lf 972894631594852500) (lf 8191327227616722354196) (lf 972894631594852500) (lf 972894631594852500)) (lf 1007709)) (node (node (lf 10330573015638421438472) (lf 1008911876090232856) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 106115288670369) (lf 131956025983066) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321749) (lf 882793494874718240) (lf 6510321749) (lf 6510321749)) (lf 3244321)) (node (node (lf 12819095703) (lf 8043681221830785957916) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 720650712538939400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280644) (lf 108863999836230) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3342681)))) (node (node (node (node (lf 286731) (lf 3539301) (lf 286731) (lf 286731)) (node (lf 123708011454609) (lf 123155772080156) (lf 123708011454609) (lf 123708011454609)) (node (lf 57729796874249) (lf 855758702970912776) (lf 57729796874249) (lf 57729796874249)) (node (lf 127008761233574) (lf 1071964470836330564) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 614411) (lf 131948911853575) (lf 614411) (lf 614411)) (node (lf 11879686285) (lf 8043735273822407524396) (lf 11879686285) (lf 11879686285)) (node (lf 16040714439) (lf 882806691430170636) (lf 16040714439) (lf 16040714439)) (lf 16040911023)) (node (node (lf 792721505079361672) (lf 15033171979) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12752044182) (lf 123158724870216) (lf 12752044182) (lf 12752044182)) (node (lf 66526963769429) (lf 909809593470238742) (lf 66526963769429) (lf 66526963769429)) (lf 3449251)) (node (node (lf 1286173) (lf 1117015860944044056) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 882782501033508876) (lf 14161633475) (lf 14161633475)) (node (lf 12913153249393756454942) (lf 972878685722574886) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3359035))) (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 1876131) (lf 1080973869248479272) (lf 1876131) (lf 1876131)) (node (lf 120410416455883) (lf 1071931485487497224) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500738601) (lf 1071978764487606352) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 112711552835717) (lf 11543085063) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702699) (lf 136350985551916) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 999876089399083020) (lf 1728595) (lf 1728595)) (lf 140753663541424)) (node (node (lf 10537312403) (lf 16107044875) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 8412697194487219961932) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 8191147086930162090010) (lf 16711950553) (lf 16711950553)) (lf 3211535)) (node (node (lf 121506572230797) (lf 7527046286976412385308) (lf 121506572230797) (lf 121506572230797)) (node (lf 117111747322053) (lf 6124949611188743929864) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 101166479114282) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3211591))) (node (node (node (lf 13221601413) (lf 9060024344) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128487) (lf 15033172008) (lf 57727649128487) (lf 57727649128487)) (node (lf 100344827939109294114947140) (lf 7969660049559096819724) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130857723052202)) (node (node (lf 1187979) (lf 1035937874786959432) (lf 1187979) (lf 1187979)) (node (lf 62125695672361) (lf 8265042170506912530496) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 747678908983590932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312)) (node (node (lf 18143619768341) (lf 918828887084204056) (lf 18143619768341) (lf 18143619768341)) (node (lf 864796144299262110) (lf 119860995244116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610245001371) (lf 8191102054232423186464) (lf 122610245001371) (lf 122610245001371)) (lf 3195163)) (node (node (lf 4228112411) (lf 7379562406379015110684) (lf 4228112411) (lf 4228112411)) (node (lf 12027628456416746422278) (lf 6124994647185017716744) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 6913040483) (lf 972874282441506864) (lf 6913040483) (lf 6913040483)) (lf 3260753))) (node (node (node (lf 40134926016521) (lf 1105944) (lf 40134926016521) (lf 40134926016521)) (node (lf 102816082649251) (lf 7527136367765052981292) (lf 102816082649251) (lf 102816082649251)) (node (lf 1062970472097415308) (lf 6272613637970259607564) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16175177901)) (node (node (lf 1140957193) (lf 1035944471588290644) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 123158187999296) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564352199) (lf 7969714098252183502870) (lf 14564352199) (lf 14564352199)) (lf 761917)) (node (node (lf 85232590831888008332066826) (lf 918844280247222296) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 126458870415456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 6241820701) (lf 891800694129475616) (lf 6241820701) (lf 6241820701)) (lf 3211559)) (node (node (lf 35736342732825) (lf 7822338307344378200092) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 828753600028393480) (lf 57729259987013) (lf 57729259987013)) (node (lf 13134604257418583777348) (lf 111063023091786) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3473755)))) (node (node (node (node (lf 548899) (lf 3244399) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 1026915279751708712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502125705) (lf 7969876220142187741192) (lf 119310502125705) (lf 119310502125705)) (node (lf 66527500755045) (lf 909835983359918150) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1663115) (lf 327687) (lf 1663115) (lf 1663115)) (node (lf 1062946280693907596) (lf 9150539918246993887276) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434569) (lf 1071957875780075532) (lf 62127843434569) (lf 62127843434569)) (lf 62129856913457)) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 125357748158536) (lf 1531963) (lf 1531963)) (node (lf 66526426865689) (lf 6272613645666841002010) (lf 66526426865689) (lf 66526426865689)) (lf 3211529)) (node (node (lf 51129237069837) (lf 15435874328) (lf 51129237069837) (lf 51129237069837)) (node (lf 46734412161093) (lf 720657312494387220) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025195727) (lf 855775195645329446) (lf 123710025195727) (lf 123710025195727)) (lf 3309887))) (node (node (node (lf 1089541) (lf 3187075) (lf 1089541) (lf 1089541)) (node (lf 125355869618308) (lf 1008918473160097832) (lf 125355869618308) (lf 125355869618308)) (node (lf 14698520779) (lf 5534689831825006821388) (lf 14698520779) (lf 14698520779)) (node (lf 62129453998121) (lf 1071978764487688286) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7527046280383705464964) (lf 12483387450) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745452199) (lf 105565599039546) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8781650055176219508748) (lf 14698586323) (lf 14698586323)) (lf 974931)) (node (node (lf 117108525670533) (lf 16643981323) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356244527) (lf 123158993305676) (lf 35738356244527) (lf 35738356244527)) (node (lf 136904298930377) (lf 7305793443383040573466) (lf 136904298930377) (lf 136904298930377)) (lf 3326223)) (node (node (lf 121506572181645) (lf 8412490002516081475612) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853765) (lf 7453115184498247565320) (lf 117111478853765) (lf 117111478853765)) (node (lf 123710025212065) (lf 101166881570864) (lf 123710025212065) (lf 123710025212065)) (lf 3342663))) (node (node (node (lf 1105927) (lf 109960223064088) (lf 1105927) (lf 1105927)) (node (lf 10920940892388331929608) (lf 15301640232) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 121509793849541) (lf 5682272791614206427148) (lf 121509793849541) (lf 121509793849541)) (lf 7584194661)) (node (node (lf 1695889) (lf 13422362635) (lf 1695889) (lf 1695889)) (node (lf 62126769446929) (lf 7822338327135587500096) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510330785989) (lf 7453367392674450538516) (lf 121510330785989) (lf 121510330785989)) (lf 141303956054201)) (node (node (lf 48930482233367) (lf 1080958476085461016) (lf 48930482233367) (lf 48930482233367)) (node (lf 1441187619047702560) (lf 9150611997831264501844) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 999920078253801626) (lf 7969786161343779700768) (lf 999920078253801626) (lf 999920078253801626)) (lf 3375389)) (node (node (lf 6375858207) (lf 8265006121918684200988) (lf 6375858207) (lf 6375858207)) (node (lf 113812943986883) (lf 7969669054559328321544) (lf 113812943986883) (lf 113812943986883)) (node (lf 15369789635) (lf 8781623053369664536624) (lf 15369789635) (lf 15369789635)) (lf 3391829))) (node (node (node (lf 79791760605864921497911300) (lf 954848892238331932) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6862972516324592599178) (lf 9150449846254446313516) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6376005711) (lf 6494001588452941152268) (lf 6376005711) (lf 6376005711)) (lf 1957999)) (node (node (lf 2214731785) (lf 14228217940) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 9150666030031676768320) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 14564253847) (lf 792716004769005590) (lf 14564253847) (lf 14564253847)) (lf 1941725)) (node (node (lf 120407194837147) (lf 1026932871938015256) (lf 120407194837147) (lf 120407194837147)) (node (lf 1153027619828400288) (lf 9150621013826612281444) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853197) (lf 999887085186564128) (lf 14832853197) (lf 14832853197)) (lf 3326247)) (node (node (lf 53330676293657) (lf 9150503880653881835548) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120453641) (lf 747672311913824264) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892455) (lf 130854232637520) (lf 1892455) (lf 1892455)) (lf 3277151)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 1026926274868150312) (lf 2886000675) (lf 2886000675)) (node (lf 110514207752328) (lf 7969885227341442498568) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454243881) (lf 972886378143219782) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 81000833945388945089052676) (lf 900814492534374444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 9150593961442522431532) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192781) (lf 7453376395475658784780) (lf 62128917192781) (lf 62128917192781)) (lf 13577312605488510992432)) (node (node (lf 10403111059) (lf 1080990363466727526) (lf 10403111059) (lf 10403111059)) (node (lf 12752216234) (lf 131954818023496) (lf 12752216234) (lf 12752216234)) (node (lf 66526426767385) (lf 6494019610548032061466) (lf 66526426767385) (lf 66526426767385)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 981870486713860124) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 97926090784102505085681668) (lf 101166881923120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 891803991053746214) (lf 14967070927) (lf 14967070927)) (lf 3473729))) (node (node (node (lf 1409392645) (lf 3416479) (lf 1409392645) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 13690830888) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (lf 16040960203)) (node (node (lf 647185) (lf 12886007872) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 9150539925943575281722) (lf 16040452263) (lf 16040452263)) (node (lf 1728707) (lf 7969669061156398088212) (lf 1728707) (lf 1728707)) (lf 679987)) (node (node (lf 1237015) (lf 900805692213133336) (lf 1237015) (lf 1237015)) (node (lf 1432179320012783646) (lf 125358016593996) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 104576584825608357357961242) (lf 999883785980477466) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227927)) (node (node (lf 990878240020267148) (lf 94568469331996) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907840311429) (lf 5903624711100845686792) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709890961569) (lf 7305766433879904206896) (lf 123709890961569) (lf 123709890961569)) (lf 3375437))) (node (node (node (lf 581639) (lf 123154362794008) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 1117024657037197352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 130305886871693) (lf 675616915288408076) (lf 130305886871693) (lf 130305886871693)) (lf 7315693613)) (node (node (lf 1302663) (lf 1026932874287022156) (lf 1302663) (lf 1302663)) (node (lf 91882494649641645356941328) (lf 8265096213702441074752) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307415701) (lf 891794097059708948) (lf 119311307415701) (lf 119311307415701)) (lf 16711876792)) (node (node (lf 48929945329673) (lf 954865381221548056) (lf 48929945329673) (lf 48929945329673)) (node (lf 106115691389089) (lf 136353669906516) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321755) (lf 101165808025632) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 14966595743) (lf 9150449837458353291292) (lf 14966595743) (lf 14966595743)) (node (lf 127007486189767) (lf 693629116385280008) (lf 127007486189767) (lf 127007486189767)) (node (lf 15504007331) (lf 891820490707484740) (lf 15504007331) (lf 15504007331)) (lf 3539285))) (node (node (node (lf 900799099506311300) (lf 1116978478555529244) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532865974057410602) (lf 8412616112101741101100) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7449731147) (lf 828755799320117260) (lf 7449731147) (lf 7449731147)) (lf 1648379043718479918)) (node (node (lf 5436088337) (lf 14630838362) (lf 5436088337) (lf 5436088337)) (node (lf 12819308711) (lf 8265060189303468556360) (lf 12819308711) (lf 12819308711)) (node (lf 14966907031) (lf 7305793441184017317910) (lf 14966907031) (lf 14966907031)) (lf 17249018049)) (node (node (lf 102815008776339) (lf 1026937269984591896) (lf 102815008776339) (lf 102815008776339)) (node (lf 5033746499) (lf 136354743648356) (lf 5033746499) (lf 5033746499)) (node (lf 15101304989) (lf 7010555472807673069606) (lf 15101304989) (lf 15101304989)) (lf 3244331)) (node (node (lf 87046201075363972919820304) (lf 9150539909450900865052) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852101) (lf 7305703361494888349704) (lf 48933703852101) (lf 48933703852101)) (node (lf 61029808136231) (lf 7305793463174249873470) (lf 61029808136231) (lf 61029808136231)) (lf 3440993))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 286725) (lf 286725)) (node (lf 106113677893777) (lf 119857237147676) (lf 106113677893777) (lf 106113677893777)) (node (lf 57729259970569) (lf 101164197412872) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407143297191) (lf 891820485338775620) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 116553870016523) (lf 106507) (lf 106507)) (node (lf 11879686315) (lf 8855355984270085161004) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 792710505600253964) (lf 14966972619) (lf 14966972619)) (lf 16175194287)) (node (node (lf 10805715081) (lf 1080987064931844192) (lf 10805715081) (lf 10805715081)) (node (lf 12752191654) (lf 9150539933640156676168) (lf 12752191654) (lf 12752191654)) (node (lf 122059885166742) (lf 7969885235038023893014) (lf 122059885166742) (lf 122059885166742)) (lf 3187075)) (node (node (lf 8043618172539944263818) (lf 1026943867054456856) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 13624729795) (lf 666609718516678668) (lf 13624729795) (lf 13624729795)) (node (lf 53332690034767) (lf 891813892429758502) (lf 53332690034767) (lf 53332690034767)) (lf 3178801))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 1008916274136809512) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 972852292208951304) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454227529) (lf 118754235842640) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552868493) (lf 1026915282369413164) (lf 112711552868493) (lf 112711552868493)) (node (lf 4228243495) (lf 126455380754476) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 8191264172823892541452) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1153054011731837104)) (node (node (lf 46731190542357) (lf 15436177510) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575931) (lf 9150539935839179931724) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 765696606027989018) (lf 14564368585) (lf 14564368585)) (lf 3293453)) (node (node (lf 121506840682651) (lf 6862963500321660567580) (lf 121506840682651) (lf 121506840682651)) (node (lf 117111747289283) (lf 8255242320) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018337) (lf 999890383721447462) (lf 53332690018337) (lf 53332690018337)) (lf 3195205))) (node (node (node (lf 13221568645) (lf 3383707) (lf 13221568645) (lf 13221568645)) (node (lf 15503581351) (lf 14630469672) (lf 15503581351) (lf 15503581351)) (node (lf 44535388872717) (lf 7305577262904345001996) (lf 44535388872717) (lf 44535388872717)) (lf 15235375275)) (node (node (lf 647199) (lf 1008916276754251848) (lf 647199) (lf 647199)) (node (lf 62125695688745) (lf 126456320278586) (lf 62125695688745) (lf 62125695688745)) (node (lf 46734814781461) (lf 720657311219318804) (lf 46734814781461) (lf 46734814781461)) (lf 958549)) (node (node (lf 1252017190627065862) (lf 102258474024984) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953575583) (lf 136353133035596) (lf 12953575583) (lf 12953575583)) (node (lf 121510733373595) (lf 6494001599448057430048) (lf 121510733373595) (lf 121510733373595)) (lf 3490073)) (node (node (lf 4228128799) (lf 8412553052910864777244) (lf 4228128799) (lf 4228128799)) (node (lf 8412670172895966150788) (lf 7969660047360073564168) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1153045214564909216) (lf 891809488611885104) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3178833))) (node (node (node (lf 1122313) (lf 131950455947288) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 9150422824656682041388) (lf 102815948431523) (lf 102815948431523)) (node (lf 1062962225558880396) (lf 7453178237092054122508) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1941677)) (node (node (lf 1695919) (lf 1008922873824018516) (lf 1695919) (lf 1695919)) (node (lf 132504104607917) (lf 8412724209487914467392) (lf 132504104607917) (lf 132504104607917)) (node (lf 990909030104334484) (lf 972858890352525332) (lf 990909030104334484) (lf 990909030104334484)) (lf 1007677)) (node (node (lf 1269787) (lf 1026926274868150296) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 136354072559706) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510321741) (lf 891800692518862880) (lf 6510321741) (lf 6510321741)) (lf 3277089)) (node (node (lf 14966579351) (lf 8265042150715703230492) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 7969714090555602108424) (lf 1646665) (lf 1646665)) (node (lf 13134604257418583777378) (lf 972886383511928902) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3359067)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 125354795368476) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57730333745161) (lf 7305793433487435923464) (lf 57730333745161) (lf 57730333745161)) (node (lf 130857387475110) (lf 972885278631592004) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1155211) (lf 131948911853579) (lf 1155211) (lf 1155211)) (node (lf 15906250925) (lf 8265096202707324796972) (lf 15906250925) (lf 15906250925)) (node (lf 16040845519) (lf 909828289194442764) (lf 16040845519) (lf 16040845519)) (lf 1080995317645164718)) (node (node (lf 1204243) (lf 1035953267949748324) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 8486529204579442917448) (lf 1581241) (lf 1581241)) (node (lf 53332287332377) (lf 82470352060438) (lf 53332287332377) (lf 53332287332377)) (lf 3482023)) (node (node (lf 18143888236565) (lf 15033171992) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 909804098395127820) (lf 15235375299) (lf 15235375299)) (node (lf 1576312652513787934) (lf 999900283486847014) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3162431))) (node (node (node (lf 1597587) (lf 3473785) (lf 1597587) (lf 1597587)) (node (lf 1417349) (lf 1117002666804314152) (lf 1417349) (lf 1417349)) (node (lf 13893214411) (lf 972852293282758664) (lf 13893214411) (lf 13893214411)) (node (lf 57731139051561) (lf 130849266532432) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 112711552966797) (lf 11543085067) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702695) (lf 7822284280641524072506) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 76972793921548) (lf 6107603027) (lf 6107603027)) (lf 140753663525040)) (node (node (lf 117108525670547) (lf 16107266160) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 119860458373196) (lf 4362575901) (lf 4362575901)) (node (lf 16711885001) (lf 792718203792261146) (lf 16711885001) (lf 16711885001)) (lf 3244303)) (node (node (lf 88521223348365) (lf 7822194192156302082076) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840344261) (lf 6493884492663606050824) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517664) (lf 1071957877793341482) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3227975))) (node (node (node (lf 1220741) (lf 2684551179) (lf 1220741) (lf 1220741)) (node (lf 57727112241161) (lf 1035953265466703912) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344827939109294114947084) (lf 8191020978444014092300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 129757540335786)) (node (node (lf 1187975) (lf 1080973870792310856) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 8486403099391829803072) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974726246480931749908) (lf 792714905257377812) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1693419988264583272)) (node (node (lf 13745439023113) (lf 954857684640038936) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581121) (lf 8412724220483030745172) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 747685506053357600) (lf 120410684874907) (lf 120410684874907)) (lf 3244315)) (node (node (lf 6375596059) (lf 7527136358968959959068) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 6493929528659879837704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6778806307) (lf 999895880608383024) (lf 6778806307) (lf 6778806307)) (lf 3293521))) (node (node (node (lf 40134926082057) (lf 196619) (lf 40134926082057) (lf 40134926082057)) (node (lf 11745452195) (lf 8412580083304722071596) (lf 11745452195) (lf 11745452195)) (node (lf 1695823) (lf 7453205258689818394636) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 2214731789) (lf 1035944471856726100) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 8855464081656258527296) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14564352151) (lf 8191075027137100775446) (lf 14564352151) (lf 14564352151)) (lf 14020074998952721350716)) (node (node (lf 85232590957989897410068490) (lf 1008916274136809496) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1153027620231119024) (lf 131956428636256) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6241755165) (lf 87967910199328) (lf 6241755165) (lf 6241755165)) (lf 3227943)) (node (node (lf 53328528777241) (lf 8043699236229295472668) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 7010510420318724866056) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369789637) (lf 111063023288394) (lf 15369789637) (lf 15369789637)) (lf 3539291)))) (node (node (node (node (lf 1106053) (lf 3260783) (lf 1106053) (lf 1106053)) (node (lf 1008911880453079184) (lf 1116987273641295912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502109321) (lf 882780300735184904) (lf 119310502109321) (lf 119310502109321)) (node (lf 57731273498697) (lf 972886377069412422) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1155085) (lf 1105960) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 116559775957036) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 7453340366678639755276) (lf 62128917192783) (lf 62128917192783)) (lf 62129856716849)) (node (node (lf 10134659219) (lf 1117018061242564708) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 9150620998433449492552) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769417) (lf 720660609754202138) (lf 66526963769417) (lf 66526963769417)) (lf 3227913)) (node (node (lf 18143888187405) (lf 16107044888) (lf 18143888187405) (lf 18143888187405)) (node (lf 55530505183301) (lf 792721503199559712) (lf 55530505183301) (lf 55530505183301)) (node (lf 123710025195679) (lf 7305793449980110340134) (lf 123710025195679) (lf 123710025195679)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 1026932871938015272) (lf 1368103) (lf 1368103)) (node (lf 14698537163) (lf 5682263784414951669772) (lf 14698537163) (lf 14698537163)) (lf 66527500509225)) (node (node (lf 7527046286980976582794) (lf 900825487650652224) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 5903633724897170210836) (lf 14295916739) (lf 14295916739)) (lf 1007715)) (node (node (lf 14295474325) (lf 16644137080) (lf 14295474325) (lf 14295474325)) (node (lf 35738356244511) (lf 8486529206778466173004) (lf 35738356244511) (lf 35738356244511)) (node (lf 1117015867454554312) (lf 891797393983979546) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195157)) (node (node (lf 720662262378037388) (lf 8486276978811053899804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571875973) (lf 630578719991365640) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345490649) (lf 999900284157935664) (lf 141302345490649) (lf 141302345490649)) (lf 3162443))) (node (node (node (lf 73735) (lf 112159246352408) (lf 73735) (lf 73735)) (node (lf 1333122667527872520) (lf 1080990361923141672) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 130305886871749) (lf 6272568601973985820684) (lf 130305886871749) (lf 130305886871749)) (lf 7584194637)) (node (node (lf 1302667) (lf 13422911560) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 8412634137495366893632) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510330785941) (lf 882786896194338836) (lf 121510330785941) (lf 121510330785941)) (lf 17181909208)) (node (node (lf 48929945346057) (lf 1116987273641295896) (lf 48929945346057) (lf 48929945346057)) (node (lf 11806208975238779502624) (lf 125358553464916) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 990912328639266970) (lf 792721502327144480) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773)) (node (node (lf 10805829787) (lf 8412580074508629049372) (lf 10805829787) (lf 10805829787)) (node (lf 13490512067) (lf 675614717875765256) (lf 13490512067) (lf 13490512067)) (node (lf 15369789603) (lf 999895881279586352) (lf 15369789603) (lf 15369789603)) (lf 3424597))) (node (node (node (lf 79791760605869320014209030) (lf 1026906486007955484) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 105564659515436) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 828753600296828940) (lf 7449747535) (lf 7449747535)) (lf 62129856897071)) (node (node (lf 3288473609) (lf 1008926172627337306) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 131954281152576) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14967005383) (lf 891813891356016662) (lf 14967005383) (lf 14967005383)) (lf 17181802716)) (node (node (lf 102814874558611) (lf 1035940071326973976) (lf 102814874558611) (lf 102814874558611)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 14832853149) (lf 1071944679627227168) (lf 14832853149) (lf 14832853149)) (lf 3457321)) (node (node (lf 53330676293649) (lf 112160655638556) (lf 53330676293649) (lf 53330676293649)) (node (lf 57730333745223) (lf 7305676339897124077576) (lf 57730333745223) (lf 57730333745223)) (node (lf 61029942616135) (lf 118759604682840) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3408241) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1116998268757737512) (lf 1368227) (lf 1368227)) (node (lf 972888033719779464) (lf 8191246156226359771144) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66527500755017) (lf 999907975907491910) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 123156845821996) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192777) (lf 891789697402585100) (lf 62128917192777) (lf 62128917192777)) (lf 13577312604388730732592)) (node (node (lf 14161207443) (lf 1080990363735162982) (lf 14161207443) (lf 14161207443)) (node (lf 12752216218) (lf 136352864600136) (lf 12752216218) (lf 12752216218)) (node (lf 12691792317210304249880) (lf 828755800259641370) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 1008892084880736284) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 972874284790382640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14967070879) (lf 8191246172719034187814) (lf 14967070879) (lf 14967070879)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 3441021) (lf 4630618117) (lf 4630618117)) (node (lf 10847144904496058220550) (lf 1026937269984591912) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535388921925) (lf 6493920523659648335884) (lf 44535388921925) (lf 44535388921925)) (lf 15906463915)) (node (node (lf 253963) (lf 12885426187) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 116560715481146) (lf 16040583343) (lf 16040583343)) (node (lf 1728659) (lf 675621314945531924) (lf 1728659) (lf 1728659)) (lf 1859795)) (node (node (lf 10256524826167014998022) (lf 1008892084880637976) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953575611) (lf 8855473095452583051340) (lf 12953575611) (lf 12953575611)) (node (lf 104576584816600607743361050) (lf 84669375315994) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277079)) (node (node (lf 990879889489035404) (lf 7084387479601361141788) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 8412670172896167502018) (lf 6124985639985762959368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 141302345441441) (lf 855780693203468336) (lf 141302345441441) (lf 141302345441441)) (lf 3391821))) (node (node (node (lf 1122439) (lf 123151744958475) (lf 1122439) (lf 1122439)) (node (lf 10994520702001000833034) (lf 16107044904) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793800333) (lf 5903651734897633214476) (lf 121509793800333) (lf 121509793800333)) (lf 7315497005)) (node (node (lf 1433735) (lf 1026932874555457612) (lf 1433735) (lf 1433735)) (node (lf 106114751783085) (lf 9150539929242110165056) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510330671253) (lf 909808493958610964) (lf 121510330671253) (lf 121510330671253)) (lf 1007707)) (node (node (lf 48930482233353) (lf 1008908577555300376) (lf 48930482233353) (lf 48930482233353)) (node (lf 106115691323553) (lf 123159932829786) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869909) (lf 855771897110446112) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 10671579287) (lf 105563585773596) (lf 10671579287) (lf 10671579287)) (node (lf 15503794375) (lf 6125039683181291503624) (lf 15503794375) (lf 15503794375)) (node (lf 1859779) (lf 909834889216999492) (lf 1859779) (lf 1859779)) (lf 3178841))) (node (node (node (lf 900799099506311300) (lf 10469212171) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292748) (lf 109962706092076) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6375989319) (lf 7453250294686092181516) (lf 6375989319) (lf 6375989319)) (lf 13503521126143398363182)) (node (node (lf 5436219409) (lf 14630469643) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 8412634141893413404744) (lf 12819308695) (lf 12819308695)) (node (lf 122060287918278) (lf 7453367393773962166294) (lf 122060287918278) (lf 122060287918278)) (lf 17248952545)) (node (node (lf 120409073901723) (lf 1035944469373550616) (lf 120409073901723) (lf 120409073901723)) (node (lf 13356277955) (lf 9150666050922397696102) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 7969786164642314584102) (lf 14832804045) (lf 14832804045)) (lf 3260715)) (node (node (lf 87046201075363972919787536) (lf 116558702215196) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729796874309) (lf 792708308187611144) (lf 57729796874309) (lf 57729796874309)) (node (lf 108203214782563847118798918) (lf 891817185193279550) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490145))))))
set_option maxRecDepth 524288 in
private def p31325 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e0e41287829e2f03dc78b4f9d8dfe1aba7cdc3690dee19bc11a4f998e0639127cbc29d01f60d4416b47518116073418b875102d53e563818e469f2709dc77c4f918ce6118a7c7c5bd1f1b16fc37b4f8b83ba16e410847518ea20982776c5a11dab12ec2ab477f8cce0a523a8c77f0ea1211e78387958fee1e523c8c6f306dd1dbe15381cd062e3b5419e876f104e1e423a5c8350e951cae07d808d108e16ac776872a9f1304440a6813e9f0f00bc1e34f8583b203a27c1c21f04693e061ef85028e63017c022807e81971cc4065484788e2211a03dc04100be01ea739c0451ce53b3606880dd1d993dfe0228e908107011c0414efd80ae032c02b8efc9efb0fd47bdc69709493de62dc85029eef022c7804f758f561c4a385c057011a1c2c7ab4f739e5e07fa77fceff01953dc61508ed49edf1eb43dcc8370f713db604982ad01d13dae02b80cb0e5620d43898075000e3b727b4c2e901d13d9e1b2820e9ecb018c15780e89ec710042514f619e3a07fa7afc1cd011204547804f5d81aa0bd27adc037013d3d5e238805706fa3d5a7acc0571eaf0fd41e7472f8e5e032a7aac7c709491cbe397871700e91cd639a80ca9ea7137429b414180ae054c0a04e618b5239827a8c7170f953d3e16682cf14413cc60a98f309e9b1cac0654edd9dba08f23b9c13709cd1c9e39387729e971c5c3c44f4982a603d4125829b1dcd3d1e02b803b080e01ca7a2c35105b53d0e2d484a89e83070406880e30cfe0cec348834f05e93b9e02b8f070fee1dcc11d8011000e3b9a783c0570e361d047834eff9dfe09023c9c8190f251d3e39e874e8f53209c3d44f3f862e0cf23dac7970f691cb639680ca9cc3032c2548e610e553cf615986a49e773ca41ad4f39820a0bb279bc7170e453cd6158834c84b7022c12d4f33865a0b2c1ad4f3180ae03d40e281f9027e3cbe39e87648eff20643bf4ec780be010c7634f2d8fa21e5c39447278fee1c9a795c105051a0bb2789c08f020a0a347894f2990561e6a384c7090fa13c9e36786ef105220f441d4777904a1dda368c6c3095e14542af86d08e231c443ed47e9907a1fa2792c2d306a520ae416882a8e671ccc06547d5907a1f52791c6151c9d3be60818ef88e6f1cdc41b87149e43123c2d0476b82021daa767c0d101ae3b3a78fc8270edd3c763b28717904e1c5a78bc05b04963c5a78dc6970cf901ee080807a9e33054c0fc4f0180b2032c7808146908f03fc065478d908e1e3203ec04300f93c5e01c80708e4320dc3904f159da60b62789c04b01613c463b6877b906e1dea77fceff0edd3c2e10583749df7016c785476b811e0104058470b8f6a1c26065870b0e691c1e3b587730e0e1c2438987b31df53c3e39780ca9df73bec03a4f0d81960f3c39787af904e1eba785c21d04793c260d7820e9e0f01c4002813e9e0b010c03d4f039dfa032a39ec8270e793c0639e8eff904e1cba77ec7311d0604fa3c5c7090f153bee00483ce9df3023c0d78ece8e7320d439c4ed180e2032c76887129def20643a84ee39dc61daa77ac1cb027d3bce15d830a9de320d43b54eef809e3a423a6c8370e991eae41a87aa9ddb1c1c775c76103f5061e04881869dd30344176473f8e7e20643b84ee7827e01c4772c7391dc720d4389412982521d8c770c8370e6d3b7e38487729dbb1dcc06587090e653b6e00d8ed9805a08d276bc4170101062e048818a9dab087411d418b823a062a769c0cb0f0e3b4641a872a9d9f01240584ecd808a01ea040c05f01013b2e18886d89d93018c15d821f0491208e34e870f8e1e208a763c10700f53b16048818a9d8703941a64ec1875a3afe2bf84e0844f089c36046d1899a1f6c36887118e2220c275ec56903de16ba75dc0a508d93ae60b4819a8e1b20ac386879b06a53ade18886da9d6b1be436b4eb39cf600ca758c2d315413abe110804b04693ab625985291d513aae25985811d5304dc2714ea78d861b42752c5750ded3a8e3ac87d7905a1f5a3f3c7e7108e1d523a3c7110e8d3a8602782348fa71f4c74fc8470fcd3a7608582ec85c70bac17180e89d370adc13a42d58dde20fc38688070bcd07ce16a81f306b53a663328575086a118a74bc82b105a1ff274ac01b005e0f02749c22106453a4602f810900f53a3e379857b042608440ed836e9cbb0e1c72e43f787ee309c1f98c1c87ef3a1c61583f718353a363b588350f0d3a2e06880d50b411e3e41a878e9d13035407282109d0f10241f88c2080fb017c083807c80030024002800108e60fc41e681411d0b1ec4741c8190e7d3a0606d80e1006539fe36285ed1cfb1bbc403882d107d39ee11186c09cf3123c0744e778af611a273ac6bf0a0139ce0838e7180be01ea737c10700be105c03e47f1906a1fc2736c117027508662bd846c8427086406882129cd719cc37b4e6980be042403f4e6782160d9417a4e658946398e3d58e61906a1f1a72fc2b30d1d397604a84850875396e25e84bf1cad39663778353107620f43cc4e57846608b40194e558b061bda729c6ef0fce211c41c4e51844a09d2727c6c30d9e179c726c829100b20f44024e4b84fa39263778783104a2102723c6731c8b15ec37b4e4383be07841844e41823604840dc4e3f8242061271ec4b7097200ca71dc659059e1a7a71cc6570ace113271bc2cf0cb209f2366c6c30d99) (ReplayFast.packedGroup 6 0x2bc0df49c393860cbc55750b98b9a179a85bc5790ded42d62bc9048a16715e427050b18df21b62857c4bb0aa542b608c8182a15712d427050a98cc21bda853c38707c9429637c86f6879319a435743bf877e007c1e450a390821c3c34f50a1809a116484fc381078142763ed8842a1371bec37b50998ae612d42715097886a406284ac17b0645424e3ea88050bca1aec26550918ad60e6c228508f87263a62846c4b509cd422e0bd81bca1130ee427350878766421625984e4a1071bfc2e450818d7e17cc0298383078141fe25984e2a0fb09ac191507b8dfe1bda83cc5d30c9141de381820b06e141d62ba84350aa141ce2bb906ca0e31d74421506f87261382836c17b0aa541ae3eb84cca0d30adc1a650678e021bda832c1f50b61113e24e8657089d418e1c985e4a0c304d4273505f8bae175401950518ad2414282ec50d09960e4c2365047896a15427b4c2e11ed13ca62af904684133ca41aa42038412080c074505b859e0a0282cc26b0c95415e3e187eca0ab09ac18e5053811a021c24e844ea0a30224043904f865e41360f8819ca09720ac75350498e061bda823c4af0a7d1d6e3e1875aa08b016c3d987af1dbe3c3c006823ca087023423e8800a083023c08180e8a07f15d42ab503d809a02ca81dc7210f5940e61e790379eea01d241bc03d00b203bc81b88370e721c7a81bc19701350ce614e8351067140d601d80f704a2101c03a50338bb21922818c57d037d40be01d83ef079e40b67ba8072a05732ac2fe8c9ca05315c42bd8185003602ca813c041016540962ce84bb0aa1408e339846aa043152c71f501f80a608d40188137078d407606a85d91f79171e34985f70cf5170e2e386f30b85406e0e8813ea03312ec2b885930aa1405e08c81d70346060a7eac6631fa940560c1818702421542809c1d906be085a7cfc5e11f3d404630086c0a01f023c0de500d8b021bda1c5c58301690e261c583890d81402e3da83cc9dc73b8c11e5009851a3be2803c36b0ded0d9e1b386f69ecf042c7b35005882a01fa801c713200311d44004fff806e100422380731ffb3cdc04e4ffb8e3a1f442544f6783b23d9a7fcc6650c9d3fde2e985f29feb157441f4ff385660bb27c2c0611f093fc6071820e9fdf15fc37b4fed86460d327f5c34301d13fa63358e549cf307a473c4fe78d1e3f962ec864e9d83149c2598ec09fc716ac2514fe186f20f327efc68501d11d8e0fd809d0e421d8a7eecf6307893f6e2b586ee9fb308f400a83ce9faf123c7de4e79857e39e27eac5d30c9d3f4e2ec860c9dc33b840954fd18cc2193a7e7c40b0b5601dc78e81fa9f9b111c04e4fcb8b5607ea7e4c0d301a20d32149c2930ded3f1e1bf83c09f8b00c41e14fc190021cd438987b51f813f0e73d82349f8301d47dfc00907993cbe2d381fb1e5e04fa775c8011dd53d564008f549f7b0afc3474129825207ea7ddc13f0e9e05b27dcc7f70cf93ede38b80749e9303dc2058f489f6b01147384fb39e861df27d8c5fb1f5f0de41e74fad8f421bba7d5c48d01d13ea632a88129f4f0afc1a64fa58f8e128a7c4c6650ded3df61bf83c49ec70e141c186c09ebf012c149846101693d6e0e788009eb301c47a6cee51de93d2634b847709493d160218e708ea3064c3a8478f8f1e0cea7a1cf1f1ee13d060a98ef48ea3044c3a84f0589063d0276ec05b1db93bfe02d8efe9d1f03fc7be470b88f21c2a383c05d0e0d1d4615187508edf016c3b74e8781f23d8a71cc4751e8538de14e8f44908b120c2c8483d854e3d7a41dc5831d1d20de0e28f88828307140a04835838a3d22416c4731eb1209e0438f5a904b102c743407580ae01d2038c05700e101ce02b807280ef015c03b45e98d8a17a22f5c6c50bd505ae044816a8477016c11d409f810e027a12ec08b04b905b6044816c82df02240b743cf80ba0f3a04dc087013510a60468428879b01741e643d380ba0f4a1e8c05d07a108fe02d823e8487016c121423d80b608f2120c05b0481051e02c8146828701640a1414580b2051209fc059027d109e0468426813b021c04e481d893a38e2268c6c709a1133e36384ce899b1b1c266426181160982215c08d08551b3e36186ce8a7f1b7c29f453d8dbe14f218cc6e106311b4e36186d289971b1c265425f8116097a40dc32d1c6d17b636285ec8bcb1b142f245e78d8a179a40cc0611e09201e4168806902720f441d47bf907a1efa3c0c83d0f011d5e41e87569023209c40847e1904e1f82400c8351e991ede41a88128f4720d43db47a18f461e823c2c7a30f091de63d187788ebf1e8c3af47498f461d223ffc8010ffd1f6e40087da8f8b20043e2475d90021d72407c825101d1f0e41287c29013209440447978f2e20723fcc7970ff11f963cb87e48fa31e5c3e847f78fee206a3fac8190fe91f8e40c87e28ecf20643b347a7906e1e9a377c8450ddd210e42186ee907720ec377483990721bba420c8410ddd20fe41f86ee9ee3016c7b84ef5822a016477a4ead8b023ab274dc0931d3510ee04a843a8173023c05c40b5811e02d2124c063049109d604982749ca3024c72843e580ca0f92059c08f016502c604780b0816f023c05b407f80be01fa71fc0911c7d06160488184830702440c1418981220622734c0451cd139be0238e6e9f4719bc37b4fa182be07ea7cfc5df0065)) (q (ReplayFast.packedGroup 6 0x10341fa8d0b02a635b26f8c06500be2fac1f98be29bbb19a42f94da98cba17b26d3c2e706e9344e42e8d13093219ac42b4d6b87ea10046ee4d698e261eac1e64d63a07602726a5c06500be352c70f840d183d352e1fa83f318610c4e189915e9a0f019403083f51a0e054c6b44d1390ba127c4334be980ca01845f485049a131bf418986da99f30b4c1ad48c186f240ba42acf4b05b1144e42a88e70a25216667c88c117d1215642e885511ce142c42c48e780ca018425985028a27239c289850f118d239e4738519118533e603088c121c12fa607080dd00ca01842d084bb0a052306436852f11822fa2614c2430e7e051a43dce5510f5230607080dd0b4214a46148cf90daa0c4c4608cef8aea3e22460c06500c6009400b83c119de34246b78d671ac6352c8e285fb1186232c8db88c09a13019403081532386471a677c06500be2f946158c1b18260fb48e34c2981ba033c10b831318512fa65f48df098530374067915f042e33e25f4c52f10da017c6d38c2906260194677815317d235d46b583fb110533be03280611a26342467783fb238d369e06e80cf0626085a6cfce211b4e367c2fb8da89c4338d470f85f91c4138d62fd85fd1c69471e463885503ea22da8e2cd63080e35ba8e1cd0523830fec6874d4d80ca018c1fd824f1b392f7e5ef824d17c1351e12782511a8d2fa6031805f1a9a2fa41278d74a37f0a1c17651bd8aee1bda660c06300be331c660824f177946ee6678bc1049e33228dcc23105e1356e0318061061533e6030805f19f230140a98d5aa36f019403191b58ba218328d9c7190f620fd41e6800900e5465632286470c110ce60e383388e0f1c1c11e43eb86f20fac1e64fb789463edc3e540418082465276bc0471dad1ea63d487baa3633a041f251af891a0f926a7cd570496353a8d6c0e501aa085a8d5c5d90c1146a622c91a7870210ea078c29f01e23c3a2a5c54b1d89469629d816ea3470754155833ca343072c08a8146a33f01640e98732a33b12f41c786c0a3370a8412146ad80a20f0c1e384dd08411aa635486f10d5946660d490aca32f07440a3442d8aea10b48124fbb839604540c7814d1f754656080807e8cf71e5c33d519383ea082610486d2a32306ec81881191d8923a632086c090ef23a40938876a31f018c124802901d1463641488050bc91f9e3f3819ca3171b24366518989661b028c1c65b2305461e0218080a30b15f42e25183872e18ac2f2518183b6434a8bfc3992125131e35d84c70bd545de1989176a2fb1bd40dd81b9009202d28bdc43508d545e62e885f2a13f17cc029909ea2ef197c04c88410f86114a8bac673015e0a528b9c3a5076e00ca7c3c01b1f0d45c632e832d05960a128b7c04d01713f9604a80931fc945b65f68d8507de361a8b5c6750d3a179c8b4c80710413b8e7718074a2cf36b464982791b7145962bd87031f11458e09284cc98bb126c34d4c59a2c6317421f8c58a2c711042218d00a2c30254047866f08d1457e37e86d8a1ab43542d7515d8a5a1b6a8adc095011e199423451598fb6132a8abc6690ded45562c1846891bf197c46f51538c9e1944330868e914f0254049865b1faa229a8a8c08f01261dfa8a7c53109c14536047809305ce44c28a5c08f0122160409b81bca277023c048913aa29315e4292907ea28f19fc3fb8732a28b02540498fd4a287450c44486151115450e310862d121d067e377875f033d4506825883ea27f02540478468a27b18cc367513b8afa082c0dd512b812a006404980292255237e04a80930cba237a89cc4af099944de04a80910ae644ca89ac027003204ea899c4b50aad44c633682949047208c420512f908220242f2512d81b2033417a4fe79fce193246fcfd511bd44ae7ea8234912318b43128890a253195c4215127812a024476a4f37806e01cc79b88268e231c4426651258e1e2102835d06b107d448e84e84caa2431b0c3668829223f201440986b70bcd447615a82250491446e7a391199dca04fa26ac10b147e087c157823505da0bc433485d10be60d7c80386c105f60c2426a81b11cd928fe15791149467013405a4a25947e28cc1cb8a24a22f022c14c8732a22b087c124511382160d9417651118bfa0f42887c115219d44362ba90aea217023423d8800a21309446c85107854e075478751058b4a163a881c1e10636060a880c10b03b603a287fc57b08ae1bda87ec10b21f7077407450f9855a0a1c87bc22104e943d601790c91c7a04ea879c655217143c631285ed1c9b393436750ef87ae00ca876c06121c141b625d906c9d5312cc75448dd80a63f72460d0ed11820e6446e50ed87360e5446450eb888210fc62250e9865a0b3c72c50e78d3a4396387882ea05b40b41e650e3989a055c61a50e180ca141286fc103189540de23983f5206e0f4286ec03721b7110404e50d98a76109a0b5c1cb022a05aa86bcf51094943563ff8842a1a7024c15b80e8a1a31994325412b880a132409580728e6f044408a8c3682571cdc09550cf80b23c0a866c279043a096a865c053006543262ed86c0a18f0b9433980a70529431624085f7079d430e07380d50492007403f50c18d2e0b6a853c485214d3a6e18d8e9a8eb715bc198809908a61d6c0cf50bf8a4a14ac1e050bd85220bde08280b485df0bdc06982eea1770cfc18e4aaf8b06) (ReplayFast.packedGroup 6 0x53c032806300aa368470d8dc91c3e0a6c07c8f1703a6400a5f8cbd100ca018c5f88da11c363724700829b01f2092c89c4bf180ca018c2068d4d1b3a371c6ff829b01ee44e25e8c06500c22f425edc2cf065a0d6a41ac83506ca0f9c0328bdb17c72f8c20084071c352f8e702840d1c0d2f6e06f80cf004a005c68982f30ce619c41e1483580ca379c1b2892b0b7a0d947c6892a89433e3c495412981c204a40328d6d081a359a094c0e100ca01842508129106a07145e8cd05081a342a41ac0e117860564032806300c220d46ce8d051b8e044478b87130e72050241ac0e11786056407a806500c6103424981fb0eca1c5c41a8f171b4120d60328dc8825320d424980e1081a12845e1815901ea00e45e88111038a04a2249c5a309252f4603280611a1520d641a84a101c22f0c03280611a0a04445e8834f1e612f46092806100ca3414088815901ea00e41f380df019e009400b82ed155e386c2038d4d1c0a01c41e08715098a3b82425c0651bcd20d625080e11786056442544a181c22f0c0ac80f500ca01840c68197031e12846828c9f1a6e0714789806100ca34140318d9d1b8e2f445ed44a181c20194030840d1a160384206806500c636845e1818d01c21034250819700ca20d46504bb38aea11a241ac0e117863c4c0e2840d02b203d40328bd1106a2f8c5d984711c2920d60678017016610040328459106a37025f1c08d1b8a2f6e1258ee697a30194010829b054e0a846de91031b552ece0e2811102b203d402a8f028943063c0328d3884b71c8404d40e180ca017c5e18c03239630740708be304b6306c2d1805f00ca01845e881c50222053409f873d0eca1d0c3fc80dd019e008400b80fd03f606340cb818f17662f6c05980b1030a40a433985390dee16dc60f84750b15096e02f806500c22f445e18c0301c22f8c0e28111029a04fc39e8765183603f424981fb031a065c12d8bb2892716a4250425b80be01940678017016209dc12d8bfd17ed096e07e805f00ca01845e881c50222053409f873d0eca1cec3bd806317e20374010808b05420874867825b09260c540fd8183031e2f6a24ac19709292ff60678017120f0a2c058449581de0272070c06500be01845e881111bfa306c495805f00ca01845e8835d181207440318bf106ca2ff414d91d701fe0384780883d010e2f6c0d28bb281c3017c03280e101ba11d42498471092a307c60c89070b4215043308cd09bfb019402f91cb183a16fc8eb857d07ce14946fe51d780c6018406e80cf041e0d7418651cb80ca017c4128c1aa21f009400b8579221d37f66fe91caa3ab065c3b151d3829a21b28e8c537239f15fc8e6c4b309cd472e032805f1ad6303c60d83ff184135ae66d8c1707d230aa66ec3ff1835336e1f98d6a99a341ec67b4bc5905e1b4a5e1ce1d05f22f0c66d8cd100be2f1266dcbc300be0fd41f98bc88e131c242534bc380ca017c8e58cdb1786103466e51cb85f2387281dc6f70daa14da70ec05f1c3a40ec8e58c04a07738741fa903a9c3b01946f2805f00ca387460151cb87f637ca8e4c0f704960a6c40090cf0e26001403851c780ca017c8e283f7238e0fc461551c587f247128e3c06500be0fdc61751c587ea0fec71351c3843a3b7277dc2a11df544e60e88ee6a21f15ec1e050e18cda1bda844c155038a07fa5dbcc2308862eda7d1c17b063d3d4e2af91389c3b01941fa840d1bd1385e0128017078a19bc1e04dfd804a005c1e28fa30781379e6f3840b081a38726f3ce17081e386a6cbc7b10f5e3a0c787800b027d35ae1f68c129ac31afc2814d358b9a1792683c2a71dcd33f61f78e0a99ef419c4954cd187f6338a495c0dd11c3033c10b4859838a30d2250c3e710b2019402f892b0942300c2058d6b1bce23847a98cd091c324ac02f80650942300c0308cf7029e21b2431c739027d12864318401081624ac24984990942127c1f3885900ca0184436908911c2341c7a98cfd02a63582470c0dd019e01940318061004a005c1088217034606c41b4835d11c21bdc33283c319fa365c6fe883d1a69238637b866f0cd22382844c86d10c61034495806500c242240a78d0aa11324ac431840d00ca33727ddc4b30afe4222435c4350c91218e42c88630a2e14644354d4b8a9a1682431c0651256017c0318bf100c22f4424984a101ba033c4318be30422085c1ae8c0903a20a9c41e8bdb034a068c5d98bc3010e0444780486387ce2164032892b00be307429b806117a2126461083ff181e3d4c5e1814d10d6215c31583b910c5309633980af08d924ae24f892b07ea0fcc1f8849309320f9c42c805f180e30bc29b83f307ea017c42c83e707e230bc1f48c171ea62f246a58e3501c203740678fbb0e02085c2d08df1029a30927ddc05f07e60fc41fa8c2f07d2305c26d83e70dee344e01280170cd619a41e14c2587e60fd402f885907ce0fc461783e9182e3d4c5e48e351a9603740678c251be2084429b82171a2616041b486f6984b071429c81111f7604fc5ee873b0a9a1ee481c8c248ee716043b9503986fa109a710c1cb221d2fa62b986f690b30c4c5f4885910da14bc46980dd019e085c7108df11c6a053481c82f92077019402f8c0307e6301a81cc06500be2f241f98bc2a05f15942d74f4b802a001c81c4e3580ca018402f8bd707e62f42710c06500c2))) (q (q (ReplayFast.packedGroup 6 0x3cca8f2c54f0d81448e3639122a3c7012c05c51e18df21a928eec0e701aa47728efc33f063d477617691d895ab012c05949d195aa15bc4e8518b8c2a462a1abc75f0f4207c41978323063a059c199904d06ae025c1608294a3b71f6c26851d989121aaa8ebc4c30302154a8eac65b0925427684e84d0a3a710640238420a397061419151c786960c728e2c31d03c206128e0c2bf0d55187e31b861f149d46de0f881ed130d259e4b389d69d2f16bc74b86cca367195424950618afe0eec83048d380aa234a8d2c1e10699466e0b381baa32712f40194f3b9e763a9a82ec58310521f5482e5191899e46163ed880a9ca7394c794517b871e0e042f951798d7e13fa8bbc3af22f145760ef811d0309456e312869ca29f204c89cc8290da536de29784fe9b6b36d46a885a91b6d44460198825897e1b021fbc3f710491f4e2578f290fa6132a887c4bf0292141a883d0931051441607f8f548da3049c36851018dfe171287fce9f1e5143ce0718216a1833a5c369507b80a611b283cc3b108d941b60eb80e897a30b9c5e850538caa1bba81dc2d3214540de41486cc92cf07bc4b3502980aa21ca461c055118533960eb821499c3331467085a919c93ede07c8fb6a04f15f48c850218ade45da809c51b23253cbe0e48f2e9f9f03e47e744938c2a124a801c0f92365353e08387309a8f351c6a740f1810e03c27ffc0ff21813f3602d91069f4303d47d0475b8cbe1d6a7cdc47522093e3607c90369e7f0a8c79f45c78902171a747c4771d1d1c2e07c870a98170cac6054f4b8216404a289c5090a25336e1fd8cda9e2f073c8d24f098aea45ea781c48122213b860798fcc9d730ac48804e518cae414a71cc66b0d5d38de0798ffe9c6b03f471c4e1f81f638da422c1d5108938762bc914e9bcf15dc6f34bc388e22f0a48ec1e3123938660f18bf0983716fc60d4495807a1252612c5831849369e3808da69c2f15ec8ad4e158c2643ca703c57720d9209e07688269c0b198c83c454b83c6152a473c52911cd380637d915c914f197c4534dff83c640826fec2b51ca137c635d853e9bcf05ec2aa4dc9891e371e15c80e88b5b12742d64dc58dbe23fa6e0c5310b8136f641586ce9b57082c8c24da18a4e13826cec531096a42ca6b6c6190cba42e26b5c8011acf003c1e6423f9e9608fa683c1531a0d353634f90e50da5352e07b87069a733b940394d3786ca219a383cf4b0e0d344e24781e90b41342e10e919a9387270c193832b13a134162bc84e299ef042c2e146318c4e18c2650c3f517c50fde65083f699a3042417a4825994230ac4128c2e994347146f34c9f89fa0c2a31ac631162618cc51446318c6a18c45294a2387360e64511454b8242152a39fc73f0289308e0809026983f010c7364c1d844208d260cc4b50aa5302e2b18eb897ef1b047b18bd38bba00ca5e8c7010d552f0e1bd843f084d24ae090854f1d8924860ec81031e1124762438d4a91db19942ef84330c9121ee176866d05e9219e085820f042e0bb417a885d8afa215e37f90e09093013405847a787fa111c01f80f308e60de41f587ad0f5e1e9c3e5839d0a1e128a41ac2112092083a338c65b0bc9124e36485cd231a1b3a1f7c65b1c9d0e2e0678017071602c2094c583037d0156030805f0252015471a8bd280ab0154094806107ea4702094c05509260fbc1fa83fb0252382a250c57f09cd124e02a812900be35aa1b3c55f095e132a094c36707ce04a470e80551786049402f849310da053c33884a10a5220d45f284db07ce018c02f8bf30bf62484318891d1a26452467b4835829e0f9c2508111024a017c2fa8835109230645f28c2308f20df48a4805f12560d741e98c0b0f6207447418146906b017c41a8c1b17c921260a783e70942136c37b44a180be009400b83c50782385c42491b70941212636a8537106b16fc5f244a180c6017c33884a111da049c43d467180be30aa250c5fb17e5124e8e98bc286cf0f9c5e184a1029a124c42e910f06ce215c24d88671a2641ea1b3c3e7178612840a6849310ba443c42480fd038a01541f983f500c6017c21e867117722fd42308367029a11cc088829b17a10d9e02a805f07ea0fcc5e1814d038a03f424986711772387406f8bff06ce3caa338c03d23a9128602a83f307ea0f9c0948e1d17ee12846f880dd019e017c01280171256084460d883507820f0c26d86f70ce202d45dc4835802e008c2c18c1f0ded12865fb805507e60fd4094805f183a327c5dc883508c2082c2504c9f82520f9c02a83f307ea017c012801707862ee40678017106a02d4105867109412fde02a8129178638740928bf72292136c1f38025002e008c60e892b18361bdc2f883c3183f19cc7cd4c1d87ea37c260dc36912553066012801708ae302633183c297fb04948a44bf787ce0fd470b8025012e2fdc00b83c108aa2ff46f885bf21fd2ff61f3903a97ef0f9c70b8025002e0f0406e80cf17ee39dc2c182111be12fde01280170782385c234470d8e1a1b4a5f8c54d03092f460e280fb219d212e3db867e8253471c02a40e183a604fa02ac0e100ca01546f4840d1bc9015602a884b01c101565e180e100aa04a241ac0dd019e005c1078211016616f4230904880ab20d4032806317a2053c088884917e20d7449585b900aa10346ce8dc71c323c5c0e9911880ab) (ReplayFast.packedGroup 6 0x29a2963ccbd0ba64b6415882ed019a4b1a96cccbd0ba60c7404982ad05da4b1e067914ea533174c33480530be54a3606a82ec997b19a438092990e0219a48068cbc9dc300fc7704cbd8e0219a437b838b0cd232f41038201251a0b9c14a870105ce453413292d911a603a2946d28d197a069c0d892c705f54b66334868523b23812963c35d063d32f61188cbd251b160c929c6690ba6427c5134cbd8aee1c0429b8cbd1faa38143428cc505f20dc41ba83431a260bac8768f6c998b0c3c17d4cbd8ba6160c334909e97ab0e040194bc797aa33145e38153197933b609f8513801620021c5c5130e0219a4962823100961c04334838b0ded2576286895c8717023c2c1838b016a034406a830f25192f565f38bd502b233b25f3c14d029e2f9a911c38d0875453e8a786c0a43f0cb496e514f904a494a79ec32d244536d615d824894f7122c1f24a338d86453a289c5130cd23fda513c5d325cd251e18b89469197160c2198462918f12fc091488382ea154a289c51307560ee42c092d90cd24a6c04782311466033c09b88831cad22de097888382ee487a289d0a10a261a0c7024513a1424b64334929b0082023c11885d31c0a1a14343864f1e7a3cac379851305f604b40d481af0a6e3d8c8d78e5707ee037444e8883118e22dc7768db48a273cac88e90a11c0a174c026808f05f23d8c1e080a524c2144c8d780410a6e0fdc04792c7243e05cc0d280e9119648846e98a27159a0b2c53d52e7845a4b5a972c329065a2ad2970d2e11cad4b8e34186a89e7b1abc79e8f38a5c304b417d4513904a144c72b52df8cbe0a1296bc66925ae381296ec2cb04f549de93a9276823f0c2c08f86c0a5b30134047823125b2041405a82ed0752037c2f788251cad4b6e1f9840d18054b66118804d011e19a435486af0de64b64850838108b2122451991a9019e04dc72b8179245d4b6633482310d5208b42f792d78c9e1a1c13a52d5825a00ca969c4ef0d8136fe25d92b89b2b36fc606824b1b294b4615e8248a59f36cc70183171a854b3624786a8a393016c8e452bd83ea159c9665217a57a485a7e7c15f1f9d4b3624c85b0a59715942b38b28a593301c6dc824b1b21232e44188cb0c422342914c5811c7a00cc09784e28a17142c913d229244d4b1e68985a103ce0c32285cb1f16ba142c5b852c583661bda961c0af22a94b061938318a57f15f484d4feb82361b025fccfeb1af6093c5fc52bd83ba06e295dc58320454ae62bb8550a56f085c0db52b5a4ce42942bb843aa04f080c07480a3204d4ace26185529fd709341288bec86830d047f552b18cce4abe2be9048a3f747d48fd52ad85660bc2955ca970a2a25624c0c9810a224aa628a897093032c2428e89808a7b12bc2af853ca3a710848e98e70a54f015444e52a582f6155a951cec708354a86315862d0c4a28b2949c39b2525381e2c98e068daf1bec29686d6a53f15f42e4453d8a7a20e28b1c7d522c54a769328284a5371bfc94cc57d0ded4a5e3dc87c8a52b1bec29a86d6a5270e645815291872e18bc6d4528f8b02138a946c70105c60dd278ac6991e294a2e3608bd38bb62f4a4c7c515131d4a2602983c3006208d25e2cbc50bcd41fe293907ea50f014c7e1528587be1062941c7810f314a0625e90c8a4ff1c047f4527d9e5a128a8c2d18506cd49ee3d1871e978b20245e2527981961fd42c5527796be157c5a952758aca15745a65273900e1ff2933c58324cd49c637c8ecaa4df14bc75a526d809e3e0a935c52f0db949a61969230a4cf19ac85252658f0a2032931c50b07320d9a8b4d1690d3d39661968e589f5701947d551338b0205ec899526182f6487a92fcf63078549763578f7f0839496e1cd836724b346142f65257824a142426652558a02140c24585a0889b126c226524d85961bbc72c87850666493413e5253897a395a928c63305a63532927c333249b096418e524b85a629aa924c4bd07ae0e428f3c32d03ea479c3775247859a1a72922c4bd0d81490e24e8633059a3532920c4251e5148fe18882fa8a7b3a7c29e523da45e48ee02681bca4730b3c34e52358ba248d291bc3df084148d61ef8608a4670f7c306523183ea0d6a917c1b9037a040c05a522d8d6a448a915c5d10d8148a628685110a2a25ba913cb530a2e2c22912cb530a362602911c2cb06a51f4e2af87d2a443389c6b985a91c6145063619140a43f485c18f81db03710c860488093064148762d48dcca01f0244807521b842e06ea90cc0e701aa0bc290bc1b9037a040c10b52158c861b02909ce8101ae16828bbc66f22ed48460b3853e81630124058520f83de066a353c2af0d4d48362ee86c093ab27542ae8567165d275659a856116bd26762ae899c93a7274c2ae89d4a4170e4c27352098ae612d42709099070201441e1504d81324132903c6c9168148161a4831ca407480c2b3856913e5480e598856f141148069008b350ade2832900c5670ad227da8ffc573096a47f6029804f09cd47ee5a68561165127b62b089ec97a319b45e851598cba204a405d15910153aee2c18ebaa3f3157c2b58b2ca3ef196c1cd9122a3eb157c2b58b2ea3e7201c3cd51f180a60f128f7c39b212547b608180b0a3d715ec2e051dba3b6202a8f4c56b10813c8e2e686c91e4517fe33a83cb0bfd36d61658db49e7b3cf435751e78f42)) (q (ReplayFast.packedGroup 6 0x44c63398e54a1d319648744be3811e024c898492387f62f8a48fc0d901ae247a445d1451115247e974834c922f036c06c80950126454a487c19103f5233626e83c491271ebc1e7488b911624dc18886d90de23f92445c88b11260c444664893922e186444948cd8126025406d80d90db21bc437c8fe69117248c445890f0c5e18a4466926f123d4e9e8538468a74b19bc2f953a38cda4292571ca070ad22d7a4e9c9d30ad2158c571502384ce0c72411c3a70862408a30dc6c30c36208a9d0c2fb009e424a9cfc6f50d49456e32a915aa4cb197414292650bd53ef62448fbca73b14ac9cdc5930b8143c632a90f0a73305ec8ef4f759eea4cda9cbc7ab0f49358e07993370882358a8acc0f922b12d46110934092ff2d4428d897ea72b143428a89889da703fc769509384d609cc11a5037a12640da7e2c01d1f894e4e1968352a723041c108531b891e4c6a8b4d1690bd94e3e21a8de6a5f3078c97c538d8976488a5f2c0f701f603fc5f2538b80ae03dc14c80caa69716049a547a986f610a43d4839ea71345242bc852500a213828f2d1e506454aee2ec92baa70f16042734da1896636829c2c68320654e0e15382409a4f022c0448d26a70303b403a537f838e03f439a537d872e19c27e9c6c70ada204a68bcfd30d1d293e00f807e8c27293c3094b7f832e064c68b461396fe294c52e861314b14396872869e949f4df49bf8a510c36293a9bfc6150c4a295a9bec6210c5a18cc5b94b7f96fe2de430e8b7496ff18643148b7ea6f718bc5bc4c7b849631ea9bcc25100ed4dde2bc85c8a6eb089c124537380560f0a04dc03701354dc608a816ca6df121c2a691a6a02b078418d9014a6db121c8d3536b8a7206129b3c37d08f20f3a65dc03700e5302600d9366979f00bc00d866518112f0665d8bcf17814da6045808918c13b4e14f8ed31ffd4d9e01783c29ee707147b9813ea6cb199c95f4fcb81fa3f2a9b1c107042d4d867c19045861e013c17d4edda08a0f3c00780151db94d7e1598f5d1cbd3f8e1f88fe2a6bb264c999c66326654d6e21a903ea6b314542b6914090ab03dc42a8074a6af11c425253558ad243529a9c5790dfe37029a8c56d024e1342890c6250caa1b1489086b30d620b5254ec13705f52a3e2bb90a492a3121c21d494f951e2544286894e92af2a5454e850f12ad2a3e28d8515151d4d3e2bf846ca69b1764305534b9c7a13829a4d1d90d0a19229a3c4390aa14d1625f8502a6870cac40943738e020dca9a0c05317a94cfe030831f023a00ca99ec5fd0bf237a26a5c29b1a954cee108820f0af6401a7bdc0ff1ef54ce60d481848e5f015c39743eb88e60faa99bc47906fa0f32114c275045219227d0c5a703923e82095c03902550d8e1b186f6a66b074c0a34cbb82b2054c65d53338ba6192a60cc57318314cc607b8074a65f0cd41a9532d8bb24162995c567102549862bb9260a653109432445ad8ace16b20fcc0f503f23c7403953278766377273ece7d0ce1439687286cea64b19745e24ce9829e05345f54cb980c6018402f8bcd19d2056417c8cb88e231c4436650598cce4162981c60725a1400e23990029fff0a7c7ff4f3f839a3cfa977c57725dd4aee3309302a56702bc95d52a58aee4a926d5c7031b553c263328f089ca3159c72848e18ae2238287ac577256542ae2b990aa9e0b00c487a4d9785563c12233c0591b2d119623386f508c94566200803b00e540b60a9900307ea3a0c0a08013000a40b2710c0891c41447e362915885cb1b1488f42df85ca0b7c07453238ac220fa74ac0511d2a04ea990c04300fd4c7e40285eca63b01441e04ea38ac612bc09384cd1d46302a98dc2b321f94c660f885690b5d486e048808f24354c5e047809508d54c5604880950aad4c4e0a4850314f61402988c14906154c3e23d853b20714c36048809301ae03647f68320a61317541d585f2a04b15dc8124bcf82b205345e75307841640c2980c4af099d4ae60f4834ca04b4ae42ab902503c603a21c5c231071522de2c088b7006543ce06990f2a43b075c762500f806605dc18f4391897a0e42754c1bf037604b4980438b8716142490e8ea90cd24a6c285838a997b1a1c97686aa91c3164c857438b871619a494d47d38dbe1b84560438b8fa632f490e838b026e06f40df81d711c248741c58cbd026e4c148079307261a0ee4984530da60a139c985c4b91cad4c2609b9305037e403c72b8a2725de46b421d5307a5ee395a982c3ab096e139a981c6830c954c060488032a5ff37f430552fd83b63f2410b52e98122024c191521b819a035c90d52e3a5962d4c2b58b348fa74ba497185d3243a0e2c33488d325fa17cc119822d144e0e4c5ea8425214e04b49778537037a059c96e83f716121f4c58552fd91a6487433485d307164bdc11985f3045a2f547ea80931ec600ca5eac09517a94bee2d0891d25f307a418f52f782ee04b40de52f58aca290a979c5650b614bc60858216a5df04b40bc81bca56705e495952eb89761b02946c0e725194ba690e8cbd071619a42e992e925da3a7417680cd019e11a421981bb25d606fa976c2ad0566192a975c1191cad4ba62e986690dee1a8c84f8e04a5cf0ab413a52dd808e0202929c2f91bed487692986f30791355690e8d54a58f0b2c12b52538b02160c96392529dd3038c77452d9864e) (q (ReplayFast.packedGroup 6 0x445439b8c4f260617d4623933508fe1d0c3da83d0867731445d480d101c609446208c3f222a0c0417e8c35067630e41b2911305ea0a1c95d494781c609246289303188e17d40e080d11f6a2ea41fd8947189e11fc9f68c3507a23a140a2494783ce07a40ee8c35067630e2192c325128d3c1e33f8e679d9a2ea233fcc4d21c6057c0ec8c3884833144620941b048230ec33f9402848317e412782a90382090461a81d9187203d4a138c7484830aa40e081531872075c0ee81db186e313c621808904823bfc3b8877501ee1e4c3cb8d979b2e30fa33fc1531872310402c867f01f2312a33fc1db18860aac0ee8c4f0906075c61b80890382032c39a87930f2e399c33f85f5223a3cfc61e4e6781c61a447338c3f0d2e312a289cc5106772ea407a833b18a6144c51f94310bea311c1fd942f189e078c61b8f410e863a0c3da871900e600244168c4a908f3d0461b45138676314c5d480f51886070407280e3187e0a741a882511e0e1e543c583391f2e0b6c18a82770d2237f43478c3d0c0e0c5c6238c37285e078c627433b9752310c0e0942b0a260cec61f4513975203d4a168c3703c6313c241942b0382037406b8057043e50bc51f8c470c0a1b0409090cb188a3d1c88d85130e250cee07a835104a2211c19d543181c6181c88a542f81ea11fc8168c4aa85b50ac5d4941b1dfb045404481c11df950ae15282ab053e30f46218c3f28530d2c87c53dd80ca222407490d305760ac461e8c3b27ba30faa13c40d18955096154846f0cfd508e07c872e847f0fec12785fb047d50860858f84a82311c4a08481787ce101c1f2837f18892046629869708ee03fc2fa829701ce0f7c40b8c3500b20744a0f8c3b056a30f44089116a83f074402c8c291e1e3c0478f8011048530a6005800d1851205e1f08816a20b1a5c882541d8d32312a730c4751cc1506e23b8c4a8e570c6c39590f9187d50660848c3f12923144126894ba7d630ea4a4c1071872312c0848c3f082a3144626869902aa16ac4a589490dfe1abc37a9082a82f3124a0ac6470d811cae395831b0a964f6aa09c4f1189950461bd84288e5701648538a7b09e231240178c4d220605540c6872aa81f39a461f4ced8f961f1c39e8ceca81b17ec628540b80be0424074540987ea312aa03c08b05463c3a865cf63219550166209403860230d2a00c0ff07d21f2c63d869918a14ffe2798c4ca7fb1a3c62953fb81a6035434753f987d2311402383e701014fde23b8c52a7eb076c43353f386ca31029f8c0f900e94fbe07f8699095139be1fa83f107d22ea46268e6f18894fb61808c40a37f0ab48df53eb85fa31029f4c37d06f6311c62293e78826020a8e1c08b23854f9631c8c4a81f703ec0e49146a7c711cc62553e181fe312a33dd3e1187a19ec77d53e1891607a402f90d3020e30e40e293df89fa30d29eec5f9049a3bec3ba87970d2a17e414d8678a28f1a542fc824d0536451c006823d0cf719ec3ba51478536016c8a34c758bf23b8c63a53db8bb21b029ecc2ff18813b8e001800d1dc5431604684711ed53ffe209807e909730d48718ee68c7331442e3c29f01fe11cc02e83f3109618e47ff8251049a2ea46208c3b1ce60bf461c8c43038e4f64862800f0e6a1e5c2e353d9853e1ecc3fb85c68c7318e4128824d1752310461d8e7305fa30e41a88c428c7317dc1f9829f0d2e11cc31c83cf102b1ecc408c7f70cfd18e634b829f0bee11cc31c88150cfd18e61bc8c45002a002434b829f01fe212c16c82770bee0fcc38b8f1f102201d411e8639175230ec2f180471f05212e2fb829f0d2e11cc4258786902f0aac23b83e509fa13d42fa8c4f189a075433f8f9b0fea205a9ebc69318953de67bc850682d746843a7816aa7ab028c0df517d8cd645f29e9c2fb27a3013c09d53cba796264a9e7c953279b197c4ba53c98cba4f229e5ca0f16ae2b147518b60a793196c545494d8cb625325a7c5150a362d3a9e3c4ed0d81089e27b8226996f055c0ae815f196d3c6607a8f18a78b0a747aa4957929e255a9e1c14b0a01220e2bb8882a783160c2314cd7a1d6335a66fd3c119be110c62553c1888e10fc62453bf82a605129dec1c502894eee23985ab07e212a29dcc01f07c94d5e08890cea593014c1e34f3781da3cda8ddc43f18f623de47b87c898f710fc9ab4c758552093c7b54bb981f2102c2548f5100e52ebe867846700260f325d6cbb918ea2ebc1268bac98eb093c1288c749773322c63d8bb89a8f2fe49644ccd83c6150c0c34bdf9a8e2f7c5f54cc98b42449c0744bbfa3762efc5e4824b19992efe664824d177d4ede124830ca76b197c1414cbd8cc232f29d9cad3065e0c9c4e04ab78dc22ada0ccc19922e129e632d8a7893570cb419789aaa7631cf477a53af87ea0fa460b454188aa15049b653ad83e2302a8a1c09501263f42477c49d0b61222e04992bb11dd22268a28888877319bc1dc48899116222285bc4af024e1332682c0290469222e8a280932576222a489c6ff216d23de3dc842890cb219428a88ea877315fc1dc931691b323dc46d855d11b123de2b0856711ed237e2988d049117450c44548a791be229c54548918e02455a444c88b112222243198912912322444454559812a024c04891270ab21bd435f864ea7571bcc90d4cc9849e094466453a98ae21bda8a9c6671fc9) (ReplayFast.packedGroup 6 0x2ea488e85f50c0e20b46234f3f83a2054c7838f3f0e261ce49df4f3f8a260cee19d80729e0f074402c851300060024002813f0e861cf451f87b50bea20b4623860718a63a1623b82ab1e1d399e12593309a73311c69c85f718a134e6623837908e60f9c1e787af0f9638d43498c509a0f3114623837908e6017404a83e70a2609042438d0718a634e461c841d00be0424a058f651eda0ac461d8c3d188617f40e38893280d34e61208e730216106c2dc93f3042d341e24382410566502c20e4a4f8f6a311452783eb188d293e1f385ab149e313c23a8ceda7de3142527c3e70b56144c628869927de12ac23b843d18a6190472e85490d8125b62898c4919be11c4251473f891a0904159940b1112314239bc0f502be01ca33fca3f1875119e23383cc8c37314430d838706fe3114625846519be0ffc4b6461b891639cc61c8a7b09e213f46268c350c3630ec3038c5318a222243958c4b08ee19fa395c241052e0a7c395467f838a016428985ab0d26102467684a88c37314433f8c4b091639cc61c824111120d9430d829705361caea058c3e8c3729ec2fa84fd186a071430d8c430a26470c7108c3d0e5630da33fcc4b09ee29ec23b901118a5186e39f938286cb0934a0742419cce0904625833b881a3142120cc4b048211d4627861b188e504c625824108ea313c0f48c4303ce30d40ee8c3903c61cdc30d8c4708e2312428985ab02aa406c7b987431a721f4434884ab087a167c72e42419896070433f8c3906762ea41208c4303ca07840f48c350e6e313c1b28a4f189a04fc3a187f91f35293e19d8ba90c36311c20a8e8486cb186c62380d102aa313420a87308483312c2898365149e19fc61c861b188e090461d805b03820a9c06587671a0e30d40f38c4f0b5239843488d3903fe13d47834d3981a2038c1a7835105ea30fa683c2411876312c2898c75854e507a527cc4b0a26090461d8089018230dc0ef81e1186a507c621433b8cfe30e4625851306760224001800b186e077c0f08c351886054c69c901a8677312c2898365048230ec0e08c51049e3dac153833a928f1f44251467f9896144c1b282411876070473981d703b62ea461b8c4301120a9c77e8f6a8a2703e407e851286cb17d430d8c471896090461d8365175239cc61c867f082610546288c45189a17e42d58c531da2186c6238c4b048230ec02d81c1128e293c06588010fea1f1c251843d1cba14e42cf858b189d293e1208c3b0542191461e49479896312466f837b11ef23dc251467f8c36311c07280d1149e0f921b2c5f50c36311c1208c3b0382039433f836507ca429c1bf8c49188a023401d8efd0e5d19fe1208c3b054e08e419dcc43128e365c19d4365848230ec63a8c4d0cfe314412783650006341a63ac61b188e090461d81c108223144622824f18ea00ec629872f1da3022c0468c3d107b1914624461b848230ec30d8c3503ca310c1538c4b03b230e407e883d17520fd42398f3f0bfa3b446294f3f8e0e3bf61278c509da3312c30d8c3503b230e407e81df186e02240e082411876016c0f28c43054e079c627883d17520fd4730869101ca038c2fa868e907b20f47424ecd87d23f8241ecc4b08e6186c61a81df186e02240e082411876016c0ec8c3901fa079462182a71e1e1ebc0f38c4f01ca038c1f38e610d220f4478185f527f91f961f3841718a23ec4622461b98961f9461c80fd08e6090461d805b038203448168ba9107a310c0f08c3701123b3430d8f0f0f5e0f441f387308c373b3462587e5187220f462181e9189e16a423980fd205a2ea430d8c4d048230ec15482a10536314c61e8c3f1da20f9c20b83d1188a1ebc3e584a30c8a337a768cc4b0fca30e423980fd205a39a45d44ecd8482503461d483d98961f9461c847301fa090461d82a7281a507a3f2cc4b08e609043f28c3a8c37312c23982411876186c61c87e59ce6075c0ed8ba9186e310c07c883c8c37312c1f88473048230ec02d81c1171203f42d581551d9a1d0c39e87b50fa21f943b283cd07a23c0c25193bb0a3e148c7e581ff001e195c2b5832f1e1e0a6c30d4ecd82aa4ef2742c0d10e61365e7728076928f076c0f28c3902a630d21b2c2411876093c4a38c4f081e01dc38987170e723f341b28c429a0f19fc1208c3b00b607047688089186e077c4254c75849e0aa463a4947848230ec0e081e703d2077461a8c431a0e30e2423c40d1b2d1e3e37a86ae8a2730e47398ba886cb07040f281e1186a1cdc09f433b83b607940f08c39108e30d2120d3ed048231442898c531efe30fc34a8c4118a60a7c7398c390676070417e8c4306a2387c3c78786864b4fac62142418a26314c61a8ba904820d941924513986a0344071821f128e3ed45d481531872075c0ee8737189e144c99a4d9788ea1cba289c7430f6a087c12493030bea311c628847f07f60f42192cc3903b6310c0ee8c4f03ae30dc07183250492251c2fa8c531dea120c15587411dfa1e543fb80f71b2d0c9661c81db1886075c61b833b044a0c9461e43659752054c1b28c53043e251a1b2cba902a603d40e0941b06ca000c00290cf053e0a942898c3f285230f21b2c153067603d40e0836500e2002c88c43658482015c19d81c101ea3d647688c3705560784621433ba80a038c7668ba9067609040a9806f18a630e40eb81dd043e))))) (q (q (q (ReplayFast.packedGroup 6 0x4ee207dcc4b01f6311c62885c7187e39a42158c4d01f6311c62885c7187e0fcc34985131ce630e420b8c451e0634e43d78c4f0f96341c1b2442b81f6311c62883f30d26144c2408e7318724eec3e587af07a10d9663d8c4881f703ec2158c3f090619d407d8c5118961a4c2158c3f0eda39cc61c848b189e16a43958b6b0b8610541b290c318751cae33a80fb189639cc61c848b189e16a43958b6c8edb39cc61c848b189e312c2d4848314ae2924395d1010cf71bfc9cf448387ba39a2215c0fb090a31240468e731872122c62781c9189616a462886930a2611bc06a867505820a7c354842b14ae22341ee8709010643aa215c0d501ce31441268c3b222a0f7439840fb98a2222402f814301f63dfc61f824d1876011410f823d871200ca07dcc511112090407d8c3b047a30fc0848f64847b03ec61d8e7318724fac62181c706a2312c23b8c510d2a0b0433a8c4b0d52223c4468ed281f73144444872b1ce630e42158c4f039203ec6218483187e4f8434a823d1c3d120e2158c4f1ce630e40e4848318a22224395805f048204247b68c3d266a470a07dc48318a222247398c39048203ec61f82b1281510ae62888890e5639cc61c842b018e071c62193d70cf510ae628842b187e4f84a0d9146847b016c628888900be050c3c487871e3e410c11e8c4904360e1c022803288573144444872b00be09040848f6d281630f41588c431df61dc43c9876d0f7204240a182410ede0cf461b83151d8a14e42a68c4908fa4fa421543398672060a7cdce731872387c7b54baf853611cc1f985fb27de1f2c3d78f1f1fb1119e23981c502aa0fc4233800f175d119e0aa83f108cd3dde24482b328153cfe7398c390b5216ac9ff8c4e88cf07142334f0388e60fa47d74eff9ce630e4239848f189e4fe42d48cec844f311c61d829b0a2611bc31c8c530912123c6248c4f2036089ca068edc844f072461c8e7317524cdc3d987b51dbe1c74a1341458482122c0a282af1a96463a0a2c4f1189a102c61f84fd044e30d487193f70e261ce412482bb028a07446214339862a0ce2768c1532809352e0858c391853312c425cc4106020bf461a8f3f1885211614d87171e3e399a40acc3503a2212a3f2c143048213f462791a3108a1dbc18a85391d8a30da2fec1c92215050e0a18c4727c6312c2fe87e5187117f60a18c47222630ec7378027004217f46298c29189e4c6c61f88151ce62ea4a068d4a902b17f46299113187630a46278021004e1f9461c8e7326362ea41258c3e8fcb17f46298ed1266a444c61d8143188e052461a80591f36043c00d81c5205a433c7878ba902aa1ebc3f245fda66a050c6238149186a006c88d8c3f189617f461c902d1d222ea22feceff223630fc6258149186a444c61d93351f36050c62385fd283e310c1af810b1cde0bd4781869110293bfe8898c3b0286311c0a48c351f364cd47bb8c530bfa507c62182b11dfd3dde0a48c351f36043c15f82b9188630f40e88f76a227444c15a8c3d01163e6c1578c3f27c2052461a82bb18860744a075113829230d47cd810f266a444c6298ed11e02074419251139896050c6238149186a043c9f28ba907ea444c2fa83d10f623a0c8cb8324a7cb050c6238c511efe171c61f4c29829230d40e98c29186e04847cd810f266a3c04045808d282e30f23f2cc4d0fca020288dc14327ca311a77fd3e5187d30a60b388c78292231a527c6bf024525b66258475189d186e18d8c3c8677054c61c4143829230d47cd810f028611bc2458485189e312462581d3011a144c7804143989600bc4b683e50bea052461a8f9b0a26293c62784f1189a186c5d48c290286438c2058c3f0e823a0c19d8edf0e3230ec03980070485186e739861b02aa30e2614ca4f189e13c4626814902863a0c871840b0e324fda527c513005e25b41f285f5097e052461a8f9b021e074c23a8f011852446c61d496d82920f9c77f8e830e3225b45d48a4f18760cec61f93f721c61044a15d03518894fde9f0937918a10cee016833b055e50aa527c96d17523bfc74187190e823b7c1f38f9b1cce50b461f80bd067525b677f87430fa20f9c7398413082a30e46258c45189a16ac4b68a4f187e0cec39f93f6a85b0f9c7cd8efd284f509c03a4e678496399ca13c00704753bfe0a48c351dfe074c0e28c4f187239cc5d48143829230d408784f121c6050a77fc149186a043c0a34ee3849e3b8c77f433b829230d402c8f9b021e0cec15882ad188630f40e8808b284e4cd4787433b829230d47cd810f0042009c12080e9281603ac0858c4b175230e40a981c5027e433c74180030e320ceaa15d41b18a6181c12454298f2a468aa13c73d028d50962458485189e14ec624540f821e3c0281ad03518a150261288c50a7bb4f7462854038fea16429fecc3b27e731449dfc241049a093c61f940b17514ef69c18c4f189611cc27e8c46a70711d462553358a26312a998d40917514c0e2fc8c50a23718143605113805a09227cdcf9b064a0aac1518c53187a190c412501b87ea4fe45d44fb18c061b027cdcc3b054230f401780270042006c1548c53005a190c8884f97849e19fa7b9c1d303aa30d47b5d3d9188539860e48e609eb317e4154824f047a1dd43cb94249e8f074438b80590a26501c61e87130f56002c0098801054e0a7461d8c3f1efe) (ReplayFast.packedGroup 6 0x24805877482df004407580fb1752015c62583f51f82000c19d41458bea0f42008c2bd188e00440a2848b1ee6313a0a2c16f1886004415e8c4700ca09040a28c350396074c61b8c4f012239e49ee8c52828b312c1e782bd188e051461d822701f62ea427a84fd189a313c20585a5108a1f2c676416f80220af462381d103aa0d92008cc4b079e089c0a28c3b053603ec5d4824b27c20044622803b0802120c3978713001a3bc411d40118b8e30f40498c4b079e0af46238065044e051461d829b01f62ea49f0805704820dfc0088f0f011a312424290d301d2310c15c8c531022051461d9303124900462e38c3d0126312c15e8c4700ca089c120851300220f9486980e918860ae440840119e3e03ec5d48057044e4f841e7814518760a6c15e8c47090a3124046872d0e9a092c2458c4f22161e1c625848d18a61a5c16d834f0b8e30f4120860f188641a418a831b047630dc008942502dd183e113814518760a6c9f080fb1752015c1e782bd188e1214624808d0e6a1fe4125848b189e442c3c38c4b091a314c34b82db069e387c2c78c390b4646b22e3cc4b079e0af46238227028a30ec14d80fb1752092c9f080570116470c88b8f0f0bea1fdc38b8483188a0dfc28991af1e36314a289c0fb1752089c0a28c3b07ce2112241c03b08024fc21e7cc4b2706313c113814518760a6c9f080fb1752092c1e78483102a310c15e8c4700ca11dc2388c531892025473c448392da0af42788c46879f0af462384fd12d90af66258227028a30ec14d80fb1752092c9f083f508e6503438342b58a8606120a2c145079e0af4629822718961a5c16080fb175231443548251081a28b20a2c3cf057a314c1138c4b0d2e11dc15a8c3d01160aec621829701b2018c9f080fb1752087c2418639188e31442898c4f07be0512289c0fb1752015c0a181d5108e200401a87c70e55120e07d8ba92812089a1eec7b70cf90f3e62580630482314444480e9222a03ec5d48c51081a089c34c825105820f3c623860707ba1aa451643cf844e171c3458c52844f30fc1138c50870f212c61c433b87ea4fc211fc40b0b4a3fec9f84227844e17d433f8227111209042fc85fb18a6311c1598faa844f03ec5d4822700c630ec12780610616018461a80df01f62ea4120833b1099089e44480fb1752050c1208227049e08fc61d8c411eca0abc10f846f266a432c6228407070e311c4608ed11a6e30e21c3cc45090a0f742328cdf1609089e1138c53111203ec5d48241070e120c61d860f05520f3c7b680e9187a4cd4158808b1df6310c3b88f1f0f261fd428987e5186a0744a0d8ee28a2703ec5d4840f189a13c4a0d8fcd189d120e1c3888904823d941f18c47189603ec5d483fb1112050c10f90cb188a3c0c01d87b50e3a4fc21c3c67f044e314c44480fb1752090415483cf1eda03a461e933505623bec62187711de21e4c3fa87130906311c2408386890703ec5d4881701f62ea403b807500761f9462290e306fe10441f243cf855203ec5d4846f266a0e1c623848b090a312c6278c490d2610348628f59039e075410e8c37188630f418d90f8870f0fec383422791120904159822701d108fe07d8f971751089e1208889189603ec5d48489189212346238f570f6a1c743d98edf08de103428982b3044e30ec11f93ed00e630d4620833b9a6e0cea11fc0fb1752050c01d8c45047b087c865422781f608fc5d440fb870e17d41e780fb090630fa07dcc4b079e0e1c2fa823d188e03ec6298c511112017c120847307e61a6411382bd01d2122477f8c490f960df444943cf870e17d411e8c4701f6314c628888900be050c0848c3f189611cc1f9873f1876011410f80331f62432c1bb838d188a0f3c62487af28011cfe11e8c4718a2312c1f98473021230fc07580d501a60e1c2fa88891ce630e49df829b0eda2eba1c3c23d188e31444448e7318720e1c61d85fb0e7e034c06a80eb02124efc61f8c4b175e0a6c23983f30edb3cfc42c8edc8e7f08f46238c51070e30ec2fd80fb18a622247398c3900be090439f8227187e0acc7bb8c4b01d2312423983f3091e0df462783cf1cc638d2113cc3b047a3144444805f048209343b680e9044e312a3b6cc51049a08f462385fb01f6314c7398c3905720afc61e8c431df63a3470f473f847a311c6288387187617ec241941d187d120e11e8c4701f6314c62888891ce630e402f824105663ddc62580e91892144c23983f3091e0df462783cf0b521ebc3e584a321d610ae0238e70870f03ec62982bd222908f611e8c5101f6314c39f8c3f0856312c34c80d31ce630e40229115187609341c387cf0f16387c7cd8c43090630d21c3c23d18a203ec629873f187e10ac625869927c212347398c39070e0f941f389491c6a0d92395c033070f0dfc1c38c4518920ffc63d423d8e5630f462888890286017c022822104791cae07d8c530e7e30fc6288607187609342fa842b18961a647398c391df63c7c3c48e1f1f36310c61a804509075064040442b81f6314c2468c511112017c12080e91ce630e407d8c53057e310c15c8c3d0e7e30fc62882bd1876093462586991c3e3d0c3c44365a7be313a07dcc511112017c0a180fb0bea17e42fb8c3b188e312c28984770d26011410f91150066034c1bb837f070e0d946228c4907ce46ea1b2c07f2186)) (q (ReplayFast.packedGroup 6 0x41c4605486b82320612431c11903ae061242cc103109f0124059484d946218b458a484b8596297a423c4c30982395a422c6ff215120f6332886a904700c413a82b911d9205e2f082da902b19b48be4811808a02023fcd29d0bcd1fde33586ff1c891f963309385257639748ca47b78d064cb23d9c7010cda0b9c35747938d0e3f7a3c4c39b0ce11e1e1dd84a08ef31adc72747718de611b2383c6b50d6215b483546098e0e18223b7c6d302c21d1c418476d8c5a197416585e7178a20343d087791e66057c12b46098d922d8c3b68609269a1b245b189850bb22d84523862d0d922d8c122890111fa1acc8c48825169a00cc28a822f264a2a62304c5db07c218223b6c6c916c6240447e872a8e0f1c1c5af473f9bb636b418b8d328e6b0f7c8da47078e0e24043648b6311fa291c316872b16c11c1e3648b630e0e1a0c5b2472b8ba2453a383c675148e1b245b185d923122d343958825130a1454369882f0e1e1c1c34e82d3059a2b9454c87030cce1bdc2be93d28e570c3c5728985148e0b4c28a86d3105e1c3c34e87078cb2195454c823116c113561878cc506de0dc4183804f09a919f62b6867c8cff0b3c9c9467d824e41aa31cd39512fd186e04a848721f5183e3078e2b0d2a373a307c6930d2e375a2e3d2d10c95163e173836e8a7b177c922451383ae0842241c67526650f3e1c985ec870f0cb488f4365803604b4917435d8cce09ac32743399e120e9c192c0330bc209cc16dc4351ff10b5e9748823045e08ac0194241819e3aec9a08468847b1bcc11dc6f108c508de36f86c70a79089e33992c2844b11d40ea8800833f041402580b51e26160c795906705e105be08c933881f7010c80240c78de606fa00ac0fd2001004634784890c9d003621786652065001e07d800d002204340b78c3b064a0044625816f1876031c00a8c3501f62ea40068c3902a6001c06480c501d60aac7838c5300e21c4c7a3886282df001c1538c43053630fc1508c3d0022312c0638015186a03ec5d4800d1872054c07590f9063630dc628840d00ee3b947a040c78022035406980cd018e4ff20a1c28705dd031e0068c39000e03ec5d493eb18860a746148c3e801b00440858c3f000e0a74621829b1295001e00380c7002a30d400880eb01aa034c06680fb1752003461d8143021630e40a993f31dcd050e003800d1876312c23a8c4f27c6311c0638015186a004407580fb175230fc1258ee709e2438a006c21f0022034c124941b1896314c2398607188d001e0b7894b044a005461a8011019e03ec5d48143033e054c61c90df001a1c4c2418c45000e1dd476f87b5044e022c0468c3d16a23122113c0fb1752004400a8c3502a630e486f90e301d6467c62784f1188e0fd47df833a800f08940088015186a03ec5d4819f02a630e486f800d0e26120c6228053047603ec5d48483188a004406780cd0286086c003803306760dfc623400d82de03ec5d48015186a067c620815318720d74112801101d6015c778800d1002072c7b88c37187a0c6c7e4400d801a08ea0cfc22502de005461a801101d603ec5d48057170e2e241138c3f046e0d3c11e87130e321c6c12087670f1630e416b82db038a3c640ff8659100215a41988089033d08f6112801101d603ec5d480710672000c11e424186ba310211bc22502de005461a801101a6090411b823d039630dc19c87131de20d347b8861a8673004400a8c35038a30e486f81d3189e03ac07d8ba900ee39bc2059413188d08f61138c3f002a30d407d91c9175108de00a8c35002203ac07d8ba9017e3b9a113c225002a30d400880eb01f62ea40858c39038a3b9a112c01101aa034c06693f282df310c0b78c3b044e08dc6228143011630f4112808d189200440679340846f089c0058003002a30d40e8801101d603ec5d48237187e042c6258c390802054c88c8072846f089c0448c37011a31240458c3d0016005461a81d1002203ec5d48143048208dc86f8c3902a60d4409f8f310e8206343ca8338846f0b0400880eb01aa03ec5d48401021a08dc38d871d0f161f4462882510d324fbc16d84a505b2168c1a7843d04ee084c6fe92610c8e488c360423781f640d45d44227802a30d40e8801101d603ec5d4805710021c4c6258227046e50ac61f42378022033c06681430479089e00880fb1752042c1c3416f802a08dc1864015802203ac07d8ba900ae00540858c4b1872089c3d593bd02de057c7688c41189a30ec17f84f51886311c0e382a707ea35aa0b7d3ed187603ec5d48efd27da30ec1138ef1002200540858c39189603ac07d8ba900ae05bc4278f710e2e30f49ec8c43038e0a9c742880118a611c441e42bd8b52163a113c01101f62ea400a82271a9630ea113c71301f62ea477e816f802200540858c39189603ac07d8ba9044e313427a84f3188e313c23981c902de0a9c7b542278816057c03b4015802a311c27a8c4d01f62ea4113840b1895089e00a8c4709fa313c27a8c4d01f62ea461f93ed187621143e58c4b08ea16946764015844e1c4c3d582bd187e4fb461d829b01f62ea41258ef1189611cc1e6801504750af607d9330844f03ec5d48c3f27da30ec125801101d6033c0668143044e313c27c84f3189a0fe403a803b1cf6432c6224227853603ec5d4824b002211fc0b781c91872437c737833b1cce) (ReplayFast.packedGroup 6 0x16042744b1b8cae3172588c441104d297634986991ba920de048906c8c6b35bc657883719c518c631892a10c6a2c4431b8a508c6318c458d937b14b918c631886350c5228ba64dcc9b1aca20dc6814d759aea16ac7154f2d9dfa424a253cf2d094d319e043808d18cd15262a484872445390e0488e43218a21aa59bc5a9166d30f63198c3c89032aac1658af687a312041e84d619ac24332871c2cb05a62aa286fc6c50d8e2d5286dc4710882128c796cf2d013d43663368f9ca1a714c42bc84e8a19f38f427350cda48a4442786c05d09023c3211bc32b046d432637885c8a18b1b04686c4c3098200ca1c6c38d219131660228e7101a64454066821f00be4a0401985d91049289662c8a2518b6111c68650c38ce608620c9ca5d142e0b3c50f403d807a064c86d425b84b61eb285bc4770d2e12a284ec5710df64e6a841d2a32105421e1ae848920b139fe32d8e7e85431b84564425d843a0a8412e50718822429a835c6670bc209a43254d9782ae365c09f504f84d61dfa793c6c31e4d41360c084c3024537260498dc89eb702247ad4b3788e203f42fe8fa496472c045918399166d3f067e08e74a08f411c6b785a52441411e2d39220a08737ec99e8d90a07311dc8824dcd9c521a546e6503796ba143c5b850358bb24f1a038c03901ea0564038502f81160a647874f6f9e7e3dbc99b502d8dfe15ec3578469020a21223fcc32d0cba0b2c3fc50258ad60e6c8ed8788909311a44248462a037406c59d865f1545406e32e865b1511406624491a6a017195c41c50058c2e17349be4ea383de143c75141898312061c8ae8121005e03941f28506a003078c0c34237895e05a4370823720d6169c4464c7b8caa31ea34fc49d0d3d3fee1d78efc9fef14347a94ff1806617848c44fdf80324dca7ecc6c90c421b3a7e6c48908752eee2cd93c282ab05545dd434d869a0ac48e04fc984ca19327e0ca7b1ac13ebe34690329f57397491185029de73bcc1844f9b896642ca7cbcb8514c20b4c57c4d7193fe15a45a94d59998e33c66748cf09aa735646a986951ae1356634c86931ab12dbe5ad856516dd27160fa81ed1389262e60484e69287262c4b481f112853dee4e681f513cd2d465a88556921f070c4874f778cb248e267fc65b19fd3dce2af90b685370a6c866446781fa119a7b5c0fd27750fce1f993ae9ecb022c9c54f5981ee4de27abc4771ef53d1e33093489e8715a48274f418496442279fc47920713cc621f94109d9b11cc7664f2f8b46182278ec6731d493abe1458eae9e3702547bb4cbb81da32ea78cc03727013c1e29390869e0b19ac8f04eff8ae6411a42cc1af10b1218e0d188629dfb198c7fb4efb8cc24e12778c08726d13b9e25993888317077c0c54ee580563c12771c48725f53b7e25d90249dbb198495a4ed38cbe490a768c32d20993ace32d925a97cf05445f3444f8ace113a30fc62b0c3d371e324864f091a371a746c04f1d65243e077890e833f0a340cf423b8af608ec2e4409b84f2026a29ec0610126088408b804f0a7a00ca737c1e121a50ad60f1811903560ad21b0c3610ded399e0aa8f2e9cc71bfc8f54e498ace0e6c28690369c8b146c8608ebc9c3f201436185672306196c35b88129b9f441c36948ef8ace23ba6ddc66d201936be2c08da09ad7028c0864d699ada47cc7994d4b83ea143c8174d398d8e41aa69bc703253d341e87386ce99ff15ac8f7467d8d8e19f2676c3df096613fa64ac3310cb220fa63dc32f107d314e25a91ff1f85163e380858e98a30efc1e2804d1ced313e6d78c9504f236ea441d025086e03a42cfc59f1105313619880990ade39241424c4ba71a1b02624c5d30716311e1d78ddc988b193c3248c4385721a3a466c0511199310625a9137229214942c988e120324e2408c90ed09fe2fdc85342bb86120c2c15d9374987f3524679815317d930f61698db8987712dc9854c398cca395261bc4bb20e930d623984a497530b6c35f935a82c7016402b816286e70b8c1b94b899f3e3f42469c6270c4a2c7a350cba903761a8419f854b11a62e24605901d0d81234e5d486a111a606fa605c7012151234e032806300be00945d482bf091e345c83386690cd61ab420e88d28d432ea40df86a1175f01840318c0a8d430afc0f48ba903760d340bd8d130d4221147eb46a1971207a415f8ba903760d340df817701222ebc3508c350d811a865e9901d00861a840864c3597520afc0f481bb01220d340bb81bf250213e461a8133006530d61228c0b85f20c2a5d7c2bf03d22ea40dd834d02f6123c0df831b02ee1764341864f175e11b40288bd5048a0be46054c2988e640b2608c1c503f5302e15f848f193e345a5d7d223219210ea5d4c5770afa344a5c4c1e9057e123c73c90d301223fb40dd913b0aee3c82351c6a30d421bda5c3c10b267526fe28084ff029243ba4d3c9bf13520c9c4d349bf865a0ca44df4b6b8d8e42725a8c1830312078c2a84a37982611046084a2598b233fa4bfc97f144a28da52bc01d005a04ea524c0d31fe12896512897f072a28a2511c133025a2f4a4bfca23144902de08180b692db10d474c8bb3009a3f724a5c6e1268525267d08f1d0e6d11ee23d90d886770cec2398d6891fb06ec02481b89183013c02581bc9127033406b8214911f20fc35b85e48237046c8c9488d8656))) (q (q (ReplayFast.packedGroup 6 0x235c4238ab70dbe2c2c8eb85510872138600b88d71cad0f0e36f8b0b162a0f0c21a866520ea13046288e9887872c241e18b050d621adc58f88d31c9a1e220f4c6df16162adc40e81e9096a14cc58384e08a672e9c18d935a89c31b7c58581e90ae612d42998b0d0ffa2c7446b8ab7160a12742949209213213848998557024a01441c989eb02ce0604468875b14a507a640e81e90a661b7c5858ab712da174c2d68575086a2e9c589883c946f123c77645ad961214cc5868b1d160a12742d68a37174916b62998b0d163a2c144b68b09103a161437286b90a1216b43fd87d509960e4c77e496d8a661b7c58588cf919e19944b64ba78cca10d416d864d0bb23f5a40ec7fd0dbe2c2c55b8911103a12d477f852924122c1e2e986c0903b14cc55b86df161624445868b1d1612233c40e8a378a1e25c240ec5d316122c1424e86df16162adc37286b90dc628dc2bb89eb1dfa0e4c26587d90f86207422984250132294e1ae8a7e946f174c33186df1616427c8408550922341d49c786bf146d233e58a8b09161a2c7458283bf119d14ce36f8b0b0b261b7c58585710ffa1bec48885330b8124463fe83c396122adc36f8b0b0df60f0c4f58571213633bc3318667160a2c541df8a7f073602645c680b70b891ff658f87fd14a6244436f8593161524463fe8b1f1222294e586851b12e1244600b87fd0a121b7c58588d7156e15c48eb8911161212d477f90750872395c90449118ffa4aa458f47fd94a62c7448881e90b0a2adc5868b1f0dbe2c2c358904b160e1ff458a85ad0ba62c142ba8435107a0b6c589c48f06363bb2488c017156e294c5868b1d0dbe2c2c46b8911161212d42b98eff20ea475c21c8b05093a395c58e8b1511a62e9a488cab711ae1b7c585891114a62c3458f8b1d098a2c1c58a85d3146e2c1424e8537174924462bb891094a71b7c58585930dbe2c2c2b88b1d14a62adc46b86df16162c7c5838b1526660c6c423855294a72adc36f8b0b0ae2475c46b82bf14a62c2425a8c191dfe47fc18d863d0c822454906801094a72adc46b86df1616244458f8b1d098a294c3788b07162a174c51b8847213e1542423c017108d2c1e37286e72241294e37286e70dee198c8908b149223005c0bd891120e604cc52948cf893a233a51bc575086a0b6c80a855492672c1c9498b12925309cc48ac0171a1a4d1c019491182f64e3c460907d245d0f0e6f391bd0c7e4252192c01707864d6c0c0832492171b8c35b918b0c2a4632478c8d10d81239e0f8896e91a3005c7cf448384b2120a467c39b1745232633086aa918748740df48bd8cd6086244ec3a71d7d225e18d818685373ecc14d487d86be4fd243bc01702664b52439c6ff0d4921b651b8bb0873b0de41ce45f18d621ae438843c98cb637020a8c7031e15037e21f84471951037698f8828819f3a0c8014065824a3312031c66b20cd005e00b830f1ab501862ad894a80bf06c46d340558c3234d2012c2d322b5008e2b88844804315cc846401790da225c6ad805501be0374067806300be005c011802105da41b417c8235177e0094030820f00ca15f40a88e7d1942234431988cf0dfe455a0a8c06100ca225c0108055117a0b2c650889c80c3017c06780df112e008417680631ab60be45df886d00c22f7c5e0814d21d6093465c406582a2356c010805f019e037c1768023002e08d483680650b7a306c20e85f10ded0546012805f019e037c44b802105da018c0118d5b05f22efc00b823510da015445e806111a24a9c1658bc11cfa2f7c3198c1b0792233a012c021019e037c17686d720d9008643680df122a225c06e886712162ebc6608873004208c4012815110ee18b443e812711e1054601280df122a0374433890b04620184436805f175e05445e380551186149c46448c390da037c48a889701ba219c4858baf198221cc316893290e7018402f8cf0804b239c06f8915112e0374488886712162ebc0108cc124de21ca010cbaf1ab60c44010890b01be245406e891110ce19b4436806500c2017c012801702a22abc1188bc71e56031c80683c7083a14da010c9110cda4a6c48889150fee19b4489890b01be225c06e886700ca017c0128021002e04ec660892910e721b402a8873024e230a485c8bd10da07d448581ed122219b4032805f004a005c489929b0fee40a4494c41d04620f1a48ac9110cda3e74836491190da225c6ad805501be0374067806500c6017c17a8667122a233c11882f912222efc83690e7125218b48758bdf041e15f42108c1b0ded43ae030805f029a05645eb50e781be033c17a906d00aa233c032805f0a6a1082836c86d112e22f406e80cf00c6017c485821703ea2f7a48ac667046222f444b82d300c6017c06f80cf05ea21b46ad80dd00c20be45df8bc120da39f45ef8633042e083c95f8914a0db017c06f8897019e0bd40318bbf10da015406e806117822f7c10b8e7d0c5218b44679295125139f6030805f17fe053c67a4e4988e60f3270dc53908750546030805f196e2f2c0a88bbc9bab199c37b4dc18dbe4c8a67ec65b1c9132be32d85cd1cf93286032805f08412dd60e481fa962f15e46e04a598af21702529ce931a1928be028923a8c2f185c5178b750c5e2c5a517c6230c322c4a30bca2f14a6185c52c4c2187e630ac67e8e1a87e732841f98c2098bb) (ReplayFast.packedGroup 6 0x44ce43b82fa93a34b9496c8a76939f27442b6856b139d44862b6856b13e5165e1028596a2370cbc19689bca233013c01950c985f63b6c9e84de58d7617aa66ecad70ade275a66dc1f11e65303e2c08137260a432427149239246336c66e8c0e87f74b6c60283fb1bc9280e501856113e5445e1988a6e965b158c59644cb8d72132a889c56d0aca2832888c327065a299287dc5ef21f50ea61d493a4a19f433c8da510d9fd604ea885c04b009e06fa884c4bf2625432625c8a2a8b8b1bd486445978b2e1712866c6ff2199441e1d98efc8c43188444491058ba62eba2e3d11d0b8d440634291a68d4f092496886a6a1fb1b8455f50fb89a61b027d3c1e11f4d43be56a8294a1db28ac2ea8bae9f8317547e050eb855e4dd2873c32d065e26d2867cc59083d42065378329156125f64c3850d12f92e9e1d18ba6961f196c9954a6382ce44324d3c9a721020cac1988a62945300c400f8234909b15bc5904621909a28a452a862116ed28a630a862d14b5167e25d859e8c3f08041b843398c3e0ce430f8b0f145108a6114864ca19b198434186a4a197294c35444e5896a1b02021c3b50846010c27250c5845e379a84fc349069603a2426cff1109a423634183df23552c3600f8b0ca01f403c9e9502d8cd640b2825c1392095420619789a6909b213431b862b14a941ce43b81be8e0f0cbc383506f8d7e1814283478f8dfe33dc3c785c08c1b1afc27d860c8e0f049c383506d874600ca726ce4d01d13fc67f8905f8c4a18b452f4eb98dc23ae252bd3d314ae41660a48d60989b197c626504b826200ca122c2450c1941060978032a053160483f50279a1a33f2807c11706153fc65bd863314a93f5e1978fd295fb12f467e4afb823204ea4f2cafb15fa27927d9c43906b93e7e1a0831c9f37201470a4f6d866641527b4c581026e17b41c991cc9e170e6c2f64ee5845e00ca76fc5251f353b462b890489d7f1c0474b4eb98652447a754c0af0b0606ea72ac7051ca934de1058d368b5b160c2d64ea58d161a340744e978b0242a2587c621161d1f9e3f3853e9d1b0ccc8094e7d8b96096416d4e79896633f257dc5630ade2bea57ec56113c1279e4f3856f0ad22bf24f3c9e70ace2782737c4b9096e37b61178ddf845600ca604cc0919e1323606a80e5041d2ede6f68bb7088210fc6464bb79bbe111c647486d90da2edc21f8447176937b66488ded08863782461c8c30379396e1778db89caf3b6c0c24e4d841a172200bc017219d372600b8dc8906f005c41b4d61802e3582721c0171c8538f600b90c49a1b005c6864de7802e43326e3c0171fe1356e00b8e8c9a6b005c6e34c3b802e30ea441c017110533fe00b8e6e9713005c5c4472b802e1caa30dc0170c35046e00b811a97a7005c5e94a23802e288a4dfc017137d33f600b928a86e7005c1b94793802e1e4a16bc01705ad33c600b90ca9993005c9a04cc1802e417a65cc0171991328600b934a85bf005c16f4c51802e4c6a60dc017201d306600b8ede916f005c45b4bd5802e2f525fbc0171d512ec600b92e0975f005c8a74341802e0d025d3c01724512e9600b90269727005c5fb4b8d802e45ca58cc01723012c4e00b8f6c961b005c7724b07802e43f255bc0171d7129e600b8f6894d7005c8204203802e080a529c0171cf10b8e00b82e29457005c72b49ab802e396a074c01701d100ce00b803292db005c71e49298afa2112485c1f119f1234e19781ed06b5233e4689058903b26ac4e6833114d51ff632e8a788f0f11d4251475b8cd63a92338c56b073633f435986b5101619c2372c39318490c9628a83248b5b02bc95981bd084a4842270ceb724ae48fa19cc62d0c2a28aa192ccff227102e605c86df16160c9458380b8864b130426184e081731b7c58588d7156e0ce425a80b91d320e9c1dd832481732adc2d6875b063a005c19c86df161602e421c8ab70b5a060446b827323fe00ca05ccab70dbe2c2c2d6817b0eb60ce477f905514fe02e477d8b190b0a27ac0b38b050ae619848338ad3096a2c5437286b10d6e244c8528b0d163e07c476886150eb23a5c403850920de19c23adcab70dbe2c2c05c83390ae619848338ad3162a1b9c199831b1226429495d8b0d163e2c6430a901312e116b636f8b0b06722adc1918573096a155c32392ea867302e436f8b0b067210d477d8b190aea2c543308e99072616b48528b1f0a16242a2d6c6df1616425c19c44e7802e4d6c0c09075086a198418d8b890c9a39e40508bb286731b7c58584bb01721b7c58584e70ae249c419c44e78172198442290a506710f0e3238322877b02645c6433996122c54582839b163e142c48593db163107a63d7933681731b7c58583bd096a235c55b80b926b606040f486c111a201243c341e9802e0ce41dd8f0881732c7458283c3161a12742d68b050dbe2c2c1de8573096a07a455b905513d629fc04c8b93017245bc02484e68b5b1b7c58581e90eb50f0e36f8b0b0b261b7c58583bd0ae607a446b8ab723ae0c748ff8928877b005c36f8b0b11ae2adc2d685d3078610d47fc82731d320ef41d48d0d006606049ad43c387862c340f48b1d156e2c1424e87fd20aa27ac53f809923c62e4a3fec6df16161d6e7d18ab68b5b1b7c58588cf07871b7c5858593163a0f0c36f8b0b0ae216b2179d2ed020a0bca2d6c6df1616)) (q (ReplayFast.packedGroup 6 0xb7c1878a9c85bf0db4381830f198a411416f837506be391c118837127a6378425f8f79180a0aea1b8d17d1dbd0d7e1b68703061e0b7c1b79045198a0d7c185821f06e236d42e8918922190dc6187836d06be4d84185435fa08a37842598edf231239ec2f7823485bf0db4381830f06e20d7c10282df09aa3b7c723823122f90dc61b68703061e0dc41a383b905bf411466293d3221a3784013830b147e174483790c90b320b7a1dcc52526ed0db6187915f077208c4115836d208a331418784df1fba465408d8a571bc20aea52bcc0514ad19c67f291ea89bf0ee4115836d0ce63314259857f0262137c98b8fee87734114662836d061e19c425981311cf646d41dc8234a3df08c47be51c1845647aa8d8c6310a6e142c6fb4fef9cf646d467886c11ab619cc1c784628bb719cc89f436d86264114662830f06da0e242ed8fef14f614dc8868de11ce93fbe1878cc5208a0db42ed8c05a21a378460245db871212cc0988e7b239246c21b6d045198a0c3c8fc91ef0bb633147f7830f096604c415d8e7b02960db4764d14521d90db6187836d1c660844124810b23fd0db68228cc502620c3c1b6833f068a3b248e091ff9a8e28c28e0c23521f20a3c8e0436d860e28fc1b645dba08a331418791f92312176c7f788d6a3f304ec0138a569fdf248c7f783f6a3e728ac98486f5260947be189830f23de0b9c662904523e619c629b8de1219219c48864a578a6e295a8f9c4b3231239ec2e9823497a72f4c308459b8b3636aa8b9cce722e630ba3b9c4b30ee547be3808a349fdf137474a4fc7a14e46bc3264d598662026496f459b8b3616641714cbf88b2191c14a4c159ab205640a98cbe982719947f74a3987ee3f1c201ca39182a103c20184091825340e2e986631a692f5e6818bd6a3d7176457e4cdf845a174457ec82515fa00ca66bd0a7235e381266accdf19ae33528e4c5d9231128e660a8a39080a0ff46154a39982e102c7054a358cc21aba24fc02f0789126651a8499093e28e251aca4b093628d260acc1523920ffc2008c2ea393309c2038e269bd70e2c1df4ce999d22f5a681cd0f0802340a648c3391bed1cbe8e48bec89bf137c1d3913f2095055e6c6815719e517eea11872f01da32422fbc5f70bf217ec6f545f79b0e17dc6c951db9be6378c2238c92a39b307470451c99b0e0fd46c551c38022192a8e0ce091cbe00442ef8e809c13192c326809511a130567078e09081a30528ddc051078946de1458322a36b013c73d86c11ab6175411a51ab805e007c09d4e3381a6038c1084c21a5d238f211bc6c7046d300607a81fe9247248c6104b4b969638cc20683ff180138ce60384011bc5297652e8e331ba61a5c71345db8bb617748d1d04b05f5467e3398834a32f2dc40f78a12a32b023c04a84649bc30bec0278e6c980b181418543fb87f624ea5a5cdf3180a101c6f049fb9696158c4fd4a018ace15842b78a00a10727fc2b18b4c95bb15e427490b326a613dc8414a45840623f247cd13710f2158c47c49f18ac615844f8499f933e158c522496392c6146c28a8adc847f11d411f488f8d9e20a44158805111d464e0c083228b5b3d4c1b381250b5931067608c411dbd236689b88d8a2af03e403950d38646471c4354965875228aa1d1d0d304560e8a4b1c9630a1a259242bc57110ad437e0f68966a16f0b346dc509d8b062f56057822f25ee3094113822b17a93f0609a812f19812b9e6128bd5044d17c6093856d0be23f4a505ca4914d527be6738c2f02b235ca4edd15713dd259e4ed81f5141525064a091b712ce2b9a0bec02702f9165e2b885968ce317447e046178a1a19c219cc3390c2d00f6079803ca11703fc85b505d8a5a427204dc0ed01351b8e35886e2857b11d415e495b81fa256a614c0f5185130ee8a58c3a981f452c607489783c2225a81cc57721150ea62ea83a898cf02246334fe38d86437a504c56520b9223e362888e911b1b8444649d788e246ea120c0a504810d5e2b4835685af15d416b423f81f208fa441c29f20711de625d888286770fd419d46e38dc61de200ac1c900290af60e482bc92b711cc7f1412b82ba04aa190c321267d25064eb894103ea282249dcde31bd20fa46f9493992760cbc1938938927724ec195895aa237446c4ef833114ed46361938abea31719b44895183941e0cbc57843e1874208621c8c3e10721460602883c6a2fb08bc92f4e1d8746387200bc2f9002d45ce0a78d109b9b2d5c2b68a0e96270be490585ec95c72d5c2b28b6891bf2b8c2ae856314190e8e1da83a3209625b446f4a5d94ba3732105c20b0afa4c1c08c81ba94cb2c4c18e45ad872616b24e3d173138e0cc4532517386520cac4da4ab1a2e6271c1978ab0a2e70c9c19589d68e0f1b0c3839358a1cf16048734c3b826e30ec9c342f7851a0bda676cb450ad62d6a596c52719d9280e501856f1659455e2ae89f0a10b149c842514f863e0c740b9827101d144860bf92f90aa9098e53c8287238d05f618e831f04c605f407451118a0210442834b49a3f22c842b08b48a1034444840484da242213288bcb8d1bb9439e09b907e969f17bc7f54a7196ae14544c949f996b214544ca484d909a27e24ecd0e7222e275a4dbca71136e0cb44ec4a71865e0cc4538497d969e25f28a3c33114d144e659e856b16ad2bb6576856515c1) (q (ReplayFast.packedGroup 6 0x257a589c4b5162514ce2bb90f50a6548e689d805ea44b10cc1d085df2491263e4c79224a45b1994914c42f27812aee4b688f0946f10d4952495f8b0610d441e938f02f6448451b495d92ba257c55d5211a422306a8e6d1cd168141d632e89549f932bcc5108d6d14ed33be6778ed5886a15d48938665097610b476a907503c611a40538cb90f263f22677c6ff19dd4846139831ca4173b0402f5209824e26127d2c65d1ae1139e2ba912709cd2b763d18fa4933f0eb456e44e7886a0d7482a86bf09cd0d061359055210e431c1a0499d933e15a44ce51f995e60cbc50851cd96da185c5ac4bd18d062f428c8c55b1089451e102914693ff27fc1978ae095bb14c456e512f84d641f48e691c7005e061288bc2fb2742434a884c39b263d3ebe76f8faf2311133e1cd84ce9b7b445c8a4479b8d861e643cd8dbd10252cc604c9170911f15bc6b846b18d86223c35986b1225d2a6e598865f1535245e25a891693b728044ed4d03a28a340a730c02f221127c637f9190913b15744f845978e06165a2ccc5df0b3112de25b889c8fcf158c3f349d781fa398248ac37b13ad09062c1824092234ba4131487d804e098a158c2b110f914ce8d8891489cf139c2998910a08f161482350eba1d60c328fbc65b0caa2d128e6c35d210e10ea86cc2e721b135c63718d70a36b0e6c1cb8b08a363024404a8554954329f428a894da79e2a844a651918ae24e7286dc149097e495215dc14905753bfe07990da9637165421b8efe889b2c6c2268675265144062e986630c9e440499946cd8d86132c41486cd0d6248b2265c7d509953b0e0738ec29f831afc7e09386a2fb1afc15d50a38ace428a1dbc3b7074a306a8afc273116d451e106879294371b8450d44a781e6129a6dec6b11b79212621a883d27f62122265c4cb1025263e286898ea28709b47cf513b8a5634da793c6ff27511c1e28a87068e833ee43a049cba276451c4e54d719ae23c9a89dc329065626f2891c4cd157d135e85484d711e135fe1278d7e9187035c0488cc5118538c65b98c52816b3b6c05a48c3811e033495b40b5a106230c02580b4832738c40c95117a31217848255113819a036417a9150a1f73b1c21050e3a28a28aa861ccb31ae6339c61781591e6d3dfe03d8f7f05293c467b192c884bb3c4412e507f9f624b42718d0e315ea438c83f45fd8bfa38c213fc2cd04fd395e19191c71cad420e460922e85ef012c17b495d8a36257261dc50d1da52dce60790fb1875257e28a895e967f2cfc32d8b72a0ff0b3453a507784b210947ea506f8cb62c92831c6bf0c9132be1cd8caea06f08ac8d14e79845a2ace660911693bb3b6c8e640638aea018a09cc1391cf126c646189b1247927264e489dd06562aca7f7c26b21a522362b1888c8aa70afc2a949338a56108a1cac3951265262e259907f131533ae42c85c893930cbc19389c899870ed40104be18c9619342ef843a9687197c32c8b4282a735cc6178d111966054c79b4bc19782330c5f0814f19d50eae1d5904a9fcb012409d4faf8b96418a7bcc7930c9533a69e48ce88c77234431d80328aa7469495c85529b5736ac8a14ec9806610e45c44e1d8cba26b2648d137192135c63598954951b123c6224a25a22635c2502d0830ada28924fdc9fb0ada157c50249af935e15b42b18a8c9b571afc98a49b1809a02d24d7c9af0abe26c2178c1ed0335082e10582f094e729cc32c865d15dd29ce539865514dd357e32d865d150533a659e865f15492b7e36f8b6695232b7c1968a9494db196c32e8a6c950f2a1c5488a7499a7429c77f838914f5324646884e495232a1c5484c15875a4d3a606c39b23221e225bcc56b23ed2dae05783a121852d562ec92ff21a128962af8a0690db3354436814f14492a8e056803285bf0b7c554865515452d4660a8ce917912c866068d5f02b2334a411cb211045295e32f89f292a704e452b459b8bc2166a105c20b0caa254a59dc5d91f5e43dc32749b98caa19744dc459b91a2166c0498e08816b230c05a80d11d892ce61d0866511952c9e5b3855f16b92c86194832d15652bfe0bd8577098210e42ab4a67a3b62cf2411ca67064e29d2263c84116d6448c40484c68c77208c2cc459b91a2190c31d80d90b352a4619789ba94fb2a4432d865d15011ff63fe8aff0cbe29f21cacb27072a2d52548ca910cbe2c821cac39507322cea593c39707322c9a595c66504312a8632e93cc950f0cc419689dc94af25b470e4991a2861e4c70449618ad22caa473c8e712c1255636282d4922f00bc2b9843916a1194624684850ca122d648b8de68c1b222496788b48b37177c7048e810d1d16662198ff889d7121c32644df8bbe194226ad03713310dae379836b03750ee63708ac486bf0d7c32c86570caa2a121afc35f1542197c59c435f8cb61974543434386860c7a178c20b12a90b7e32c865d16f1082e32c865d1321017e408830f05be082c16f82f100be49c41c5405f861e0b7c66282f100be4114682835e80bf1c0402f90e086bf0bc438082df198a04b4822830f06be1b6c7c191b506e313bc185435fa08a0b7c1878a9d198a04b428585371f0646d4185860d19210bc616f8cc5025a3b241af420b82a24abc147913b02a2166c83b82b11a6e0bc40828dab260e082c27591b486db08ac899435f86be0c3c8af91b086bf) (ReplayFast.packedGroup 6 0x4bbc1158a2515ce468a524c4d50da5250e0bc84c326b520de21a82268bcb1b942f24123991a292441b8f8502452326464894294b31964874924f1c9528e662491011df926c66898ee30c9925960bb91b725ed1abe339907915cd17ce0c08ec88bd717cc1c545c183022592280c2392575129e25985eb0a010b8e37f8eb705c626c42538b1e85c71bfc2e086f505c61aba4d8c6ff14b2398c2e183e71472353c4d84a3987ce1bfc52c8e630b86353c1198a3893630f9c1df8402894f1bfc2e086f50d5e170c73186ff0b8215f44d88a590d22168c1598cf705c6017c6a78ff304ee08c4115822f077e017c31084a71ece219c73a80d71bcd129e6498df3180e37e48ed803708ea129a171ccf70b86398c37f8a59179a33dc2e1820521b2474c246912b05c52f367f98231179a4b241bf8e7308412f36739842288f715344a8437b86f6110c23d927b01392c8e5eb8b23179a17e45ec4b23881a101c68044d389a60f12577c1ef0ad216c2574c69309492b5666093a4956f4ec43b24207840e03a254dd0bb25d20c3c88293a0943b2ecc73b8e8a8d4b19649234545942a2bbc50e82cd14dd0bb604a866922f6151421d8efd01ce035407284892202330c35482870e020bb22a2c5450d52190404a88470d81151e3108b1e8a8b15142a386a5123a19a48bd80951536475c5154a9ba1f215142a386a3266515162e9854489ab263c26a454595361a8c2a286c0953719a42e9864b063e43e2352c6690dfe1a9424486411bba3c9c8d3424f81ea01da126cd95049a09441278d7c849b2fec1268bee9363040c56a49679ec6356a3b8c6f10ee1031e17c80c69193259c0f790df15d112e62c09099251e317425c89b08f1f4ba467e43438dfe42a437a86ff11923e7443986430a56024c1a191bf02121e3c21084f70d810d0e34282e3228e0d0c0f185c292ff18846b8471f8dbe392a1b9cf2916ad08e611c83730cd641ec60e83b78ba6311a1b9c3b7183a013c025871f044225fc33080930e022a6c0db8e9b02e60dcc34286a495371c041008207198525fe1db871f153609c460e804500a608e474e8423083a25fc3544a9b8cc20edc60e804f009601140298239018e497421186a512ff190c9e3471f876e3074025804f044209d446480d301c61bfc380871e876f19a494d82391dfa0884049897f076e43e492f86a892ff08e4334809304423bf41d28e9b12fe1a1454d86f30d5e0bdc55b8877036d2a6e77e8365171925fe35286a90de61c0417b81bb03b64bc238fc217018d08e649482388bfb357c54d42ad9182307211cc239188a19ac83d8c49183908e611c8687055a1aa211cc5fd0de631141c58c1d2216013c01a8eaf25121c040c690f71d3a40e435486450ee608e22fecc45031a23241388e971bd63bf47968eaf006a013c81c82390cc219143524239902214dc2858efd00be3abc77d8339223a32cc7078c2f1c4a36944bf805701da092c2218dd3013a2c8c8df8ee910ce1c7c11c8e8b0bfa35ca622c6f9188a19a47f4900d0ba63bf494c924507812326110827521f22322622cc1d009e48fa464c687119128de51b895e875f0ebc1c54a378aee10d451b938f22421afc9214907875e174c62391770cde31147ea80d5245a119402589069ef71b1c8f444498d8a197c4028781102636a422482849e0713e473d4e6597ce4a5c5e14cb7888e39947814c359fd649145154be788e210fc7434bcb87d230d25e3c29321052ef60718f7a82ab2f1c65b815517ce056c5e54155996e05545de51b5864e22da7bdc0d105e90a3e14782ee9ebb20444914eb181ce3d726bbc5a912dd35be58a91b51609300e0df928b0379127e00d849e9783467421d4bbf82160bd2566cbc116a22efc5ef8251049a05345e64a519ef607bc0f68acc91f3015c02e8c0288ff361c23f8d8e91d7048c478487990f215b447c88ea8bab0bec027822d0baa2eba50aca1505963ac250aca15059e29426a9cd531ade35dc34b8d56a52707c49794fc1890e16822f9c3b31f8217ca687d11d1b6a0c722eac6bf0baa0aee15d80328c6b18d4687528b83ae4bc2424c66f0ba62122930c3af1d31497e321864525ad496e4658dc6a4af19d441ec5d31079449632c9125248d3ece36f8b608b8f087c2e346a7843e1a9a6d3c5df1b4d04e609881389b4f3ecc7f744d78f664d82182ccc5060e135c1828da70cda06c41b14305860a0cfc8228235183a088c380866104523de61758f7889af0c2c0a48701198a411426b8de0a4ab199c21c8a8d0a6547662128b88998719843c986a4995f298430c8b82961f1b1458744c78dc229a2086c0a702190dbe36284c68453187c1ba836f040e0d141144305868e052c18242298cc203a43c991d9045128be2c08135145e4e1a1dac135076a4e1a2b2cb710aca2d72055c3b101563c2230fc3470c3d280609a8cc293b712bc5bc48b78d8a15ac657480ba0c222da2f5c1491b8d131e26386b70d72202c2f54961968e0e6c5ae489d9402276c44e8960949b4bd452651a3953e159454b439da72e0e72235c22b08d6468a924c093011e0a52650c12d15cd11ae2bf8599074e10cc145846a867f0cfc1834ba7974e328259fc655167d232e33283a7119541ee2c180ab20f541e62c180ab20f1490e3328e770c923fe40528dc8a47705dc1914a8d951a19224afca370d7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xffc20e91fe857b13c4038407588ee2ba2038cd8b01aa03440698d8f08ea01c42d48d49020e29ac0858bed18ee35ec03a80a587fe362c0758d910a7a1a6486b407580e201d46c380d101a603546c58d8f0b5235245358c770b4a363422084471b12361481a907080eb034406980d51b16363c2d48d4914d631dc0838bed006e042c6bd83ff00ea3624052843d093a111c1eb8d851b26469c14f82bd1e82215215ecd8b088e36146bd8279013235e402982210a66351c35489a0814b01d46c480d101a603546c585a91a9229ac63b810717da042c6bd8475014a09e46bc86451b260a7c34b8e8f1f721f3a052c0d101a603546c585a91a9229ac63b810717da042c6bd83ff104e0ddc39140759b1616a46a4810b1af6034406980d514d631dc0838bed08ea0ffc1be8075162207a439140759b1611041ff80eb08521eec3d187170f8e3c6416684a480e3362c6c7847507fe01c46c3807518ee0af46a4810702162fb46bd8037014a36242208ad51dfe0b0c7db40a5820e2fb40858d7b014a362c23a83ff01d60f5c25187c90e42288c41343d79b16035421e84470c82361497591a686ef1c5c29e42bd810e01746c5847507fe03ac0e4837713ae3c3c15e8bed021235ec1e8c6991b210dde0528d8b08ea0ffc1bb8bed021235ec14c8d79118a1f2c3d78645266e36221bbc1c91b1611d41ff80eb01aa0af43e587f3094610f422084471b1236141eb91a6857b00dc03381eb07fe362c06687af0e2e32ec39b8c3f02b23634665811709de39241bb8d5a814b362c23a83ff01d602946c4822586fa110447b40a59b2602946bd810b1a9201741ff8d8b044a0f4471a87c70fe20af21e8c0a51af6042c6a481c91b1611d41ff80eb01aa19dc65b8d8507a21f2c3f984a30b1a10f42ebc539234d0f461ff87af07a108966a48d93010e362c1ff89d7018b1a4c6c840a5810e01746c5847507fe03ac06a82c1053e1a5c84589d70f921f1c6a48721100208947ad810703a6360c68c8bed15aa33cc01b8d89023a18e421e84471b0a4e3473d8cc880eb01c46c3805d1b1e0ffc6c58105020635ec6a480751b1202340528d93053e1a5c4eb40a59b12040c6a481051af604045f6805d1b16363c23a83ff01d6175c6c280c5087a029422f84a3166e1f2414e82990f72360c6bc930f202a34622ebcbe70f921ee479840c59b1202340818d49039204146bd810117da01746c583ff0bae35e414c870b018a275a2ebc04d020a35ec08083ff1b160334145822122de307411c8d911a8e1a6451683a5226503162fa869127f501d60828d7b1b1611d41ff8b6f0206352402e8d8b08ea0ffc3e587c70f5e175c6b3801480e3363c03a80711b12031463b85d7820a175a062cd8f00ea01c46c480c517da04242ebc5d71af503160388d890bae35ec08580c48baf0a7c14c88911b2503160388d89018a362c23a83ff01d6175c389871d0fe21f44251843d15d918060c88d188baf352401b806707fe175a038cd8b08ea0ffc62287cb0f921c5c3dc872100e235ec082810b021231dc6a48bed006e175e65d873717f501c61ff8d8b053a0a7c14c8d831b2635e40388c770882088462e8d8500a614f45f681070c02175c6a44c5d97863b8429c853b031a225c68c460181aa03341bf841300660f943008fea8a7b3d0478c40719af20b041ff810102062fb46a48d911a8e3d640388c3f0a7a332a622c3ff1b1603ac251844118ee04145b78d7a80eb362c6c7847500ea31dc0808105020635ec4628bed1a92362c1ff80eb179a057c5fdcc3f17e313d46c64bcd80ae1f2c3e38717002a000c03948c587fe2dbc6c540759b16363c23a83ff01d6021c03a8cf300b2074c4624aed9cba0f5e29c858a80eb362c6c7847507fe03ac06a80d3019a0f5c6a4810728422fb46bd803715da01d438e87d116df4fbc6c84aed97da3d046bd4ae382ba332a56acbed006e015c6bd80871b1611d41ff80eb01a6110477f84a304ee09e43e38d791eb6089487b8d190636360a1ebcd8f0392021c6c5847507fe03ac1eb88c5900249e43e38539094610f42208ad487af07ac1ff80cd00ae2fb44628415082601e494283d709f639ec15d48c5918a13d42e143ff9b160ffc6c6840988123642526cccb0e1329246c443ff87ce362c06a8a4d1b2210341ff8bed1b0a0424080810706fe13c46bd8c771a920f9427a84ed1b1e1a642d481c919e60164384829f2022364a384cd8b08ea021c075870924f210f4220853915ab39746c44a4d87ce362c3978d8707d24b746c2440f881e3642524c18d0322346408c8bf0944b3cdc511c279112319146bc483989e630fa31cc09f013a09e40c691031af1175e24a8cca8acb1b1432a8838875f0ebc93b855b144a18e49719127128619944108e54875f49dc93883af0c4215921d7d2e30c722f34512855b0dd21bb452683af15da159457182cb149220a44c78781178a39f413e43afa24e19ac1c583a9075e311c83c85d715aa21dc0bc921721e9208618882fb009e12ec4784639a5c618e42ad9277224e289418782fb14464baa31cca4d104218e45fd86cb0c2649dc3748ae3131e2f142e592ea904349fc51246398ab622445b7927724ae2fec5e686330d4a208441586d31fb218e25fdc3130ac92fbe31d8221102d2f365e692e297b309ac84a4bcda4ee28948d1822f015e) (ReplayFast.packedGroup 6 0x26c0ad8d49008e096c6658279829e05745f88cf284b70dfc42c81af1df2117c230883503b2055c20884dd046246ea0efc0470855026e0ef809a847f46741bf8d891ac6361a0c7c0951ab503ae2068d90813703ac0c68c77008e063c6c2842b17da00dc6bd80f31b22351c444840d27e21c5439090dd013636246bc8381044244ca075cd7b07a23644023818f1b0a10ac5f68d7b18ee03cc0ad8d4917f203ac206853d13362c7438d871d0d521e2c3e8823f1f16363c23a93ef094a168c04c8213069e0b7211fc88902ae07643c940eb87ce35ec0c78d8518ee021c0ad8d49008e2fb45fc803727e203ac38e8f8b08221f4423f93ef0b4608440e081db0bf60a746c140eb97da3634210823f01d6363a0c7c047031e0f9c200873117d9063e0c781df82b635241588306831f063c5f68d7b18ee0ddc0c8c4470e461eec3e588271eae09e46c98d790c8a50446c4418f808a060a0afc47708ea364c6288d8e82b7011c0af8bed02b633cc0a68f451995060e0238e7082b736440c1815f17da056c0c78d8a82b7057c5f680471b1a056c40c8cca831f03f40ef84f51dae13cc6c38d851b1e11fc1f68ecd0b521ebc3e593ef1c6a128c6bd8693087e364c78d8d888307057c5f681831996056c6c68ed71b0a3464665818f09e6363c0c883e7082a362c23f80fd0b52041c03d8c768323011c398418382be2fb4023881882bf07ac033815f187e363427a818300ce07ac0af8d8d107211fc6c781c902b2332c61f811701ea015c27792d3032231dc04780491982023c6c38e7b1d5e3f0c1468cf11af235ec6c2916d03fe40ba0c8c11725a613bc68c8d8f01ea00dc0c88d1904b6097e4448d9084b739ec6ad8cf1071e36141bd8d888307019c0f5815f1b1a20e423f8d8f039205646658c3f022e03d402b80470122077c183825f18ee021c12d818d03de45740c191030a72427c6bc92790b160a943fa8d930f9a12246c5872f1b121104251425f812246640d4816f213e10b4427425b89de045c03380370122361c73d804f21da33c47e18d8522da09dc12d8fe083ff1ebc7f041fd9dc2362a084c057039216a423a808b05323d9481789d70ece1c5c0ff82d3049d041e223927d1dc103c620b918681d713c427e8156814b13c41eb8d8680e316ac0af8f610e6d011e6c58071008e11dc23984711b26361c6c484f711d1011e0528c7701e236340238bed020635240af8d8b0b5604146bd80eb07a22ee2075c1071b0a029463b81031a92011c5f680711b1603340028039199603ac6c38c2903fa33ca075c0a518ee040c6a48105008e2fb40788d8d00e20ffc07584fd19e6351c0e28d96820f029463b8071193e0b0a052c04717da03c46c680711b1602946c2810702ae1e9c27e8d86820f02946c28109019a035403880d3020e35245838d7b008e2fb40788d8d07fe362c65d8f370e261c7413c87a30fa235e47a48d930c8a3cc46c440a58212033406a807101a6041c6a48b071af6011c5f680f11b1a0ffc6c5825f19763cdc38e82790fa235e47a48d930c8a029415ec4711b11097e0668071008e2fb40788d8d02ae057466581fd822e065e27c89668213033406a807101a6041c6a48b071af6011c5f683ff1b1610f422084471b1236149b681091b2611dc14f8697032e32ec1ee8712832f011c5f680f11b1a03340ab815d19960144975811711a1042621e80711b1611046c484471b0a0e0423d8d1926da15242a080cd01aa034c0838d49160e35ec0238bed07fe191431e8d79053209e4084825f06ee1df2084c315062e360c1b18552820f011c5f6803701e2363403883ff1b1616ac39b815f0e2a1c6438e87210ece1f444878d19020e3614084843d088219da084c3ff1b1603ac0688495013a128c66584710e11041e0238bed01e2363401b83ff0e6e1c743e887150e42362c2d5807101a2111c7708be7092a2932023c0f11b1a01c41ff8d8b01d60344080810718ee35242d580471b0a111c084818d032e06446658d19149221ac6c4853908e22b745e14109820231dc6c580471b0a111c0788d8d020e35242d581091af60ffc0758ee10e521f441e884aa808f011c6c381091af601c41ff8d8b06fe104c53d84f71b22404434c8854808f040463b8087020e35240848d7b01e236340388d8b01d6033415e8d85008e0fac21e84411b120e042a4936d08f614e468c8191038607f40b6810f11e107f6239805d0b561d4c77b874b0fa2032c3b08f6b059207f21f5cd8b08e6041c6a480f11b1a01c41ff895b0f961f243d787b90e423efc0808c77020e352424a8ccb01d6034404e8639031a064429c886b1a310af60838d49020231dc6c5844712b61f2c3d783ea81e3362c07582bd1b0e163463b80f1021235ec3e78d85088e364434c87f290ab1aa458e47cf9dae03c62c68c771b160af46c3847300e2035406980cd17da1f3c6a48b071af603c405247f397961f2c3d78ecc81e3033406a807101a60af46c3858d0f9e35245838d7b17da31dc1ff8377087a01c42c68c771b1611046c484471b0a0e0423d8d190a92033406a80d3057a361c3e78d49160e35ec239805d09e61b046798641039603c46c947cf97da0f5c6c5470b9a3219de9b78d888c7303ac0688495013a3cfc526458d9b1601c415e8d8702022fb40818d4907af13cc1becc2919e50b0e0808393020a)) (q (ReplayFast.packedGroup 6 0xf9c0a28039008e01fc6c28051082e10445f68d8701363e2c09d8e6d1b1e043c67980cf01c1026e6c888891b162fb407c8039031a06bc63b803719761c54390809d21ba10f46c4838117621ab203fc07f1d8e2fb203fc039008e4564389873900fe08440ec81d719e63bd468c407f807206340d780fa805700e4023802b1b0a026c9908bed00fe35246c591590e261eac39c8ecd1b0e13d46798ef51a32068c289407f831e00e403f805f11ce24f203fc04701364c845f681b30056361401c818d1b1601fc07dce3718ed01fe07d818d03d6011c02481a9036a34640e0808903862c7403f80fd0072011c5f68057007645640fc87130e320d3c3b381fb092e20040efc29705920bd46bd41c1902a42920d9c09b028a14da0c7c09b0056361407d8d8a82b718c46c8409b9b1a0514285809b0d9636340158d850072011c36d86fd1b160ff40e08bed22b21c4c38c87ab0e721f8c76685231b0e16ac27e8d4919e6077477a82150346346204dc047040a363c6c6809b0b4a362a04dc0391b1a00ac6c2840512dd00ae0a2809b01e2056c98e8385005630d41df415b97da362c04d818f1b0e00e41fa815b1a9202946bb8d8e82b700e40c78d8720063a0c07c83f508e606cc028814502b604ec3da81af0e3a32ec63b409b831e361c01c80471b1a07fc5f683f9013610f40ef8e831b1611cc10780f91a92056c3d787b50f961c742518cbb0b4a31dc6c781af03ba017c10a415b887a063c6c38051028a00e40239337079a362400490a100e631dc38a815b0e42346404e8ef5031a39b4679420f88e60fe44ad87cb0f5e1c5c1e680090e6d026e0c78d8707f2051401c8047263a0e046c4809b266e31dc3d88859207a06a43b38d49031a34640e18fcb1b1507fe028804700fd077e01c90031b1506ce0a28b4f093d063e02881451efa063c0b681b3039f174441241b386fe335a0b6d13500a205b47be418f828a01441bf83c11efa160c8b0814500a23df41bf8bb082db0dfc515415b8346017c67241458072362c0a28d8d02b606cc4b7816d1b0e077c1bf84d91b16073c5f681451b1a056c0c78cf3036600e402385ab0b4a35246c781dd14f607fc68c8ef51d061c6465d8c77035e08420ffc051012204645c941df839e2fb46c581451b1a056c0c78cf30366131401c8d8521564564389873903fe16ac0ef41ff8072456438c87e30a3d073e0ad81c1808e4c820d9c04707fa102c6c28bed00a201fa0c7c1451b1a362c20481451b1a362c0ad816d1b0e13f46c785a5036505b60ad81451b1a362c2628039008e0fc425981cf022e07042d585a51a92363c03e81dd04f22fb463b821102da00dc04d818d1b0a08fc0c78d88839f073c6c5815b008e33cc0ff8205a6422fb20ffc039200630a474181df9a923bd44318d18839f051489b8d8d1b16011c0e085ab0b4a35246c781dd0b3a085c0748345060d07060a28d8d1b160fc40ad81b3807225ba0b6cecd007e111c1ce415b828a3b040ad8d911b1a1314023816d23a6011c81e8c7707ce00e42098bed19761c643f186210a4105b60a286dd1d82056c1d980511b2222246c68d8b007204bc5d381b3084248dc0b681c11b12110463b88591a9216ac4c389890c2a26320e0c6dd1b2222240238e5d0b3e1de4468826f0c2619844c841b3828a3b040ef815a82db25d44bc861512ed056e6c68d8b0072361421190ab083239746c4843f12e616ac2d28d491b1e07746d79390828b149c0a241579e8a2fb20a2cd8b09ba3614089c0fb007225c207dc04707d210046c380fb17d902de0238f4481370fe47ba8cba807300e46c5404d9d8e352201cc09b007201ec5f64039809a00e404d815b1a92011c05b82110b7a15ec6c6884f15c502de02680390136056c6a481db03b202dc6798213029e1e448048cca809b011c01c815b1a92044c05b804d041d02de04d807b02b635240ec8cf301362fb40ab814f0b7e332c42c8e471df1013608985a30072096c6c384730136056c6a48047040a05145f6872f01f205b405b91ed087a01342518d8503fe1f2a0b6c09b02261c0c14941459846467c3b54113813601ec12d8d8702b6352402380390422076467981d71a3202240ed8d8303823a241098e3308e6017404d8bed0e5e03e40a78ccb10b23be4804843d0b1e35ec441829d1b263c3c34787af028900e612d8d8708e6017404d815b1a92011c0c681af034a06cc6658d1902260a645f6872f01f2053c0ae803919e636340ec82a5042e073c1618d8506f213cc6c782dd1b060f3404487ad0f5e1d347878e8502da0a5c6c9853b14d612246c442dd80723d2c6a3833a839f073c2798d8e85872fb404482c306c6401c6c18d7b053a351ca1142c3808e3d7a152c09b02b635240d78ccb05322fb40ae8d8d0366011c2df86f7054a3d7c6c242a58136056c6a481a51a3206bc665829917da05746c685b91b1e16fc2d182a51b1214ec73242a582b6352404d81b30dee06bc0d2845d178d0a6603d809a84b7026c03d825a84f3017c490425b8136056c6a4827919963be40d78859008e096c0ec89211f2a084212dc09b02b6352413c8ccb10b23be43398277035e2fb412d80f900ae011c67981571f16363c6c8847503a60a6422d883503ae076c68c8d8301123c4c6bd8d47053a3c5214ccef9035e21647c88f13107509e613c8bec84b7) (ReplayFast.packedGroup 6 0x4e02380011e8a2fb42d18d870026362c397847301f200246c284dd005610f425180a50f9501362d985b7052500ae0048d8501f2001400085a30072011c81e931d18ee0e0465d8d890e3a11044a340139b0e362c0008531000a46ac1f380471e8a2fb42d1847301f200246c280511b2202943e584a309524fbc21e86910d2635ec1e38d93056646e2004c0050002168c01c80fb22b23d4474340058002168c01c818d000a31dc02481af0352352468c81c3001236146c580fd03f61d9438b915903062fb2004c00518ee06bc6a481a91a32070c044818d0002168c01c8d8b01fa07ec3b287690e2e1f440048d8700ba11cc775801317da1cbc127801509520b1c17b8d7a8027362c0048d8708e6001463b81af1a9200042d18039031a03f402380f11b1a0fc40094009808e00249f38bec8013001463b81af1a9206a468c81c30002168c01c818d1b1603f40fd87690fa21d9438b80670012093c09d8015887a116415e84a2801303ac6c54005800206342d180091b0a00545f680051a9200ac68c80911b1601341f3872f08160dfc6c68bb11199013607680391976026c38c8d8f0ece2dd2015c005012e00042be919a800b00545f6803700123614028818d000200e40d18d19005633cc4708d8b1ec60134002843d088242fc6c480951cba4db425384ff13564602026cd8b17da102c5f8872e80572fb42d18d8b1b22072c01b80ed007210340028cbb087a1104389871d1b121d2c3e893710a72469c80c846f1b261a4c2544015809a362c00080091b0a005402380f11b1a06342d180390056361c1f884730027004c40c8cf28027071460880130ec100ae0288ffe802b03cc6c54009801203b4077804d17d900260c68047001233cc00a80391c6e362a00ac81917d900260c680090e4a07f2004c18d0002168c01c8e830ece3bd46088d1903463522002ccbb01da3ff2000c1451b1601fc6c680e11b0a01440028d8f000216ac6a481dd0012045c73681a303623c0c7b18cc91d023bb2004c25f19e601fc6c680090056362c00085ab21f63522004c02b1b1603846c2800100fe36342d58d49002a0f9c01c80c9017a11dc23984710922125c0af8d931b0e36246bd84131b22351c5f68f590e361e2c51282d91f2631da000c0051b1e03846c28d8b005600e4023800900e233cc000847708e611c46c98d871b12104c04a861b1b22057c6bd8d470d321a1c5254071822e21840cb4001801200146c780e11b0a362c01583e7008e00546c3800103a2072c6c18d190232068c4318ce5056a386429c83631b123d7c7b7844118ed00560028d8f03ba03846c280511b1600ac01c804706fe104c2458d9117da222407c80e9052e388468c81190346405c67291430065000603f8d8d1b1600ac1f380390002004c389801522ae2fb200acec7001303846c2807f1b1a362c01583e70072011c6a480fd0012104c40c8d871b2233cc2398467038a0a5c00987610f8e42247b593ef069e1a446688d7a80271eac39c83cd002604fa004cd8b1a9203846c2805100fe363401583e717da0054004807118ed002607e8047109e10f422c8d8908e2128c3e587c90e2e1ee439b8009085100565f68d8b1a9200146c780e11b0a01fc6c6802b07ce00e40c6809b18ee06a468c81c31f96005455b8cf2813703f401c803719761c5438c87210ece027486e890f087a1c2a00ac18d17da00146c7807f1b1a362c01c81a91a32070c7e5876709fa400c6c3400580fe36346c5802b07ce00e402385a508ea00540c6800519e620645f680f9013635240e48fa11f9e1d943b487170fa232ec2518c77087a04ee17b8d468137011c0a2800519e6045c00a807f1b1a362c2d2858501c236140288039034606c40ec8d19215e21847b190ed060e085c4c183c706c614ec22b8d88800b00540c68d8b08ea01fc6c685a500560f9c01c81d3031e2fb404d8739027604fc6a480051291063e03f813d0b0a03846c2818f005500566c5847500fe36342d2858501c23614028802b028a00546a48e6d19e604ec04d8bed031f104c282409b87ce00e404d8d908277074c01c87390fe23bd42c58d190a72218a04dc0f908ea169438987c70fbe01dc25486330a4500566c5847500fe36342d2858501c23614028802b07ce051401c80fd03920054679805910be2bec2828d190826026c77a4071828a00e457d8601127d00560e48d8b01fa11d403f8d8d0b4a03846c2802b07ce00e4023881917da015c09d8e3509461a4421e903d18ee021c01b8cbb00e21c4c1a781df002904ee0e480fd00721f2c3e68bcd0e2e1d9c65d8077180231dc1628f131af5038607080b717d9038603f83930056019c21140cf9ebe067a052cd9107962fb401c80470f5e1c5c65d807300ee31dc0048d47105a3d7c2fb82b3033d01fe6c5804700fe055c0678d851a9203f401583e70072456438e87d101c203ec0528d8f0b521e1a07dc047087a111c4278c7681c300e40678d8522b21c643b38d4901fa063471b8c77035234640e181fb0b5202946c740cf9a9203f40158039082e10445f68d87019e06340708cf309e6363c0e485a903f61d9c80140e1805610446c3841718522fb2067c02b0822361c20b8bed00a235240a2813b022e0df204dcbed0072011c39e8e831e1e1c6414b8cbb00ee31dc6a380b10522067a03fcd8b0056))) (q (q (ReplayFast.packedGroup 6 0x8b407880f7075603b207bcefd01d503c69748aff176103b674a8afb26b503ae07580df01a618c417c804f046a4e848b39095102e478a075ca1901be461c06992e901da0be44238d470cc6174c07540eda30e034c17c926d1a8d03ae91585c681bf0be406f80ed022e03aa076c30b01da037c110804f230e034c9748d0f0bea2c34184904b112e301488685d10c0618c47578fdd1bf636e46038c9319f6378c6f4893b1a660a7c07b808706f2072c78640ed81be04b4075d2e921da4e82070d2811a1d037e0279187238e0c8c0b7811901be034c974831521da18c47c18dad1b72324c0ad8d470535037e3bf80d380be39a41778bbd01a60bec146828704620c8c31880df01c221ac54e83bf1bc62d2c6b740e185f6013c974822b023200cc0bd8da681bf0bec19181190456013c57393d105ae434a069c05f05de09dc7588bbd1cd24ba4070810b020a03ac18e832305fe08c431882f9051e2d4431a80d3087a04a427391cb1c7e00bc36085cb203a17643268fc71332037c10c84a107e6489c29b90c281bf26641c9849f08aa138c28486d3105220142f4935c81a7017c177827725d22ef475880e1020a03ac118863102160c7417f82f91cd208bc11582fd01a603b406f80330712467468b84de81bf18d45a8802f209a10ec4bd8cd501be326a076d2e9181103ae02f814281c3427c53240cf82723312064c0f3020d03160d28a0a817b02642b786570c4e126c1cb902108a61adc3e0880726f902de31485ec8163174c99340a5a51a3d1a050d145220901fe03f875b086a08f204dc26d2409020e2fb904280ff014c03f808300620ea411a4083897615d48938435207e060401982730cd615d421a8dab1752205c7fc864d0be605fc35f87930aa2028450e407f813610d42ba91270106029c890807f014a29e4865831c814b10d4041828d014902b657c8b7103e2284a052d2cd00fd026e21a828b010501fe2ba91b100fe15d42a884c12362020c05691d71bbd020e3358bb280ff15d48eb84311bd901f6752932c80ef0e8c115895280eb153c71f407383ee4bcc07f835a80e314547b940598caa196455286570caa2cf432a8b5700b201d4374869100e220a43ea87e900ba195441b8b6080bb12bc2d640598caa1a4402c807300ea01c441487d500ba283c7b98b6080eb195453840738caa2d5a02cc65500ba01645ab405d8caa264a02cc6910dd2145402c807110521f5426686b500b901c67f886d280b3195402c405d8a2a3a9c41487d50caa1ba474c839309a201660938a0e809b02a414a40478af6426a01bc0370e6a45142ea4037806e0f9c02385f507be23e402680910126023c04a88891926301c6d68def1bd234cc076936708f21ec43d78e83234233ec1818ddb039a501a026c72b008f445406c85d48073411c6ba9220806f3bf401b80451ce203341d28a2a806f011477e8413082e00ae013802d20b100562f788248027035c0f18a4f0065002627d86c0800b49ec213400185f6000400280131b0a002467981171b1603ec76f8c1f17da01347f28c768013362c05b8bed0012046468c80131b0a00e47a691588013002468c8039008e3bd4741871902ae004c6c2803922b2362a004c0130012001400a886321564f4200ac0150012170c00040158026002400280011bfe42cc9e840139b16004c6c380091b1a001401c804707e200543e587170056362401b8c771976055a01bc459109d00560098d87002a00dc0048d8d07e211cc00085a3016e2fb407c84a3087a108498e4037800a46aa015c0091b1a0fc40f440159b0e00246c683f108e6001400085a3008e00541c084b71b1240f463b80f30449005626c84c51b0e00246c683f108e600042d180390a3e1f7c3f087ab0f964cdc6c484ff0b26121c4a891a9087a31dc07984a28027004c0158bec8027362c00a8c77006e004c0048d8d0002168c01c840b19761c743e8804d087a11046c48095090a397402c8bb90d2201740628d9280bb168c0238d9127de35ec15980e90b2e2ef202cc4750b26363a026c039001236342058cbb0e3a1f4438c876701da001400085a3094611d423b84711b1e364c6c48e19012a289468c8d7b121e057c6a440158012363400280391b1600ac5f680f9081600543e5871700ee3c4c6a3402b80a2011c7ff4013800a00042d18039008e043c08b811919e6346402c80890396004c63b884f1b1600ac09f87430fa200540418bec802b00146c58047109e00246c680010b4603e42058014805711646c484710072011c1f3841317da364407c80150f961f1c38b880100ee0a5c0678bf88027045c67981191a3200e400983e708262fb47a68cba8027045c67981191a32072c08780091b1a00042d18039027e1cf474187650e32243c6a4807d17da103c65d4009800a0004009802b001201346c2805109ba0dfc0b68f7d263a15ec33781cf274d01366c58113001300240238001000a3d145f6802b18ee00dc07680130b4600e41f3841100e6362c6c88d850e3a1c5c07d87d1032201d42558d7b1b261a449564009805631dc00980471e8a2fb401c82771b1600241f384111e6e111c6c240099b16004c02380011e8a2fb427885251b1e11d40048d8500a247ba015c001008e0014427857b01623d145f680391e260a2c02682931af635e46c785bf17ca362c6a480eb0211) (ReplayFast.packedGroup 6 0xb2c4698994838b2a6c11b89b7043e18843618a5b14222a9c16581c50cba1b8c6b88c4d0ac615b45a08b6318822d6211bc23714222a6c8fc821f132a07b411e88330f423db41aa423d8c421b4c01c89f8846f4274310823116ee26545a0832500722d6210fca9b15e5077e8a6809e835f18ac0ef40dd81ba188410f865d048a20a44028f6881bb037410f81c50cba09dc4d2920b13be446c4bf88df09ca172c3b6894481bb197413b80dd240218846b8911b1536272a06ec21f0cba1b0c11b823d047e2d042b380dd049e20a44158eb9158e3afc579832d070e370470f80b916c6280457f817b035e0c8a127c9950a361884369423fa392087a06ec21f0cba178c7f8823f07260374122c6d30a123aaa11fc773043d08f611b821f23922db211bc65d1e450766873877325120e9c1dd8edb1b8d00860ec8020843f0ebc32e82770bc6188411b8cc5061e4d84092833f043e0ca44ae86d3178a20a435d87d5224508de13b821f22361b2c10f832d12c608dc38286210cba2f142e592eb15ca2b847598c3915b508de10f82370c421b4c4148805065a28846b6908d15e508de365850b0c421b4c10f832d15a620a41d7865d22fe2b8210fc621075e3e920e2c18d0c420cc432e82770bc635c41d785630ad2071402f8237043e393a11bc3af0ab6188435986cf105220142f683931b410716198865d0c4235c42b48563075e0714367821f98a618220e2c3af0cba20a441988050f42179c2e581c5033213944e9419983323cca0e2c3af09ca26720c4c1890cb6188410f81c50662223a0e2c189141a196c2b381c4843f06244de865b0ade071688d897e83132a9452a8b6915e2283c0f882cb1e664a0c6ac417d838a49cc802409f8126025406c80db1fcd00160798441000a027a0a9cda31b32101c5f9410d8062199c2f08269010103167088e2b080230c2040c64b1f9a193a01cc667096608bc36091c90bc2174c2ef80812292331401c810d0292231c009891d018a0c340a9864d212641a20a9c2bf1e4206048d240c5a23a41fc326408189661b042ef85e1239208bc33381312096053c74080cd01ae03648a6891f231e0be4183403989661b042ef85d3239208bc3338cc50072009c0a4910f094e149c1f28fc701ca424c88e9069061900e68a4923f198a12cc36085df0ba617848e4822f0cce23c4049808f1112452c8a8891f112638247bf808121d646bc27a8423182a00e41c98909120a236c8ea8902810312cc360822f0cce03148bc910f0a4e053c47880810126454470486a309b6248c46b40c589661b042ef91c9045e199c0629149198a48fc0868149118e4d1429381530a862fa44c581559daa1c120a9c667031209ac4d89054821b23c46489212818b177c098904b029e324474080d71226168200ac237118e12fc0a4911103c6005406285271f0e04342168487091e061c0aa867320aa225c326410d8036043400a8ed8821b05240138237118e12fc88881e302fa03a411e80c50a56084c00a85271f0e08fc016867302a64004666854d08d20a34086417d818a14ac00a85271f0e052411b88c7097e44440aa8673014e247450e4155802a3b6a0a9c34902f903160a484bf046e231c88881e3018a452484c90da818b052425f8f81046e231c00a801b005a009c6f3821f047e08f488881e307ce3e1c3328fc302a62e1c0624153a47e09dc21e81e3072605540868f1314f2184c4cc815314e226548d98996821b19940f1810d01d20914132830d052a41fc22c864c848b427c67f8a532002153432640c58cca03141098e770c8e1dfa11fc413082e4d1211eccc5046f12fc0a482f91de64c449ed911484530f7c86787350ba248d401581c3006e2e3418080d725d63c8428242258b9a186483a42218bb220949e9421f87b6358210cd02912f908563c486bb039108461758a34841f0e6c92c81c8840b28c458e82cd249507fe17d8b0d206d07f61978fad11a507ee1938cf883330cb432e878103320b92062c0c5034a323201ecdf70122024c0478d431b6632cc01e8d1106020bfc6d28e03043a494c3a88ce6807b37dc01e82f919cd00f60488d4323421cec39080951c4a023c659803d1c4d0426380810883f31b147d441f78cb644220f4c6210d9d077e2888dce83b316040bd895f20fa48f20e8c72b0ba9073e18e831f05f6088488e8181009e409a062c1d7018907369748f9e8057006c01541cb8706134a0e4c56b099d05b6196816c838b146495e41c38bba09120e0c55f26010036345800c836b23641d741b3812218320d8c673197d06be049915e833f1c0c72641978a2a17c20c8c6c7099506268008188831f157c11b41838cae1a7a0bfc32f05e105b632c905a82bf08cc73c415b8ace44a20abc56b1819053e2ec859a828b0cbc38341438a1e1e241cd918481c30c1c184821f01c20c8209fc49d214504ee1b88fc28273195c38787c310124df41cb85cb0899044e84f905480bb1f543f4805c821f1a0c782410b8d9e20a441787810e1e206c2418f768213198411c91bd1471041e330830f05f6411411c861f045204b44688f78820b10d43328b3b0aea211c2e0855681f7120452f40f796a20bfc59040f197ae053c671840119b103b667a8bff029e333a075c0df25d203ac115822f04d641f484a81191b4e00ca075c0df25d203ac17c804f108e)) (q (ReplayFast.packedGroup 6 0xc00786f9197a09d401880a51db9003e020800f00060bbc001808700a224b434b8693191501460438c87125a22fc16788ae8083191c31f80030c8a002c0d681a9034a014437b890d05e601040d2807c808318fc323864500a20bcc6fe85a70b5201046aa8ce10176056403d8c268177214442982cf10d1010629786d50082351c44c400f8c8e18fc00186450016243400781ad034a014437b82f300fa16a42d38e290daa37d203ecd531259003e005890d0c8e19140438cb10b5231cc0eb892b0d81002e00586450016000c04480870c7e191c0078c6b1a8a34f402882f31a5a1a5c496400f8016191c31f80030112021c0078c691a82014449682f3043e34aa028c6f90d5632f479c400f8016191c31f800300a2243404480870b52003c49686ab197a3ce474e8c5e80a31be4486892d001f16a445788bf010e022c0e2400b8112022c692800b1a4201440078d230b4a2432028c08b011234a4001805105de348468e86971156212c45d40518cc22a3c93391dd17c1003e044808b0daa347a005c0890116349400186410016348437c86f11de2022404582f31a3a349c34c892c80173bc4044808b0c7a4b1468a890d0b523482001c08d0252021c03e800f19560504001805118ce062c62d8b8f1722002c06180bf018222fc45988e513aa0914193814720161d02007c12b0006014403e812918ce062c007808d010e329c7d38c970176141c25f921d18de328c2d4890c817702340438c670316316c653808b18fe02ec62193a30356069c0038c6f029a328c2d4885e817702ec061808d010e17d43038c7518f1050603e808d010e04a49338051125a08c45c880031d5a22fc45988ff12320ebc193823f0ac904ae001805100fa04a40078667044e021c046808b18fe319c0728ec502424854633818b1c0a40cc3248919124a39d4297890d117e239446a817d10dd04a60078051000604a4095842f046d04a6094808700fa022c0078ef117160144001890d117e22cc47f8237064e157411f823124ce24642b2892c82530144094812b12565052095c07d0112021c1888c628253191403e808520d604ac2c188ed025221dc0de412991da41ac03e808503ae05c488c81288257000c5e0400f800601f40448087001e034407281e303ba079c6338ea9036e317c62a8e5d18ca3eac2979321175630a4634400f8006014403e8fc118ce3b142a5802d0d821684043808d01ce123c24585d9001e2492028c00300fa014409581751f8205020bac089010e022c06880e502e631847548b19063d050603e8089010e022c0a0826b18c105060288c3900fa063405d800b010e022c0a0831b22ea320c63e92f105fe1b546368c571cce32020a0d02302ee0144332907b15cd04ae332915480a3000c12786f91b76097a007d02b049231e2001cbd9000601f4339843522a9000e2bb93a300fa2434001892d11ca0224043849d18d1000e046827900fa021c0ba808b18fe41a464b800318de405c0958288800715dc9d188bf06a207ac0bc807d04f212ec2bb81bf011a021c2a88c851dde2ed4046808718de02140458c7f04d2199c0018877003e177c1c892548007003c005800301860214046808700a2053c0198a8d06fe17d464e83d30f621ed4741871d0282316c2798ca507f21cda095c54d010a021c046808b00fa31fc1328c1904d215dc6ea866702f205d49d1818d00064f5400392f126c632146518bb502563264029814f00662a341bf85f5193a3e341288ca8825702ec005808d010e04ac65286d5191d0a266df8279887215dc03e866702f2021413782691dc909be14a8c0304db0be41b6407d815e01f437c866d1b762a3c12fc3af0112023404388ff11ca23cc79487ed0f86097c228839b04b5097e32d825b84622462127c92d0112023448688ff11ca394475687bd21fe23ca03ec07d121a24b4057824f093a2392127c089011a022c69d8d21051219146958d41043f1a5469f415ba47e04b4410407d843e1bc437c807d02b605d40bc80a30152053c324864f04d23724299424591fe08fe3c68e9f01120234045853f116622fc35e92c0847b053c1ae415b843e1be448680af0112023404388e51d5a24b447f88f3089e415c794407d843e247437c86f1015202bc03e90f5086e053c625407d921a087c11886f9015e02340438dc500fa22cc49688bf11ca2464193844f0d8a056a11bc18b1cba141c5e080e5125501f605180a9010a05cc0bb807d119e3ef482a421f835a37520d1d23f0afa1bec10f81a30a5a172210fd2bf0112021c045821f046e15f437d852d19d508de37d8c38843f318431f8c66838b05b49418bda83770c4c49a415b8f8a056a04dc1c5170649c40e28b83247e013c1888a9b25d2026c1158d0f06160c1c0f28117006633c48ce83891d961bc4379821f0df64acc25e92a503760c8c7bf81a9052a3ac411b41bba54a4acc145831b037646b4739823787f62edc2d08db71601087e0e28b83013600e4115923f0622343c807409b843e07145c1923f009e08d4111809b183a3b2c37891c2843f07145c1831125d207420e2c21f038a08f441987a110521e0411b8a5b154e3cf4199831d04b22a9c11c881b170108f631086d30a123aac4fc41c58c424ba40e2823d0da62ddc28481d121da39844fc82f91e0d08f641987a1046e087c52d8a11154e) (q (ReplayFast.packedGroup 6 0x3060238a47073218bc75a80c10fb220242f685e90cb61734597810f16c50306284839926a22612028c04711f618840288a07148e03043fb8b5e8183000c197850d03e21b4c104883110661ffc3d0931900e64a4c1ad847503aa0b14a0180ca80a3000c023866b0182037454c8b5f015e188428686d314121ad425688310ffe160c21e80bd0d2213142f188fb17aa1b044c28ac10bbe07d48328d4b064e01441048f3b01fe11d40ea83e7278903062c18845008d02f602384c523220eba023c003098a23ec5b28655008e2d9c3128a4705a602f437683af24ea15ac797913d21ca341c4198477130a1e840f98cf91e4a0aac9bf87d10f2e128c1cc84930d0102f65b28a4705a6011c5b386250caa032459780bd140e0cbc3cd80c081932d9452382d3008e2d9c31286550c2e0e6c30486b10926341c193832d16c619d4560932d153102f60c68b65148e0b4c0238b670c4a19544c285150da6373c9288829105e20cc1c983990f021c3c3d08c25004a2a6423b9269019245c2023c0bd16ca19541a78a470c52038437386b70cca011c5af8105140e26140fa80b719f22a643cc88050bc904165af87d3069e06340f880b7130a084c54c81271fde2e52070c0bd098a0d3c480866501c2281c2c192bf075e0414193832d15822a6413580af0b3209ba082c665257e2d7c5b28a4705a607e43cc9231130903865b28a4705a619541978fd30f3203064698984817b2d9432a86c5165e0304503832f017a2c2c52382d30c52038409f929516bd038650386b70d7248240ab40bd8182281c1978b2f073647d45b28655098a1b142f183e70c4e126c05e83bf1532199c09c8ba31ef503061a780c1018702dc54c40c196ca291c31482d3165e0e6c32a9169093a4d945af40b795ca09dc1778b650dae2d7c32c832d148e0b2c4c281f524621e6406080b711be084c5cb8b9923cd02de1968a4705961b5c5af92310f3e1ffc3cc880503ea196405b8b4d075e1b1c287881311de2e7c59786d5187102de52381370a5216042748c0f072602dc5b040c1973a2e6c6a8881304262a741d740bb8176092c1288da4817735fc6e940a584d617cc83e408d8b06007400d804b1182014c885824102e622f410b408b82f608e419140898d8e3f6a043c32922490216198822480fb157c52c4051815e19cc2c191f108d9003e02d805704a9000e007800300fa20a40f486c9124a17640428bae801f0144001807d1052003c0f486b30c42021c48c87f911310146457800300fa20a431086d30072014203ec08d018602ec04487810eae003c043808b014a01f400788a520a221c2052c661010a02940ec408d811a02ec3c080c0811b030c05d80890f7e1e04007834f00061b2c046808701161a440b68705114a304c227889e818702ec0448781001e021c0458579108a03040b688ae8183003c043808b1156487c52f40bb811208ac042822f12da000c40286c10bb2249412d861500060214117822b12da1b042ec89250d92172c1178003010a08ac2f483ef12da2aec1c988e502621282052c0030d9602142f5408991e6029405d87e90112023479488e511fe003c1a780030d9602fe78e909702a902ee3f480850112023405d85d3017e3ca4060889f114615d441e82db057243dc03f8a37020a2122060c781001e021c045807d865a01f413d40bf8f02003c043808b11420cb413d82cb110d02ee48c8781001e021c457917111310296052825b0f0222bc007808701160cb49da40a58f7e0294479405191e61454437400f8006003c0f48003001e1b2449286210da6142445f80030d960c3c8e482211a6e1352007c8bf001e0284028892c814b0234043865b21210146042830f0083135c182400f917e20a4402800f0caa01040018621010a02240468087208a0c3c662822b2172179c49285cb00a234c464781a91c8501467f5838d006501062f18089010e022c54d9045061e331460e8c7d1a3e46640d48ece801f20a43c08919046222bc043808b0cb2003c141832915362202007c087011609fa001c1bb117e000c00788ae80072264001832f0112021c04582cb0082014414086e9033a1d743cf8f328083010400140518f061e747994003800621fa007c00f000606ec044808d010e23fc43f88bf065e00e447984af0fce01060f6886e801f24d400181bb010a003c43f88b3117e0cbc020890d20a207c43ae879f06220d5419981cf060d010649a86fb0ae23752007c00310fe003c49a905d1219003e0078327126a0224045856920a207c43ac87550eba1f5c3c6879f06321af401c88f309c2226437c8cf91259003e0dd88be80171b148294003926a06ec0d1800f0006021c045923f062204cc070834b00160c8c0b78c7c80170c4491f813301c20224046831b001634c2007c08502b5000e1888003011202340438c8f00a234c2005c0850112021c91f812d0622318c8ce8a2b1d5d000e001800b010e022c4e888bf115e003c3cc878102da08e4496400f921a2264165923110dd002e005891d0112022c1888d1e8017003c005808701160144020407d85962262028c1a9247d01061888c7c801f002c00186451bfa18fc323800f23c2243402081a505e60144297892d0c1e354c52e85ab1c5901463058925214e367a020c0030c8a18fc00791e1010e32d4656892d0d2e0bbc644400f8c8e) (ReplayFast.packedGroup 6 0x15e00182f9001228c40338b1d05a601b4365881100a615f44b88bff01da333c013805700d60bfc180815d1aae09346c086d301760a9c41788330b7e16e46e8870f0f421bdc6eb81fb0ca6075423a869d28521cca036c06d017a002458f40bd80ce002402f83111c0248fc36c806f009e04b49d5822b023623c2036c0bd001201b44f440bd8012063458f806d8622380403640b78caa1b1416981fc80cf002405c805f24e202f40338231162a030442b80b70fee462c4f280c315a227a45818395065e39fa061c0c10fee0024582800912e202f40338231162a02dc06087f72316017c061885713ca0c9432d8acb065e25fa061c9e3064a2782060c00900ce02f4938881112e2017c1098a510182151c6ae8beb1ae60be40ae8cc6818300e429b4067817a49c400480670fee030c31080c1016302c458a40c3801249c458f4067a4e2002458f800900be02f440e92710c42019c0508b150ffa46444bf406780be478c40e881112e202e41098a5113ce019c5f58c7113d60be45a88cc702ba2dfc6b98a330122047429b91f30ff9030602f8213102225c403382f91f7614dc28589ee817b49c440880b71252014a05bc00924e2151a058c0dd14fd01be17782051b7101b6004805f0622019e4b8821314a23572029c00912e228c402f806700a63aac28540678a6e016e25980390ee62dcc9434053985e37dc17c88c322e627bc18090f3235a508405d4027999e05645ff4009804e00247ae40519f0604ea013c05125ba009c00485ef25a60fda013c0510bde1b04028805f004e247c4d54027804e01442f7830d222a03645d7405180a64b7400480511f86072c1fb405180722372013c05301423f740508009004e014c0e18234804f0284013822b00ce4f6a013c05300523f7c11a857f0bb50026004806d00a2017c013805b123e33c202dc05106fe017c02d806d001201bc1f28027061a0c240588605062246246788093036624dc28e851110b5009e02d805f004e01be0738ec307c64eda013c37f104a006c01383e50ba2127c01c806e80130024028806d029202dc1bf83e50ba223742e886bf00724a1a05bc0db19e101b60288223005a00a400e837f11e202dc03683e4816f00a406a80e5090a340c69a86651f89016e02d85e1016e09cc328405b80b620945e7801b06fe17642e990931f8d02de00e92e906fe0f94906806d89661cac1e2405ba5d233c2028c389102202dc02880bd05fa016c06a83e509da40449a6405b817a017c48f80c1213e1234245846f069202dc02882ff05fa0c441f1805b01362c8c06185370072334c94686a901be01b48e886230931030e591805f018a01b407586a90cf61bfc43d86f680db01b40618bf4818b028419c40c3800603145e48c3303a604441548f0101fa03fc5f582b117fd01b6001840d080203e40628d9b1c2603c466c81d305524d5a02dc153091a122c242846f07c6026c591806d00b6382c2fc8e0c80db30b42fc8c2a80b70c5420380c51c5e388c0e9805b1b620c6c69f811523421d3c78b405b80060aa402d821d04c21df43bd8f1f0e5a01b47b840c1816e017c05e8ec3206a0f9205ec0b709ea13b418680b107ca039c9ba40b79022100a058c4f5278e1814186406f95fa174411a405190222d2a023cb5d16e2284c0c78ac8807f10cc4834017802e2d9c1898ae5002e2d9c18890b1069e02dc54c823116c200e40608b4c802f011c01f8b0b1202005c3648b6300a22a6406e8b61246a1cd44d58fb080a3005c31086b5008e2d7c118803916c22d341d780c10a1a2b943698cc522c620a200bc04716be291c480805116c203743168a99002e2d9432a8e4f0b961aec360822b00ce2d341d780c10a1a2b94032871080cf08bc4b64017808e2d8406e8a99007e2c2c4808067045e005c59787e50cb63c8c5b140178456199c235857f075a005a033c04716c2037454c866712022d340608ae50e020c3c5e886a7060901460288b65007e2c2c1188a99008e2d7c05885d31dfa2d341d78c47072644042868b2f04723a9c32f8a0710520cc40c8405184622a640238b5f148e00fc58586330cb20b34872849d1ff62cba023c0bd00de291c0288b650c662b941698f2f227a20bc3bb825700ce1b2c01f8b0b16c2011c8788b4d072614c421140bd80de2b94523805116ca18cc797823102162a62037c06f16c2240418781d080df291c0288b650c663cbc4808655198a07a4791812510522d8c40287d522ca2cbc06782151699014652380a116c218b479786cb007e2c2c0378ae5008e1b3c5a68829133e2014597865b00a101be52380a116c218b479781e910522014028865b22ca2cba028d0b9219a2d8a01fc0c316c2291c05e8b670c6e014436988330f4220bc3bb88290f0220141f3805f15ca032454c929101ba0b2c8b893931e6606646d485a304ae03bc01f81c700de1d8a064c0bd01862d841f3805f15ca011c01c8b4c8187291c05e8b670c6e0144369882f0eee0f9c4c2806f00be08c457292c7153102f605e927116c20c4c57280c1169a00e406140bd87ce017c9388231018501464c2851d0a322d9c36b8b5e808f02f40288046818302f402380c100a32d9c0288b2f0cb60e6c0d78f23161642345b140c1948e011c26285e301922c2c1cc862f0182281c58586f9130a01bc7f483bf1022305a064d26f008d))))) (q (q (q (ReplayFast.packedGroup 6 0x381c00b86df02ea06540fc81a3905200aa0cac0710afa211497485e303b2381c00b86df02ea00ac08f8829070e2aaa0a2ca81032a2c9208fca73031e2b82038c0711dbe3d8c9748dbc80e3047c00b86df005620a43ea81750bc61b0c03881451026196c07c819d94fa2a847b9894c82ff0d7c0584071823e005c36f802b10521f540ba85e30d8605fc2b187f7019607e488f820b00e22a4a0bfc11f0fee005c0ba89b90162063c4d7819513f5047e97588e10b96059c08f9097005620a43ab88050c42178c2f386e90cb629f4536894d01f2049c0bf411f896a15e42f1811e83370e4c6e080271b3a005a0cac02b10661e84414878115c219fc199831d04b2206a060c0c11b822a0a0c7c5390abe02c20bec16702ee0c6c8ec8f2882eb274488d8621005620a440286eb004e3c8c04d83df0bda0e4c417870f02ea1b2c846817d008a062c06e870518722aac0c7805703062a2a0c7cb5303ee2a0a0c5c52b083505f601386eb1e46026c84683df0bc628a476d92e9005620cc3d0882f0e1e3e0c5e992110cea0ccc02b915b14be2bdc79e8aaa82eb009c873911a82e7178c2e585d9167e179a0b8c65b1e150456298811482df27c44be408b811603120b6ca8b0ad62a5a0b0c50d0b5d056e68d8d2f04962f720acc5351a110556196924d029b0b7c3fb901a827b05dc135823d06ba193402685d926bd045609b928f1cde12e2079c6c518f503ae1188673052a0b0418e833300c62df457c80bf14260cbc1a98799100a002a031c05f00c6160c4b2822b0d5d018e7ca813d1f2a018a05fcaf9126e08c45be811503d603cc5578b710fee03ac05f8ac881d703ac5b5826c822b08c45be80af0b062be4530814d0fee2e147cb86550c520554564822f25ee045440687a106b20ccc18e826715cd05561188b7d029a1fdc57c80bf864e02fa0a6c14d02a720dc00b414d8ce6395401c8af9029a0c9c84e8ac8829b1a445b8855d13322be4530843d12622d7426a805d0f321fec1ad80731a964bcc16285890b0e01bc004c3e7001103ce0fa8998817f20dc56f8af914c21b145c286550c52045440688090f42210467c8b2703d604dc557400b817e2be45098a61002e2b7c2b1800b0af621145c280b71331002e509801715f22dc4056800b1592009c7608b5d1d462662005ca13002e158c56f8a61065e002c5c2867304d641547f7907d0f6e0d5c1998167170632bc3f787dd10060d542e685e90f320e4c3ab91cf03363d0c5ae84c925263ca493180f3122904f600b8a130ce624dc02f8ec1133213545ae8127232e3dcc3ee874902c204f413590550682431c0e689b10d7e0f6c283406380be018c5c2815316e2284c7608b5d133213548cb84e70299054e32a926116f90536564832b0542049c2b686c70dde43543af858514c6483a0a3c29f0552094a0a2c5630abe27b20a0c331154904fe89b903682771afc6f341398cce4ba482a826b0226294c2754013805a209486d80131ce904c62ba801682572cd451e8cdb151504a632a906e823f47f47e1411b954a3cf452a4041861e0b9c5f18040822f427c8a741158dca17b2088d3db1fd604840de410f873637940e4410b8cda3e74439868904c5041623a806e800f145409393510896001a07dc30f198a411432981df01f61764468811722f903ee32981df045641146f340f99c3a27ca078cfc3250e013c842802681df178401682731d260b6c8e240ed81423c9c94d8e5681cb25f406e894e81c30994976877e801733e43d0800a815324445ef40a3814602a482a909f20fa421c0bb88d081bf0a7407f806e81a70d9c00b4093812602547fc40cb8dbe158c40940c9a18216ba062c2391471030e12e8d0a81831b7c7fa40b9a20e009a058c02b10521b0c40986df002d00ae0f486c9016200ac05c89271dce4524259813111e102f6760802681734724058406b867a1e5403540b18c4207a436486d313f2260431086d30a1217649198c59246d00ae0f486c90c421b4c0158b6d0a362652015c6210da614240158229004d00ae05c80390c421b4c28481e90d9202ec28b80b100562a9c06e8b7681772da4021c0dd153d00ae2598b2d07be3e040e1802b0296010c06d91370b41010e259804320da4a1205cc621131e1b4a001c00326fd01be0018f5480db000c400406b80061cca033c06b00ce48d2035c5d10386451477e8b8d1fd60bea033c5d107b2181c08f90e280af03ec7a78a7705a62862029c857002d009e013831100a5009e0048547004d014e033800914622c740138629162a22240e840278012019c58e8a3100be01b43658053004e01bc11882fb162a03ac32a8f23276625fc02b8c3d11722734567856d03fe2b2a02bc06f1e262ef41438c93215a3cd4699873f032a2702013c05300ce00240368b1d12e228c405c802704622c5432a805705a627ac46980b7028a1e642ad856316122014589801680af002402f8ad2804f0be4029806d102200240338b1d12e228c402f881d05de08145ff8ccf004e057436988330f4233e456940538012017c569806d0d962044029800900ce2c74518805f05a6015c17d8db900de013c09680eb225a3ac45de822b1e6a0c1c51f82af204e2e9202bc06d0d962044029857d00ce017c17c805705de0a3c5de828d01a608ac11786f7206206f479a85bb177e0abc18685330315) (ReplayFast.packedGroup 6 0x258c1868f5303c204944638ee480d708ac846822f116a1904354405d85820ba41708a790226052c02e8333222a0c3202ec35306b20c9c4e28938808700040098021184a19cc23184651e261bcc71c4021804e004c00087f71d82178c3658393008233bc00b801509aa00ac41487d506ce23d200ac3a1076200541138583015e1fdc1368ddf180606c44124015802a377a009c021000219cc04f8027244a08ac0099045061e04ec15d4013800219cc04f8027244a008401588330f4220a44028621045e04ec01982bb0292004c82a826b013641f417c83331efe385485c81770dd60054499821311922d441aa896880270004339809f004e4894010822f02760aec17c80010ce6027c01392250d9618840158829100a0084009807b014e02bc11780330292379c2e5813b02462d442f38655132d004e339809f244a08bc01981491bce172c09d82bb05f2179c2f488eb0caa0e4c52f8f09165639541098013119240040c3910f01c62ef420a824917bd0086000822f000219cc04f91c080131574286805c8003000400480211162178c18793610609008600080090bc603748228a29046a3074111866122ca008c040400180860084004802b1052201431085e3208a0c3c9b08c1d1c2a00040618dac80872aac010c043004200240158829100a18842f19045061e4d8411a8e150002086c15482430eea1e5c34084771be5010e01080090c4200ac414882f0eee20142f1904514be0c3c9b082351ada051c000821b04861dd43cb867880430024015882901ba19743ea8805004224bc6628a5f024a35b45c09165168a033c0878b5a8043002406e8703005620bc38786210bc61a948ad82c1004e3314822830f001e226c1ba8ef9183a0544864820d189e294c58b400f861e4d8418340098012010c060905f005620bc387800f1eee0082007c02b10661e84417870f0eee010c06e85a3001201fc21e802707ce417c060817500ae4e4c1ad82ab038e008471d847701fa128c3e3806d001e2252010c0430cba037403585a3001201fc0138ec1004205d45ad818f0156005a060c04301ba032400b80c100d6008401380ab928602ac70b8bee8193030400481750bc602f408f40c1808603742d1800900fd0276164932e8087002401081750d961b0c01384c7008603042d1802b105220c44198b0f0ffe1e8453b8a8b1d820ebc0fc8813013a194c72a89b8818329dc021802707ce002482f81751556015c54f88ad1432195403f843d1d8200ac417883312b24aac38787a103e61c346a6802519f20cd405ac477128e000a021c02114d1002601080090086168c06e8a690012010c2d180dd137a002402185a30bc60624013802b10661e8441887ff01ba1a440ba8a77013b15a41f385a30d9607c4456812b14320d6c1aa8ec1058a0b4419b8a9712ae4a4c0828160801324a406e8021098e00242f181a302ea02d406e85e30d86027205ac5811c6204dc05a40099252037401088b114d224a406e8a770bc605d449480dd017610f433080210012005c4a1802720f22fba004c8ad005620cc3d088310ffe1884348855d12b2146c8329013246207d42d783370b0e002204ecce902da204a03fc04300fe00ac41987a1105e1c3c3bb882920be027457081f715b5027682f809d168a07dc5ad409d804e0f9c04e8a8b059e3ddc71d867f17b611dc07e84a30556071c3e3806d001e221204ec02102ea07dc87e8a9700ae112203fc02100e3009c8a581148087010c035c175004e01ac760853100e24f240158829100a188436185ed072642ac065801680e3009c0358ec10bc601c432d80f880e31b0c0ba8621005620ac414880500d6009c76085ed033627da035c02b10522014310806b00fe02744d480711b52423c4e7409d80fe05d44de802b10661e84417877710521e0440286210cba26946d48f3d1ada3ccc16592c722e21b8c2f3844904fa094c01d80f5013a173c1518727048501fe01588330f4220a4310802100fe03040cc80c914360e1a064c56d1485030603580c10ada2a5a060c021098e00ac41481750bc61b0c409909719d101fe570856d14ee01c6015882900423ae455a406b80d600843e9802b105205d4502911f137901ae00b802b105220140ba85e300d6047c8668fc880d7005c2b180210fa600ac41487e9105605d42f1838701e602c45348ce915562a5c0b48f29084a40b2010c07101ba01ac1d7807f004226cc2b780bd1505008603880dd00d60ebc374802b105605d43618021002e02f4060407f875e159c2ae8569002e01fc010c021025e04d4648407f817a26b2035c071005620cc3d088310ffe18842f180dd02ea051432d8655019203fc03589b914e6082c45492310a363af4832901308ea0754004c00901bd01ae0ba807101ba051407f806b002e196c03f8a8a80d700ac41987a110621ffc3a38621062a29dc035895881ff178c03880ba819301c42f180bb00e203744ac8145032a005c038802b10661e8441887ff0e8e188406e831502ea29dc035c51b20ca404c91881f501fe0a74064816303aa161c035419580e218840ba85e312be3e8c6af8a6d1d1a25320a2c62102ea35c2038c0710afa211482f81950dd201c40158829100a05141e7866525d23aec9148116828b01c4703857d108a0654374802b105220147d780170abe15840a2419580e2)) (q (ReplayFast.packedGroup 6 0x2eec0c388c71bbe219401e4069800e008c03286610dfe1a9c115822f00d222d2011c0070462008c0398039000225044be93ca80e7008c02b8007045608c4330802700ca004c000905504d644bc88b8d0f05fe26c435f821312823dfc28383db0151008e003822b045e008c97480a48047000402b80070462480c115822f005620c43ff882b0c42009c3618ab1077220fc01182f90426250401c816f16d216bc2d885850ab234344df8f1111e2052488784151aca2d4422289748047001c0118917027d008e03292eb1bc245f2003c00700ae008c05080928047008c330830f20ce15cc05090c88047198402b8023208a02845148c1d046a17840404023800e015c01192e9220a024a011c00700ae22743308027134e02c44538073004643dc0738687087638146744073805e057c51440238102174c67440078cc2015c01588290faa009c00080a11452211401189130ab6005c1a180ed0102271c35f8fc3009e02c453e894d033a295c0034069860e45f40f2834c80af015c3fb8057004e3b0421e862107ce004c03983b700022d5c507899300d202ea039c0271d8210f431083e7002600041188b57141e264c0348b6880af000402b823100ca009c7608665087a00ac414862107ce004c5ab8b7b141e2ddc4c980590d921b440348197002e2da4768918280af009c7608665005620ac310800100e63e641778057019237345d080c28193199404f910480e7199404f80271d8200ac41583af00e6005c36f9105018700043618b7b154a32545074073804e3b041d7862100ca00042ba884916ae03945bd8aa500e63a6432c83930d9903061ed818a800f478c0008a85000e26d205ac84d140614c484c40ab8176000459e8aa51da62dea036c00106be00ac41987a110521b0c0bf8813077201b455240938002062459e407f8bb202bc088407b80b22dea03cc6c1210e0d74911835d04d64792032c5d900ca024c03c822b218901e62ec918925d6005c03f80011f66019403c86650c4201fc0008b6916ae2a942af8f99219a2bc45388b7b065a01645194079802e00ac41487d500fe00045ab8ff7024a168c332802b10661e8403f801300021b2c0138cc5211a39545788b7b2236242c50740658bb2462403f8013000201e403d8027211a01945ab8b3d154a30ec5bd406580fe019203dc5d925d601ea03cc5d925d601e403dd153021a431203cc5d923124bac000807f1692009c866835f016201e454d913b138d01e603f85d923124bac0008027219a2d241af80b11e220f7c055852b248a2764840930d016a10ec1018117031617142e1807b00f240cc3509210816b0f7c06a8fb5031502ae2ec868d048e184203fc233228a337a03bc30f00cd01ce0a08a0e80df01dc01340698a1a1b4c41887ff0e8e20a43ea8569000239140f78f73024e4d4457781650ede133423a806903a612c41cf85910fe21e92036c0011f464e641998f3d15e101960008b6880bb0ba46b540438002264a020c00116d2009600081f51e662a92010c585186e005a009c00101422952000c01300720002009c621005620a4402804102e20084000866700ba0094020802b10521fa4310801323ee2ae4021907d02ce1b8c7eb89f717b204f4920801680bb0094020802b105218840098a9b03ee2ae2012c041005620a43ea88050c42009402e8065042901760098021004a01044bd801323ee0004333809f005620a43ea88050c42145466290450456049485c81731ea60172012c6e10082008401588330f4220bc387882900261b0c8fb8043064e204c965856b19da238c04e897b0a2a07cc0138a3d07ce00940fd8f25016a4942021c0410c42004c56d832512d501060098b29002600840208043000204a401588290fd220143108667153641f45ec8167027a47ec00b84251be2179a021c021002604a40158829100a1884000804300da08bc11585e70b9622d2036c00100da08ac117866703be47aa036d18d15c1010e01588290042004c09488050c4242e40208001005620a401090fd161e2d4c9588013000208bc889802b105220143108001045605cc6f340418042004c094802b10522014415862100021b0c37185e70b9608bc11580410792204c00b856f10ea38f2020c013000208bc0208021025218840158829100a179c2e589c3221a3312020c6210042004c094802b105220142f385cb000208bc1158c21225d00860158829100a20ac31080010d8600843718041008601b432d90b9111601bc1d789ff107d01be015882b0d86215c00b8dc11386042c04d406d8086004c594404380820004310802b10522014010801302e2009c1f3869100562b6c47189f700862cd442b90cd002e481c368897a80870cbc41987a110621ffc28681f126324a4c1aa835b08ea075406f4041804e0f9c000822b045e18840158829100a008434888330f4220c43ff8013008205c456d88e3147a25ec28a885d075e2cd46a590650b0a11d429980170fca16248e690b90dd601cc91882c500dd0106310802b10522014010800115c2010437583272172010a02ece3d002d010e55f87b716b10106310802b10521b8c009800116522c3c42e8b5280431ecc0004013804e004c01091951d32005c0008c250fee3b0401588330f4220a43ea85e3244a42340208043085e08ac03582e114f20174124814b15c2) (ReplayFast.packedGroup 6 0x28c14a405d81ce09ac17b802704564ba4117832301fe05dc01980fd0cda3dfc02e909f07aa1e3c0718db5020206ac17c86a3010504061358231045e0c8c07f81770cda3dfc07292e9045600cc07382fb05fe3c448ce886d00ad03fe135822f04620c8c8e3806d01ce03f4336802701fe434c0c2915d05f63e1c17e81011d2221f41ed841c82030394877829502022b3207fc22b045e0c8c97485f281cf09ac33680e7052a029c8e392e90f261aa2005c8070015039e14680e681fb1ecc07e81db05c2219a07ec0fd0f664bf407e81db0f66085c081904e81fb1bfc33690e10b6a16f417186aa81f305e400b40b7816e039207ac8d301c90006000815481e700040a640eb80022df2073c00101d5018e0008062817f000405f400b8002002a023c001008d03960008998815b000405640e380022e0a070c001195d037e000896081bb00044e440d380022a42067c001150d03260008b42818b000416f40c38002208a060c001054102ee0008192816b00047cb40b18002406a055c001126d02a60008930814b0004575409b80022bd2049c001151102060008ad880f7000459940738002268a038c00113e901be00089ba80db0004530406980022a52032c001155101860008a7480b7000457c405980022e1202bc001168d010e0008ac8808300045b8403d80022d7201ac001157900ae0008a128053000451d40258002285a011c001143d004e0008a40801f00044fe400980022ab2003c4b5002d000601282310056001c0128065002600045bb8fd91052008c5ab800f0012054a007c001167a00ac0118b570a1a168c1d7801300ca2ddc7ec88290faa246c003800f024a04cc09684cd11a212b4360400f8002264c015802316ae14342d183af002601945bb8fd910621ffc41487d50d92003c56283b9000e00946628af1064e41948a08d4b045e08ac2228585005100ae013800f000e00045b4802b1d8201c2015c001000e01945bb802b001e2b14009802516d24ac4578822f10661e8442e8b7b03f607ac19386c9077201645389141227208ac6508aae805314cc06940118cce1784835826901c20042012c00f000e1b2c0148661004a45142e980c51892042411c8fd10c960bb42bb88470aa5009600380290cc24a6c0128583181600ac41987a1002600045788041132500960008035001e42041dc80290cc2008c01588330f4220a400380130d864a6c1d788130bfa253401e865f004a29ba01ec0130002010456b40358052003c0038701208a34140834029804618840038001014200d401e9045198a0c3c80f8029255e054485e8a66805318840008028807b028401a8023001e001c0098001210244e40364035804e199400386cb004602842c180351caa00042a282ef0c4214ac5388dd2806b18840009049208a0c3c014c97d00a237da011c05b000d003e050800700ca2a6c974800f0afa211401a802317b209ac051907d240a413c0bb80288047001c007857d108a00ac41787771536188401380130002008a01ac007001e15f4422802b105e1ddc54d8621004e004c00086670047151417780431b720be412b8ccf02ba14ac6e9400f9536188401380070026000400786670cca19842a282ef1b720be410c80aa801f00040328007004e00ac41487e9007a008c1398a9b0c420c540c68013006a003c03086c100d23a6c9d0823900ae0bfc2a282ef02d633d2034d11d25d20c3427784fb19e2011420f4061800201940038027005620a43f4803d2126008a007c02b10661e840008a9b000e4ba400d802f24220ccc0074035800201940038027005620a43f4803d1db600d202bd11d04720114177815a806b009c00392e90bbe0004032802b10521fa401e802304e600cc01a86430c8e447454d862107ce004c0258cf1047201142a282ef175a372c6ec8dc3088611f43d4402395360c741998022807b4ba454d8bd904d6028c83e8017240a471c827816702ee00a453c8685210e233c32686bf076a10941b94029a3864d7c758814f20f62f82011c02b10661e84000800f82362bc2003c0a1000e00ac41987a10026003c01180290002460a014c00116f6283c578890b16d1008e0078007000200ac41486210d86008c014803d05de15144ec8ba1102500f6032803d01361b24974800700ae00ac417880f0c42009c333822f00de4154135907d0692470c35f85cb029e3c448c9811d00d100a601e92e9000e015c014835e807b008c00780070002015c01588290d862ac41dc88130ca60d7c04f802980de000403d4023801e001c02b8621004e0004426887919ba02d40378a1505f2396a007c00100ae00ac41580270d862a6c82283b90046194c37a8667138e08d441f802924062134501800f0a622c6c1a38345033d008e0008a9b077241140038057005620ac361809f00460d7c76d8a29138e3074468883f01023b4490140239536000402b802b105203ec01e90b5109a008a01ec001005620a4901802380021b0c507894b1589001e015882900021b0c33080070462008c54d80fb20ce283c0308ac48047015c003822f04621984015882f101e188401380650046215c8c5803d25d2026c82a826b225e445c46886c905fe1afc2e58f8700d33dfc29580c10a0617fc5f0403d800e008c8c58857004e08ac11782310c420194000806905f214ac45a86bf0bbe))) (q (q (ReplayFast.packedGroup 6 0x176430980f701c9006e026801b00520bea019d07d04d648148e38667013e234411e91c300ea4f6a014d07d0cce027c08c8da7009200cc46880ef00f1006e83e826b240a199c04f804d0052006c017811b006a02cc06a808e806b199c04f802920fa048482a82ff04d6029c84f8139085e19342468506805309ac026802901de1664551402980f2012c4684025826204ac231400f801e0164007802501760bbc01a86c7007204ec014403981c601b430e8ba0806b00b401e4029817603f406788130f3200ac07a805a804b00942e8922b104a042c01a8663046609cc3384025801e03140168fe301d6176441286c102161b7c01a8259153603f406780bb005200e4012806f016e018201cc0fd019e392a014ca5f00ca493404d400f801e004e8468026801f003c2e992e9175d003e016800f002603ac07180090052302c09886df007100a607580e300da016c0568d688027038c07580fd23c6004c51492c9007e00a4015800900ae037c1de403f80e6038a014c0b101d617347f182d480270384075400f81c6198407e802d01421fdc079884501da03ac7f1810d0b9a1b7c0078137019e28a484992c912aa01144998338801f1b7c07e800f1082210c40487db0052004c1128068805317342f384af0c320724014400f8b9a00fc30c800f095e055c049833100e1003e007833100d101ce3738038807f00941988072807303f40368009010a00aa01ad1c726d60c8a016c0b9007212cc07840238d8e036a00cc1110b0200f425786c700b615f4020858300ae006436f855b00da008c075802d046200248f380e4805b197c1188008804700f426a8b7880331bd40038043064e016a005c0e300160064036400b81c600b4005857b00ad002e021802300da037407180c10ab6089401580570082016c004857f007a03fc9d6800b0eb100b603686190cb603742e680c10ab62552011c0dd0182043c01e813100ae038c07088b6803318642e681110b0615f42c0805700322b0c04a80348033015c060803d236a016a000c0070cc60002003c007002f01340458000800f006418f833323be005c003803d0abe1b1c36f808d0199006600b8007007a157c36386df009a4ba400080cd02ee0064018801f004e2acc54d80bb00b60cb452c8a5f249a00fc064401d8abe1b1c36f80db20ee392a00cc17725d228ac00040078172000600c80170dbe000403d800715360334075865d0d8a016c196924d00d9006602686f501a2013400086610dea00b400f8019003a01ec0038a9b019a03ac32e86c5009641cc0ec80bb03d602f405d832d01a60294040809b00460e6c24e8629020102f636f86ef0f420d6c02d408d80b243a402d402d80f60134974808d002e00b411a408d809a000437a80d10dbe2a6c33080bb00f6001c06680eb0cba1b1460e831d0666396402d407d865a016a016c02d0062178406c407b809a01f404680e300f608d2046c001153630e4382804d0a0101f654d800118721994046870480f70004332807b007a005c36f8a9b18721c1497480cd01d61974362801d005a00c47498273171248440b3842502fa036c3f5832d100e35b4011407b9536000497484b320c2232c92d802d1015001e1d7804d00f606d40034001a47201f4332805701ae158436f806d019a03ac362804d0002016a03ec0e900ae4a6c02c80cd255e016c167832d002e1b7c07586c5017a01f401e40e9802e158494d8059019a4abc02d82cf065a1b7c07586c514b1036e2af8e5281b300cc1398e090c9e122470d40d78afa0134068c117055a0c8a047ce1b1fcd001e08b8007145e160408b808f1d26410491740cd809a002204ac14301c9005e08b811101a2025406680d701b2036c9868017255e32e2068c11101a203a4749808f022a044c18f832300660adc522411582221b0435f83c3025d03a608f8129002d034608880e901a204a400b812f091e418a074c27106450346088808f1d2603440dc88fd00660c8c089812f0c8e3faa068c11101a2005c0ee8eec81a30454088808f1d2603a406888c1183600cc7f68113282903a607481db063d04561008206811f0454091812e809b013442e92b10afa4c3483e817720aa0d24047904f177e442c468813d00f1013683e909d009a045c13585d90cce421c327838d1c35013602e823101d604fc02b865b01c6010405580590282184c0268f9b103d0136135923b0cce1a6c0c1867505820134467413f84d6199c2c18c39027e45d4382836120a9050602c849d0081005e08b8111002d04fe89886f900b904f605785830ce62594117822b00660f84013413b8012196402c413797fa017c0ac803d00be056491c80e5024e00aa03dc55d0ac201ea09ac10b0d81005e2aa8016825f155c00b412b886a005a094c437002d048e21c8016823f165400b411d8b26005a08dc181002d045e0bd8016822b130400b41138986005a088c577002d043e2b98016821b15c400b410b8976005a083c13b137d0276193809c820b196c08741038cb6083a051c701042100162388004811f023c05141018caa45a207fc12701c903f608180ff01fa31040804103805615bc02b4101802e158c01540ff805615b401e40fd808215a4015405d80ba4152073c05f0159017601c805c810708c4075865b00ad0176135822b25d208bc19180ff02ee00cc33684bd00ba) (ReplayFast.packedGroup 5 0x34007800100be1ecc662904526c23a841858e7b00a213ec05191d2801f000401b805e801b0c3c000400386d2031a000c01300b200f4000802b0006016a003c16901b5000e0008013001e002c0608fd70f3201b416980f48003005c003805b0016004c01e805700060024167807d0ad61b1c05580190002030402190e901123dec42187a10f0a20243ed8bdb03d6206c1428317012e06fc0928133025a041446880eb003a04d2001c05b0052010c060832701121e8404e8f7b0e1e15ac36380a900da02d400a8f2519f240ec34e847700061e5c1188681116e03aa003c0070cca002c00980170022006404f80271caa2ce483c801b004e199483c93db001a2d5434682031c8218ec1ef81c28023009c3328e5520f22ce404f80191f12008c01280af00222fdc7c785bb020d009607180eb0b9a184c05d916b13b9008e7fd8026803701fc6ef401780260162003c665000d005631480328027005c0148043002e005442e80150026005c11880eb0052030402d803d017e135402b832713b50056009801704623f8c075802901ba030400580fd10861f6c01e802b095e05a407f8023111a011c0e08d39084a07ac1c980df0a1208ea009c017046203ac01e8013002e014c01480270036037419380350032486c00a80808037004c363801700a60ebc01480c100162104404866d00ae04ac0128efb0726006c0714035805203741938c250101004e00b8033002e00a4060800b0736016c1938f7b1012006c00980e2803701540364017806a1fdc1d7805b006a00e40058009007a01b436382cb002e3bec95d812b04b21c7a00bc06d00120ebc02d80350072038c00d80eb044a35a406080170159006e01e86c700120ebc335800b18923fec01f802b0a161e640c880cb003500fe6248ffb00da039c7994039819e005c0614035806a033c03680090056028402b809900b60b2c01e800b01d6037c59892650f0a1adc0444035802e030c02b803d0ad600d407580df007a002c00c836f108a135201ac0ab0cd200e2005c0350016197c00440398716042401f815f003200e2005c00b00ad00fe2e980070472289c6ee93330912175a01cc0f906c900d60058082806708c4075400b8016009a00dc3930049002e00d800b00661ecc3808c39061e4322019c01b001603ec062400b80660164005801b01d61974004400b803603ac84686530052002c735913f002a118c3b8806b05c23caa00dc035076e009a007c01b001d00d602c80338caa03ac1188691027500a602e801b809a41f400d8119009e00ca00dc01b209e09ac9028cd120aa0ccc83e91c70cce08c402682fb177e3ac47f380750d82)) (q (ReplayFast.packedGroup 3 0x10a003c001075e459401e856b00ad000e03680030002017c0068cc5208a08c4115812501d618a401e80ab00ae040c35d84af204a1424083811d09a900162b58841107e20243eb82148007000c363803c8007000c000800b00c6010c015803d01820cac0028007000245940208063008600ac19580c10016039426a81ef00424d52002c00100c6010c001802b0656030401e80fd04ee002c7ca804112961bbc41f87450ff61d7c3eb800f01ca13540f781270cfa4d445778165034212c401d8004801f00f4000806300863a8c07240038ce6000489880af0006003c1b68031005e007c573400f81220dac924400d80b2) (q (ReplayFast.packedGroup 2 0x4940038675001e03ac60e82352176088c0608043065243440028056801f0004822830f00be019c11685d31169001e000830f00be000c0068691002248640038067045a2a6c72f92e72665001e001800d0002411401e86c700da00240038c1d21760304007401180020c3c036800d000642dc004400f810e) (ReplayFast.packedGroup 1 0x1062200049358026800300b4000800d00da000c30e862901c603ac03b805e800700f43638003001200040058cc5208a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31325 : (runProg 6 (evenMask 217) (s31325,get4 s31325 0) p31325).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h63 h64 h76 h82 h84 h90 h91 h94 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31325 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z787,Z5029,Z787,Z787⟩,⟨Z1831,(R Z6840 u28 28),Z1831,Z1831⟩,⟨Z2651,(R Z7780 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4135 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1100,Z5258,Z1100,Z1100⟩,⟨(R u7 Z1996 7),Z6978,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨(R u71 Z361 71),(R (R Z4648 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),Z5658,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u107 Z2238 107) u123 123),(R Z7267 u104 104),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,(R u126 Z3305 126)⟩,⟨⟨Z644,(R (R (R Z4867 u63 63) u76 76) u127 127),Z644,Z644⟩,⟨(R u65 Z1692 65),(R (R Z5867 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2393 126),(R Z7586 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3828,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z6867 u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2675,Z7831,Z2675,Z2675⟩⟩,⟨⟨Z286,Z4215,Z286,Z286⟩,⟨(R u7 Z1141 7),Z5300,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2048,(R Z7020 u116 116),Z2048,Z2048⟩,Z2908⟩,⟨⟨(R u65 Z431 65),Z4702,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5711,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2266 u43 43),(R Z7338 u104 104),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3373⟩,⟨⟨Z678,(R Z4918 u84 84),Z678,Z678⟩,⟨Z1739,(R Z6527 u116 116),Z1739,Z1739⟩,⟨(R Z2451 u127 127),(R Z7616 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z942 u27 27),(R Z5155 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1928,(R Z6891 u28 28),Z1928,Z1928⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z309 7),Z4470,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R (R Z5565 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2126 121),Z7069,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z515 u43 43),(R Z4745 u76 76),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1581,(R (R Z5746 u63 63) u127 127),Z1581,Z1581⟩,⟨Z2323,(R Z7391 u104 104),Z2323,Z2323⟩,Z3428⟩,⟨⟨Z705,Z4967,Z705,Z705⟩,⟨Z1760,Z6737,Z1760,Z1760⟩,⟨(R Z2501 u104 104),Z7705,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4024 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5192 u63 63) u84 84) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,Z6920,Z1969,Z1969⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u71 Z329 71),Z4542,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,(R (R Z5616 u63 63) u127 127),Z1212,Z1212⟩,⟨(R Z2183 u122 122),(R Z7163 u104 104),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R Z569 u28 28),(R Z4826 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1641,(R (R Z5827 u63 63) u127 127),Z1641,Z1641⟩,⟨(R u62 Z2356 62),Z7461,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3469⟩,⟨⟨(R u71 Z745 71),Z4991,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1805 107),Z6782,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7743 u28 28) u104 104),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3780,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z799,Z5036,Z799,Z799⟩,⟨Z1835,Z6849,Z1835,Z1835⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7808 u104 104),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4168 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1105,Z5266,Z1105,Z1105⟩,⟨(R u71 Z2019 71),Z6989,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2857⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R Z5671 u63 63) u127 127),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R (R u91 (R Z1390 u89 89) 91) u123 123)⟩,⟨Z2242,Z7275,Z2242,Z2242⟩,Z3326⟩,⟨⟨Z650,(R Z4884 u76 76),Z650,Z650⟩,⟨(R u65 Z1700 65),Z6031,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2405,(R Z7591 u28 28),Z2405,Z2405⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3859,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z5132 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1894 u53 53),(R Z6875 u104 104),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2679,(R Z7845 u104 104),Z2679,Z2679⟩⟩,⟨⟨Z290,Z4241,Z290,Z290⟩,⟨(R u7 Z1148 7),Z5310,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z7025 u116 116),Z2055,Z2055⟩,(R (R Z2927 u104 104) u116 116)⟩,⟨⟨(R Z461 u26 26),Z4722,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1509 62),(R (R Z5716 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2271 107),Z7342,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3380⟩,⟨⟨Z683,Z4924,Z683,Z683⟩,⟨Z1744,Z6713,Z1744,Z1744⟩,⟨Z2463,Z7631,Z2463,Z2463⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3895 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z966 u84 84),(R Z5173 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,Z6895,Z1942,Z1942⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u7 Z316 7),Z4490,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1191,(R (R Z5586 u63 63) u127 127),Z1191,Z1191⟩,⟨Z2151,Z7096,Z2151,Z2151⟩,(R u57 Z3020 57)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z4761 u76 76) u84 84),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u91 Z1590 91),Z5762,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2332,(R Z7413 u28 28),Z2332,Z2332⟩,Z3439⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1764,(R Z6746 u116 116),Z1764,Z1764⟩,⟨(R Z2506 u104 104),(R Z7716 u116 116),(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3690⟩⟩,⟨⟨⟨Z155,(R Z4039 u76 76),Z155,Z155⟩,⟨(R u117 Z1056 117),(R (R Z5234 u63 63) u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1974 u104 104),(R Z6927 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u126 Z2809 126)⟩,⟨⟨(R u71 Z333 71),Z4566,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1224,Z5635,Z1224,Z1224⟩,⟨(R Z2188 u122 122),Z7189,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u62 Z3191 62)⟩,⟨⟨Z609,(R Z4835 u76 76),Z609,Z609⟩,⟨Z1651,(R (R Z5842 u63 63) u127 127),Z1651,Z1651⟩,⟨(R u62 Z2364 62),Z7470,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3475⟩,⟨⟨(R u71 Z751 71),Z5000,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,Z6790,Z1819,Z1819⟩,⟨(R Z2584 u18 18),(R (R Z7752 u28 28) u116 116),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R (R Z5050 u63 63) u127 127),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1846,Z6857,Z1846,Z1846⟩,⟨(R Z2665 u123 123),(R Z7815 u116 116),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4180 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1118,Z5271,Z1118,Z1118⟩,⟨Z2032,(R (R Z6996 u28 28) u104 104),Z2032,Z2032⟩,Z2878⟩,⟨⟨(R u1 Z389 1),Z4682,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 (R u90 Z1424 90) 91),Z5695,(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨Z2256,(R Z7288 u116 116),Z2256,Z2256⟩,Z3337⟩,⟨⟨Z654,(R Z4891 u76 76),Z654,Z654⟩,⟨Z1706,Z6079,Z1706,Z1706⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z7595 u28 28) u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1902,(R Z6881 u116 116),Z1902,Z1902⟩,⟨Z2683,(R Z7849 u116 116),Z2683,Z2683⟩⟩,⟨⟨Z294,(R (R Z4252 u63 63) u127 127),Z294,Z294⟩,⟨(R u71 Z1163 71),Z5515,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),(R Z7030 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u90 Z476 90),(R (R Z4729 u63 63) u127 127),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),Z5732,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2279,(R Z7356 u28 28),Z2279,Z2279⟩,Z3386⟩,⟨⟨Z691,Z4929,Z691,Z691⟩,⟨Z1751,Z6723,Z1751,Z1751⟩,⟨(R Z2480 u64 64),(R (R Z7680 u104 104) u116 116),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3983 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z989,(R Z5180 u84 84),Z989,Z989⟩,⟨Z1949,(R Z6899 u116 116),Z1949,Z1949⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u71 Z320 71),Z4506,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1199,Z5596,Z1199,Z1199⟩,⟨Z2162,(R Z7130 u28 28),Z2162,Z2162⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z550,(R Z4777 u76 76),Z550,Z550⟩,⟨Z1614,Z5769,Z1614,Z1614⟩,⟨(R Z2342 u125 125),(R Z7434 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩,⟨⟨(R u7 Z722 7),Z4981,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),Z6757,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 Z2535 121),(R (R Z7725 u104 104) u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩⟩,⟨⟨⟨Z162,Z4055,Z162,Z162⟩,⟨(R u117 Z1064 117),Z5242,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u7 Z1981 7),(R Z6944 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z2816 126)⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R (R Z5642 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u107 Z2220 107),(R Z7200 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,(R u126 Z3201 126)⟩,⟨⟨Z626,(R (R (R Z4848 u63 63) u76 76) u127 127),Z626,Z626⟩,⟨(R Z1655 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2377 126),(R Z7482 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3503⟩,⟨⟨Z774,Z5005,Z774,Z774⟩,⟨Z1823,Z6811,Z1823,Z1823⟩,⟨(R u82 Z2605 82),(R (R Z7760 u28 28) u104 104),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R (R Z5072 u63 63) u84 84) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1865 u104 104) u116 116),Z6863,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2670,(R Z7824 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z267,(R (R (R Z4187 u63 63) u84 84) u127 127),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z7010,Z2041,Z2041⟩,Z2897⟩,⟨⟨(R u65 Z418 65),(R (R Z4691 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1472,(R (R Z5701 u63 63) u127 127),Z1472,Z1472⟩,⟨Z2260,(R Z7322 u28 28),Z2260,Z2260⟩,Z3355⟩,⟨⟨Z667,(R (R (R Z4903 u63 63) u76 76) u127 127),Z667,Z667⟩,⟨Z1726,Z6307,Z1726,Z1726⟩,⟨(R u107 Z2432 107),(R Z7607 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,(R Z5145 u84 84),Z924,Z924⟩,⟨(R u117 Z1914 117),Z6886,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2689⟩,⟨⟨Z298,Z4424,Z298,Z298⟩,⟨(R u71 Z1171 71),(R (R Z5541 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z7040,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u90 Z486 90),(R Z4737 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1574 u27 27),Z5740,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2295,(R Z7381 u116 116),Z2295,Z2295⟩,Z3422⟩,⟨⟨(R Z701 u94 94),Z4934,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1755,(R Z6729 u116 116),Z1755,Z1755⟩,⟨Z2487,(R (R Z7695 u28 28) u116 116),Z2487,Z2487⟩,Z3663⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5185 u84 84),Z1023,Z1023⟩,⟨Z1957,Z6909,Z1957,Z1957⟩,(R u62 Z2787 62)⟩,⟨⟨(R u71 Z325 71),Z4524,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1205,Z5606,Z1205,Z1205⟩,⟨Z2171,(R Z7150 u116 116),Z2171,Z2171⟩,(R (R (R Z3119 u116 116) u122 122) u123 123)⟩,⟨⟨Z557,(R (R (R Z4783 u63 63) u76 76) u127 127),Z557,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5782 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),Z7443,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3454⟩,⟨⟨(R u71 Z736 71),Z4986,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1794,Z6763,Z1794,Z1794⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7732 u116 116),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3712⟩⟩,⟨⟨⟨Z180,Z4100,Z180,Z180⟩,⟨Z1079,Z5247,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6965,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2847 u53 53) u63 63)⟩,⟨⟨(R u7 Z341 7),Z4628,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z5652 u63 63) u127 127),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u107 Z2228 107),(R (R Z7252 u28 28) u104 104),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3301 126)⟩,⟨⟨Z632,(R Z4857 u76 76),Z632,Z632⟩,⟨(R u1 Z1663 1),Z5860,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2386 126),(R Z7568 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3515⟩,⟨⟨Z779,Z5015,Z779,Z779⟩,⟨Z1827,(R Z6829 u28 28),Z1827,Z1827⟩,⟨Z2620,(R (R Z7766 u28 28) u116 116),Z2620,Z2620⟩,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z788,Z5030,Z788,Z788⟩,⟨Z1832,(R Z6841 u28 28),Z1832,Z1832⟩,⟨Z2652,(R Z7792 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4142 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1101 u18 18),Z5261,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u7 Z1997 7),Z6979,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z362 71),Z4652,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1384 91),Z5661,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u107 Z2239 107) u123 123),(R Z7270 u116 116),(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,(R u126 Z3306 126)⟩,⟨⟨Z646,(R Z4876 u76 76),Z646,Z646⟩,⟨(R u65 Z1694 65),(R (R Z5868 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2394 126),(R Z7588 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3829,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5127 u84 84),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6869 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2676,(R (R Z7835 u104 104) u116 116),Z2676,Z2676⟩⟩,⟨⟨Z287,Z4223,Z287,Z287⟩,⟨(R u7 Z1143 7),Z5301,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z7022 u104 104),Z2052,Z2052⟩,Z2913⟩,⟨⟨(R Z436 u89 89),Z4704,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5712,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R Z2267 u43 43),Z7339,(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3375⟩,⟨⟨Z679,(R Z4919 u84 84),Z679,Z679⟩,⟨Z1740,(R Z6611 u104 104),Z1740,Z1740⟩,⟨Z2454,(R (R Z7625 u104 104) u116 116),Z2454,Z2454⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z943 u27 27),(R (R (R Z5156 u63 63) u84 84) u127 127),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z310 7),Z4474,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1183,(R (R Z5571 u63 63) u127 127),Z1183,Z1183⟩,⟨(R u121 Z2128 121),Z7071,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z4748 u76 76),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1582,Z5750,Z1582,Z1582⟩,⟨Z2325,(R Z7393 u116 116),Z2325,Z2325⟩,Z3430⟩,⟨⟨(R u7 Z707 7),Z4969,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1761,Z6741,Z1761,Z1761⟩,⟨(R Z2502 u104 104),(R Z7710 u116 116),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4026 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,Z5222,Z1051,Z1051⟩,⟨(R Z1971 u104 104),(R Z6922 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u71 Z330 71),(R (R Z4549 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1217,Z5625,Z1217,Z1217⟩,⟨(R Z2185 u122 122),(R (R Z7165 u104 104) u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z571 u28 28),(R Z4828 u76 76),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1642,(R (R Z5831 u63 63) u127 127),Z1642,Z1642⟩,⟨(R u62 Z2358 62),(R Z7463 u104 104),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3470⟩,⟨⟨(R u71 Z746 71),Z4992,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u107 Z1808 107),Z6786,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2560,(R (R Z7746 u28 28) u116 116),Z2560,Z2560⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3782,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,Z5039,Z800,Z800⟩,⟨Z1836,(R Z6851 u104 104),Z1836,Z1836⟩,⟨(R (R Z2661 u116 116) u123 123),(R (R Z7810 u104 104) u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5267 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2021 71),(R Z6990 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u117 Z2863 117)⟩,⟨⟨(R u71 Z368 71),(R (R Z4670 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R Z5686 u63 63) u127 127),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R (R u91 (R Z1391 u89 89) 91) u123 123)⟩,⟨Z2253,(R Z7276 u116 116),Z2253,Z2253⟩,Z3328⟩,⟨⟨Z651,(R Z4886 u76 76),Z651,Z651⟩,⟨(R u65 Z1701 65),Z6055,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2423 u43 43),(R (R Z7592 u28 28) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3860,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5133 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨(R Z1897 u53 53),(R (R Z6876 u104 104) u116 116),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2680,(R (R Z7846 u104 104) u116 116),Z2680,Z2680⟩⟩,⟨⟨Z291,Z4243,Z291,Z291⟩,⟨(R u7 Z1149 7),(R (R Z5311 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,Z7026,Z2056,Z2056⟩,(R Z2928 u104 104)⟩,⟨⟨Z462,(R (R Z4726 u63 63) u127 127),Z462,Z462⟩,⟨(R u62 Z1510 62),Z5725,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2273 107),(R Z7348 u104 104),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3382⟩,⟨⟨Z685,Z4925,Z685,Z685⟩,⟨Z1746,Z6715,Z1746,Z1746⟩,⟨Z2472,Z7636,Z2472,Z2472⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z3974 u76 76),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z976,(R Z5175 u84 84),Z976,Z976⟩,⟨Z1943,(R Z6896 u104 104),Z1943,Z1943⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u7 Z317 7),Z4494,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,Z5588,Z1193,Z1193⟩,⟨Z2157,(R Z7097 u28 28),Z2157,Z2157⟩,Z3071⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R (R Z4765 u76 76) u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u91 Z1591 91),Z5765,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2334,(R Z7418 u104 104),Z2334,Z2334⟩,Z3441⟩,⟨⟨(R u7 Z716 7),(R (R Z4978 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1765,Z6749,Z1765,Z1765⟩,⟨Z2507,(R Z7721 u116 116),Z2507,Z2507⟩,Z3691⟩⟩,⟨⟨⟨Z158,(R Z4042 u76 76),Z158,Z158⟩,⟨(R u117 Z1058 117),Z5235,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1975,Z6929,Z1975,Z1975⟩,(R u126 Z2812 126)⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨Z1228,Z5636,Z1228,Z1228⟩,⟨(R u107 Z2216 107),Z7191,(R u107 Z2216 107),(R u107 Z2216 107)⟩,(R u62 Z3192 62)⟩,⟨⟨Z620,(R (R (R Z4837 u63 63) u76 76) u127 127),Z620,Z620⟩,⟨Z1652,Z5844,Z1652,Z1652⟩,⟨(R u62 Z2365 62),Z7471,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3498⟩,⟨⟨Z758,(R (R Z5001 u63 63) u127 127),Z758,Z758⟩,⟨Z1820,(R Z6791 u116 116),Z1820,Z1820⟩,⟨(R Z2585 u18 18),(R Z7753 u28 28),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3818,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z807 u76 76),(R (R Z5056 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1848,(R Z6858 u104 104),Z1848,Z1848⟩,⟨Z2667,(R Z7817 u116 116),Z2667,Z2667⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4184 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1121 82),Z5274,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2035,(R (R Z6999 u28 28) u116 116),Z2035,Z2035⟩,Z2884⟩,⟨⟨(R u1 Z392 1),Z4684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 Z1433 90),Z5696,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2257,(R Z7290 u116 116),Z2257,Z2257⟩,Z3351⟩,⟨⟨Z657,(R (R (R Z4893 u63 63) u76 76) u127 127),Z657,Z657⟩,⟨Z1712,(R Z6083 u104 104),Z1712,Z1712⟩,⟨(R u107 Z2428 107),(R Z7596 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3864,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5138 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u117 Z1903 117),(R Z6883 u116 116),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2684,(R Z7851 u116 116),Z2684,Z2684⟩⟩,⟨⟨Z295,(R (R Z4419 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1165 71),Z5519,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z7032 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u90 Z483 90),(R (R Z4730 u63 63) u127 127),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1553,Z5736,Z1553,Z1553⟩,⟨Z2280,(R (R Z7360 u28 28) u116 116),Z2280,Z2280⟩,Z3388⟩,⟨⟨Z693,Z4930,Z693,Z693⟩,⟨Z1752,Z6724,Z1752,Z1752⟩,⟨Z2481,(R Z7683 u116 116),Z2481,Z2481⟩,Z3649⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z3999 u76 76),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R (R Z992 u18 18) u28 28),(R Z5181 u84 84),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1950,Z6900,Z1950,Z1950⟩,Z2772⟩,⟨⟨(R u71 Z321 71),(R (R Z4510 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1200,(R (R Z5597 u63 63) u127 127),Z1200,Z1200⟩,⟨Z2164,(R Z7143 u116 116),Z2164,Z2164⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z551,(R Z4778 u76 76),Z551,Z551⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5773 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2344 u125 125),(R Z7439 u104 104),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3449⟩,⟨⟨(R u7 Z723 7),Z4983,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),(R Z6759 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7728 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3707⟩⟩,⟨⟨⟨Z163,Z4074,Z163,Z163⟩,⟨(R u117 Z1067 117),Z5244,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1984 7),Z6945,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z2818 126)⟩,⟨⟨(R u7 Z338 7),(R (R Z4587 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5646 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u107 Z2222 107),(R Z7217 u28 28),(R u107 Z2222 107),(R u107 Z2222 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z628,(R Z4852 u76 76),Z628,Z628⟩,⟨(R Z1656 u94 94),Z5854,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2380 126),(R Z7484 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3505⟩,⟨⟨Z775,Z5006,Z775,Z775⟩,⟨Z1824,(R Z6813 u104 104),Z1824,Z1824⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,(R (R (R Z5114 u63 63) u84 84) u127 127),Z811,Z811⟩,⟨(R Z1866 u104 104),(R Z6864 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2671,(R (R Z7825 u104 104) u116 116),Z2671,Z2671⟩⟩,⟨⟨Z268,(R (R (R Z4188 u63 63) u84 84) u127 127),Z268,Z268⟩,⟨(R u7 Z1135 7),Z5292,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,(R Z7014 u116 116),Z2042,Z2042⟩,(R Z2899 u64 64)⟩,⟨⟨(R u65 Z422 65),(R (R Z4692 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1487,Z5705,Z1487,Z1487⟩,⟨Z2261,(R Z7330 u116 116),Z2261,Z2261⟩,Z3357⟩,⟨⟨Z675,(R Z4909 u84 84),Z675,Z675⟩,⟨Z1729,(R Z6493 u28 28),Z1729,Z1729⟩,⟨(R u107 Z2434 107),(R Z7610 u116 116),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u27 27),(R Z5146 u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1919,Z6888,Z1919,Z1919⟩,(R u117 Z2746 117)⟩,⟨⟨(R u7 Z302 7),Z4459,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1172 71),Z5544,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7042,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z488 u76 76),(R Z4738 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1578 u27 27) u63 63),Z5741,(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2310,(R Z7383 u104 104),Z2310,Z2310⟩,Z3424⟩,⟨⟨(R Z702 u94 94),Z4935,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1756,Z6731,Z1756,Z1756⟩,⟨Z2490,(R Z7696 u28 28),Z2490,Z2490⟩,Z3665⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4012 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1044,Z1044⟩,⟨Z1959,Z6911,Z1959,Z1959⟩,(R u62 Z2789 62)⟩,⟨⟨(R u71 Z326 71),Z4528,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1207,(R (R Z5607 u63 63) u127 127),Z1207,Z1207⟩,⟨Z2173,(R Z7153 u104 104),Z2173,Z2173⟩,(R (R Z3120 u122 122) u123 123)⟩,⟨⟨Z559,(R Z4813 u76 76),Z559,Z559⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5787 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2348,(R (R Z7448 u28 28) u104 104),Z2348,Z2348⟩,Z3455⟩,⟨⟨(R u71 Z739 71),Z4988,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u107 Z1796 107),Z6772,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 Z2547 121),(R (R Z7739 u28 28) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4102,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1097 u18 18),Z5251,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u7 Z1992 7),(R Z6969 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2848 u53 53)⟩,⟨⟨(R u7 Z342 7),(R (R Z4645 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5655,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R u107 Z2230 107),(R (R Z7255 u28 28) u116 116),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z3302 126)⟩,⟨⟨Z635,(R (R (R Z4858 u63 63) u76 76) u127 127),Z635,Z635⟩,⟨(R u1 Z1666 1),(R (R Z5861 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),(R Z7578 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3519⟩,⟨⟨Z780,Z5018,Z780,Z780⟩,⟨Z1828,Z6830,Z1828,Z1828⟩,⟨Z2623,(R (R Z7768 u28 28) u116 116),Z2623,Z2623⟩,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3776,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,Z5033,Z794,Z794⟩,⟨Z1833,(R (R Z6843 u28 28) u104 104),Z1833,Z1833⟩,⟨Z2655,(R Z7798 u104 104),Z2655,Z2655⟩⟩,⟨⟨Z194,(R Z4145 u84 84),Z194,Z194⟩,⟨(R Z1102 u18 18),Z5262,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2016 71),Z6986,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u117 Z2854 117)⟩,⟨⟨(R u71 Z363 71),Z4656,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5662 u63 63) u127 127),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R u107 Z2240 107) u123 123),(R Z7273 u104 104),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,(R Z3315 u127 127)⟩,⟨⟨Z647,(R (R (R Z4882 u63 63) u76 76) u127 127),Z647,Z647⟩,⟨(R u65 Z1695 65),(R (R Z5872 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2401,(R Z7589 u28 28),Z2401,Z2401⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3830,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R Z5128 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,(R Z6872 u116 116),Z1871,Z1871⟩,⟨Z2677,(R Z7838 u116 116),Z2677,Z2677⟩⟩,⟨⟨Z288,Z4227,Z288,Z288⟩,⟨(R u7 Z1145 7),(R (R Z5302 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,Z7023,Z2053,Z2053⟩,(R (R Z2925 u104 104) u116 116)⟩,⟨⟨Z440,(R (R Z4707 u63 63) u127 127),Z440,Z440⟩,⟨(R (R Z1499 u89 89) u125 125),Z5714,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u107 Z2269 107),Z7340,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3376⟩,⟨⟨Z680,(R (R (R Z4920 u63 63) u84 84) u127 127),Z680,Z680⟩,⟨Z1741,(R Z6675 u104 104),Z1741,Z1741⟩,⟨Z2459,(R Z7628 u116 116),Z2459,Z2459⟩,Z3632⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3879,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z958 91),(R Z5165 u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1936,Z6893,Z1936,Z1936⟩,(R u117 Z2761 117)⟩,⟨⟨(R u7 Z314 7),Z4485,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1187,(R (R Z5576 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2136,Z7078,Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R (R Z4750 u63 63) u76 76) u127 127),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R u91 Z1584 91),(R (R Z5751 u63 63) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2326,Z7396,Z2326,Z2326⟩,Z3433⟩,⟨⟨(R u7 Z710 7),Z4972,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1762,(R Z6743 u104 104),Z1762,Z1762⟩,⟨(R Z2504 u104 104),Z7712,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4028 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),Z5229,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1972 u104 104),Z6925,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u126 (R u117 Z2806 117) 126)⟩,⟨⟨(R u71 Z331 71),(R (R Z4551 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1222,(R (R Z5631 u63 63) u127 127),Z1222,Z1222⟩,⟨(R Z2186 u122 122),Z7167,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z572 u28 28),(R Z4831 u76 76),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1649,(R (R Z5836 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u62 Z2360 62),(R Z7466 u116 116),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3471⟩,⟨⟨(R u71 Z748 71),Z4994,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R Z6788 u104 104),Z1814,Z1814⟩,⟨Z2581,(R (R Z7749 u28 28) u104 104),Z2581,Z2581⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3783,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z804,(R (R Z5041 u63 63) u127 127),Z804,Z804⟩,⟨Z1837,(R Z6854 u116 116),Z1837,Z1837⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7811 u104 104),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4177 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u82 Z1114 82),Z5269,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u71 Z2022 71),(R Z6993 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u117 Z2864 117)⟩,⟨⟨(R Z386 u104 104),(R (R Z4671 u63 63) u127 127),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z5692 u63 63) u127 127),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2254,(R Z7278 u104 104),Z2254,Z2254⟩,Z3333⟩,⟨⟨Z652,(R Z4887 u76 76),Z652,Z652⟩,⟨(R u65 Z1703 65),Z6071,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2425 u63 63),(R Z7593 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5135 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1899,(R Z6877 u104 104),Z1899,Z1899⟩,⟨Z2681,(R Z7847 u104 104),Z2681,Z2681⟩⟩,⟨⟨Z292,(R (R Z4249 u63 63) u127 127),Z292,Z292⟩,⟨(R u71 Z1158 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z7028 u104 104),Z2083,Z2083⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨(R u90 Z472 90),(R (R Z4727 u63 63) u127 127),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),Z5726,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2274 107),Z7350,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3384⟩,⟨⟨Z687,Z4926,Z687,Z687⟩,⟨Z1749,Z6718,Z1749,Z1749⟩,⟨(R Z2475 u64 64),(R (R Z7650 u28 28) u116 116),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3978 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z977,(R (R (R Z5177 u63 63) u84 84) u127 127),Z977,Z977⟩,⟨Z1945,Z6897,Z1945,Z1945⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z318 71),Z4496,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1195,Z5591,Z1195,Z1195⟩,⟨Z2159,(R Z7105 u116 116),Z2159,Z2159⟩,(R Z3092 u64 64)⟩,⟨⟨Z547,(R Z4773 u76 76),Z547,Z547⟩,⟨(R Z1603 u127 127),(R (R Z5767 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2336,Z7420,Z2336,Z2336⟩,Z3443⟩,⟨⟨(R u7 Z719 7),Z4979,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1787 u43 43),Z6751,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2509 57),(R Z7723 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3692⟩⟩,⟨⟨⟨Z160,(R (R (R Z4046 u63 63) u76 76) u127 127),Z160,Z160⟩,⟨Z1060,Z5236,Z1060,Z1060⟩,⟨(R Z1976 u104 104),Z6934,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u7 Z335 7),Z4570,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R (R Z5637 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u107 Z2217 107),Z7198,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R u62 Z3193 62)⟩,⟨⟨Z621,(R Z4838 u76 76),Z621,Z621⟩,⟨(R Z1653 u94 94),(R (R Z5846 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u62 Z2367 62),(R Z7472 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3500⟩,⟨⟨Z770,Z5002,Z770,Z770⟩,⟨Z1821,(R Z6808 u28 28),Z1821,Z1821⟩,⟨(R Z2586 u18 18),(R (R Z7754 u28 28) u104 104),(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3821,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R Z5067 u84 84),Z808,Z808⟩,⟨Z1853,Z6859,Z1853,Z1853⟩,⟨Z2668,(R Z7821 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1126 u94 94),Z5275,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2036,(R Z7000 u28 28),Z2036,Z2036⟩,Z2885⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,(R (R Z5697 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2258,Z7295,Z2258,Z2258⟩,Z3352⟩,⟨⟨Z661,(R (R (R Z4897 u63 63) u76 76) u127 127),Z661,Z661⟩,⟨Z1723,Z6111,Z1723,Z1723⟩,⟨Z2429,(R Z7603 u116 116),Z2429,Z2429⟩,Z3611⟩⟩,⟨⟨⟨Z35,Z3866,Z35,Z35⟩,⟨(R (R u82 Z913 82) u84 84),(R Z5141 u84 84),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u117 Z1905 117),Z6884,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2685,(R Z7852 u116 116),Z2685,Z2685⟩⟩,⟨⟨Z296,(R (R Z4420 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1167 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z7035,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z484,(R (R Z4731 u63 63) u127 127),Z484,Z484⟩,⟨Z1555,(R (R Z5737 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2285,Z7370,Z2285,Z2285⟩,Z3390⟩,⟨⟨Z696,Z4931,Z696,Z696⟩,⟨Z1753,Z6725,Z1753,Z1753⟩,⟨Z2484,(R (R Z7692 u28 28) u104 104),Z2484,Z2484⟩,Z3651⟩⟩,⟨⟨⟨Z88,(R Z4002 u76 76),Z88,Z88⟩,⟨(R Z995 u28 28),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1955,Z6901,Z1955,Z1955⟩,(R u62 Z2783 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z4511 u63 63) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1202,Z5598,Z1202,Z1202⟩,⟨Z2167,Z7146,Z2167,Z2167⟩,Z3116⟩,⟨⟨Z553,(R Z4781 u76 76),Z553,Z553⟩,⟨(R (R Z1629 u28 28) u64 64),Z5777,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z7440,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3451⟩,⟨⟨(R u7 Z725 7),Z4984,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1792,Z6760,Z1792,Z1792⟩,⟨(R u121 Z2541 121),Z7729,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩⟩,⟨⟨⟨Z164,Z4084,Z164,Z164⟩,⟨Z1070,Z5245,Z1070,Z1070⟩,⟨(R u7 Z1986 7),Z6960,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2825⟩,⟨⟨(R u7 Z339 7),(R (R Z4588 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),Z5650,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u107 Z2224 107),(R Z7246 u116 116),(R u107 Z2224 107),(R u107 Z2224 107)⟩,(R u126 Z3207 126)⟩,⟨⟨Z629,(R Z4853 u76 76),Z629,Z629⟩,⟨(R Z1658 u94 94),Z5855,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2382 126),(R Z7486 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3506⟩,⟨⟨Z777,Z5010,Z777,Z777⟩,⟨Z1825,(R Z6816 u116 116),Z1825,Z1825⟩,⟨Z2613,(R (R Z7762 u28 28) u104 104),Z2613,Z2613⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5121 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6865,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2673,(R Z7828 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z269,Z4206,Z269,Z269⟩,⟨(R u7 Z1137 7),Z5296,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2044,Z7016,Z2044,Z2044⟩,(R Z2900 u64 64)⟩,⟨⟨(R u65 Z424 65),Z4698,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R Z5706 u63 63) u127 127),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2262,Z7332,Z2262,Z2262⟩,Z3359⟩,⟨⟨Z676,(R Z4913 u84 84),Z676,Z676⟩,⟨Z1734,(R Z6495 u28 28),Z1734,Z1734⟩,⟨(R u107 Z2438 107),(R Z7613 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3875,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z940,(R (R (R Z5147 u63 63) u84 84) u127 127),Z940,Z940⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,(R u117 Z2748 117)⟩,⟨⟨(R u7 Z306 7),(R (R Z4466 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5549,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7049,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨Z493,(R Z4739 u76 76),Z493,Z493⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z5742 u63 63) u127 127),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2318,(R Z7389 u104 104),Z2318,Z2318⟩,Z3425⟩,⟨⟨(R Z703 u94 94),(R (R Z4936 u63 63) u127 127),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1757,Z6733,Z1757,Z1757⟩,⟨Z2493,Z7698,Z2493,Z2493⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5190 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1960,(R Z6912 u104 104),Z1960,Z1960⟩,(R u62 Z2790 62)⟩,⟨⟨(R u71 Z327 71),Z4530,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1208,Z5610,Z1208,Z1208⟩,⟨Z2177,(R Z7156 u116 116),Z2177,Z2177⟩,(R (R (R Z3121 u116 116) u122 122) u123 123)⟩,⟨⟨Z561,(R Z4816 u76 76),Z561,Z561⟩,⟨Z1638,(R (R Z5788 u63 63) u127 127),Z1638,Z1638⟩,⟨(R u62 Z2351 62),(R (R Z7451 u28 28) u116 116),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨(R u71 Z740 71),Z4989,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1797,(R Z6777 u116 116),Z1797,Z1797⟩,⟨(R u121 Z2548 121),(R Z7741 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3715⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4114,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1098 u18 18),Z5252,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u7 Z1993 7),(R Z6972 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨(R u7 Z343 7),(R (R Z4646 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 Z1372 91),Z5656,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u107 Z2233 107),Z7265,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u126 Z3303 126)⟩,⟨⟨Z637,(R Z4862 u76 76),Z637,Z637⟩,⟨(R u1 Z1672 1),(R (R Z5862 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2390 126),Z7579,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3521⟩,⟨⟨Z782,Z5019,Z782,Z782⟩,⟨Z1829,Z6832,Z1829,Z1829⟩,⟨Z2632,Z7769,Z2632,Z2632⟩,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z798,(R (R Z5035 u63 63) u127 127),Z798,Z798⟩,⟨Z1834,(R (R Z6846 u28 28) u116 116),Z1834,Z1834⟩,⟨Z2658,(R Z7801 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4151 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1103 82),Z5265,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2018 71),(R Z6987 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z365 71),Z4662,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z5670,(R (R u91 (R Z1389 u89 89) 91) u123 123),(R (R u91 (R Z1389 u89 89) 91) u123 123)⟩,⟨(R (R u107 Z2241 107) u123 123),Z7274,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3318⟩,⟨⟨Z649,(R Z4883 u76 76),Z649,Z649⟩,⟨(R u65 Z1698 65),Z6029,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2403,(R Z7590 u28 28),Z2403,Z2403⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R Z5131 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,(R Z6874 u104 104),Z1893,Z1893⟩,⟨Z2678,(R (R Z7844 u104 104) u116 116),Z2678,Z2678⟩⟩,⟨⟨Z289,Z4232,Z289,Z289⟩,⟨(R u7 Z1146 7),(R (R Z5306 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,Z7024,Z2054,Z2054⟩,(R Z2926 u116 116)⟩,⟨⟨Z453,(R (R Z4708 u63 63) u127 127),Z453,Z453⟩,⟨(R u62 Z1504 62),Z5715,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2270 107),(R Z7341 u116 116),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3378⟩,⟨⟨Z682,Z4923,Z682,Z682⟩,⟨Z1743,(R (R Z6683 u104 104) u116 116),Z1743,Z1743⟩,⟨Z2461,(R Z7630 u116 116),Z2461,Z2461⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3881,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z961 91),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1937,Z6894,Z1937,Z1937⟩,(R u117 Z2764 117)⟩,⟨⟨(R u7 Z315 7),Z4486,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1189,(R (R Z5580 u63 63) u127 127),Z1189,Z1189⟩,⟨Z2145,(R Z7080 u116 116),Z2145,Z2145⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R Z4754 u76 76) u84 84),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R u91 Z1585 91),(R (R Z5752 u63 63) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2330,Z7412,Z2330,Z2330⟩,Z3437⟩,⟨⟨(R u7 Z713 7),Z4973,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1763,Z6744,Z1763,Z1763⟩,⟨(R Z2505 u104 104),(R Z7713 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R Z4038 u76 76),Z141,Z141⟩,⟨Z1054,Z5233,Z1054,Z1054⟩,⟨(R Z1973 u104 104),Z6926,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u71 Z332 71),Z4562,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1223,Z5632,Z1223,Z1223⟩,⟨(R Z2187 u122 122),(R Z7168 u116 116),(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 Z3183 62)⟩,⟨⟨Z599,(R Z4832 u76 76),Z599,Z599⟩,⟨Z1650,(R (R Z5837 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u62 Z2362 62),(R Z7469 u104 104),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3472⟩,⟨⟨(R u71 Z749 71),Z4995,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6789,Z1818,Z1818⟩,⟨(R Z2582 u18 18),(R Z7750 u28 28),(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),(R (R Z5046 u63 63) u127 127),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1838,Z6856,Z1838,Z1838⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7813 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4179 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u82 Z1115 82),Z5270,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u71 Z2023 71),(R Z6995 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2876 u127 127)⟩,⟨⟨Z387,Z4676,Z387,Z387⟩,⟨(R u91 (R u90 Z1421 90) 91),Z5693,(R u91 (R u90 Z1421 90) 91),(R u91 (R u90 Z1421 90) 91)⟩,⟨Z2255,(R (R Z7285 u104 104) u116 116),Z2255,Z2255⟩,Z3335⟩,⟨⟨Z653,(R (R (R Z4888 u63 63) u76 76) u127 127),Z653,Z653⟩,⟨(R u65 Z1704 65),Z6077,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7594 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3606⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3862,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5136 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u117 Z1900 117),(R Z6879 u116 116),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2682,(R (R Z7848 u104 104) u116 116),Z2682,Z2682⟩⟩,⟨⟨Z293,(R (R Z4251 u63 63) u127 127),Z293,Z293⟩,⟨(R u71 Z1161 71),Z5511,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),(R (R Z7029 u104 104) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z473,(R (R Z4728 u63 63) u127 127),Z473,Z473⟩,⟨(R u62 Z1516 62),(R (R Z5731 u63 63) u127 127),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2276 107),(R Z7351 u116 116),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3385⟩,⟨⟨Z689,Z4927,Z689,Z689⟩,⟨Z1750,Z6720,Z1750,Z1750⟩,⟨(R Z2477 u64 64),(R Z7651 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3645⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z3979 u76 76) u84 84),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z980,(R Z5178 u84 84),Z980,Z980⟩,⟨Z1948,Z6898,Z1948,Z1948⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4502,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,Z5593,Z1197,Z1197⟩,⟨Z2161,(R Z7126 u116 116),Z2161,Z2161⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z548,(R Z4774 u76 76),Z548,Z548⟩,⟨Z1606,Z5768,Z1606,Z1606⟩,⟨Z2339,(R Z7421 u116 116),Z2339,Z2339⟩,Z3445⟩,⟨⟨(R u7 Z720 7),Z4980,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z6753,Z1788,Z1788⟩,⟨(R u57 Z2516 57),(R Z7724 u104 104),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3694⟩⟩,⟨⟨⟨Z161,(R (R (R Z4047 u63 63) u76 76) u127 127),Z161,Z161⟩,⟨(R u117 Z1062 117),Z5241,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1977,Z6940,Z1977,Z1977⟩,(R u126 Z2815 126)⟩,⟨⟨(R u7 Z336 7),Z4572,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),Z5640,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u107 Z2219 107),Z7199,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z625,(R Z4842 u76 76),Z625,Z625⟩,⟨(R Z1654 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u62 Z2368 62),(R (R Z7481 u104 104) u116 116),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3501⟩,⟨⟨Z771,Z5004,Z771,Z771⟩,⟨Z1822,Z6809,Z1822,Z1822⟩,⟨(R u82 Z2596 82),(R (R Z7757 u28 28) u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3822,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z809 u76 76),(R Z5071 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1859,(R Z6861 u116 116),Z1859,Z1859⟩,⟨Z2669,(R Z7823 u104 104),Z2669,Z2669⟩⟩,⟨⟨Z247,(R (R (R Z4186 u63 63) u84 84) u127 127),Z247,Z247⟩,⟨Z1129,(R (R Z5276 u63 63) u127 127),Z1129,Z1129⟩,⟨Z2038,Z7003,Z2038,Z2038⟩,Z2888⟩,⟨⟨(R u65 Z415 65),Z4688,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z5700,Z1461,Z1461⟩,⟨Z2259,(R Z7305 u116 116),Z2259,Z2259⟩,Z3353⟩,⟨⟨Z663,(R (R (R Z4902 u63 63) u76 76) u127 127),Z663,Z663⟩,⟨Z1724,Z6305,Z1724,Z1724⟩,⟨Z2431,Z7605,Z2431,Z2431⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,(R Z5142 u84 84),Z917,Z917⟩,⟨(R u117 Z1911 117),Z6885,(R u117 Z1911 117),(R u117 Z1911 117)⟩,Z2686⟩,⟨⟨Z297,Z4422,Z297,Z297⟩,⟨(R u71 Z1169 71),(R (R Z5531 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z7038,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u90 Z485 90),(R (R Z4732 u63 63) u127 127),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1556,Z5738,Z1556,Z1556⟩,⟨(R Z2294 u76 76),(R Z7378 u104 104),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3413⟩,⟨⟨(R Z699 u94 94),Z4932,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1754,(R Z6726 u104 104),Z1754,Z1754⟩,⟨Z2486,(R Z7694 u28 28),Z2486,Z2486⟩,Z3661⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z996 u18 18) u28 28),(R Z5184 u84 84),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨Z1956,Z6905,Z1956,Z1956⟩,(R u62 Z2786 62)⟩,⟨⟨(R u71 Z324 71),(R (R Z4512 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,Z5602,Z1203,Z1203⟩,⟨Z2169,(R Z7147 u104 104),Z2169,Z2169⟩,(R (R (R Z3118 u116 116) u122 122) u123 123)⟩,⟨⟨Z555,(R Z4782 u76 76),Z555,Z555⟩,⟨(R Z1630 u64 64),(R (R Z5778 u63 63) u127 127),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2346 u125 125),(R Z7442 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3452⟩,⟨⟨(R u71 Z733 71),Z4985,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1793 107),(R Z6762 u116 116),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2542 121),(R Z7730 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩⟩,⟨⟨⟨Z166,Z4098,Z166,Z166⟩,⟨Z1076,(R (R Z5246 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u7 Z1987 7),(R Z6961 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2832⟩,⟨⟨(R u7 Z340 7),Z4624,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R (R Z5651 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u107 Z2226 107),(R Z7250 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z631,(R Z4854 u76 76),Z631,Z631⟩,⟨Z1659,(R (R Z5856 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u126 Z2384 126),(R Z7488 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3512⟩,⟨⟨Z778,(R (R Z5011 u63 63) u127 127),Z778,Z778⟩,⟨Z1826,Z6822,Z1826,Z1826⟩,⟨Z2619,(R (R Z7764 u28 28) u116 116),Z2619,Z2619⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3827,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z5125 u84 84),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1868 u116 116),Z6866,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2674,(R Z7830 u116 116),Z2674,Z2674⟩⟩,⟨⟨Z270,Z4211,Z270,Z270⟩,⟨(R u7 Z1139 7),(R (R Z5297 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2047,(R Z7017 u104 104),Z2047,Z2047⟩,(R Z2904 u64 64)⟩,⟨⟨(R u65 Z428 65),Z4700,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z5707 u63 63) u127 127),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R Z2264 u43 43),(R Z7333 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3372⟩,⟨⟨Z677,(R Z4914 u84 84),Z677,Z677⟩,⟨Z1735,Z6519,Z1735,Z1735⟩,⟨(R u107 Z2440 107),Z7615,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3876,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u27 27),(R Z5151 u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1925,Z6890,Z1925,Z1925⟩,(R u117 Z2755 117)⟩,⟨⟨(R u7 Z308 7),(R (R Z4467 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),(R (R Z5550 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7051 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z514 u27 27),(R Z4744 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1580 91),Z5744,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2320,(R (R Z7390 u104 104) u116 116),Z2320,Z2320⟩,Z3427⟩,⟨⟨(R Z704 u94 94),Z4966,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1759,Z6735,Z1759,Z1759⟩,⟨Z2499,(R Z7703 u116 116),Z2499,Z2499⟩,Z3672⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4023 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1047 u53 53),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1968,Z6917,Z1968,Z1968⟩,(R u62 Z2792 62)⟩,⟨⟨(R u71 Z328 71),Z4532,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1210,Z5615,Z1210,Z1210⟩,⟨Z2180,(R Z7158 u104 104),Z2180,Z2180⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z564,(R Z4819 u76 76),Z564,Z564⟩,⟨Z1640,(R (R Z5822 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u62 Z2354 62),(R Z7459 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨(R u71 Z742 71),(R (R Z4990 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1799 107),Z6780,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7742 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3725⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4119 u63 63) u127 127),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1099 u18 18),(R (R Z5257 u63 63) u127 127),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u7 Z1995 7),Z6976,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z2850 u63 63)⟩,⟨⟨(R u7 Z344 7),(R (R Z4647 u63 63) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1373 91),Z5657,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u107 Z2236 107) u123 123),Z7266,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,(R u126 Z3304 126)⟩,⟨⟨Z641,(R Z4863 u76 76),Z641,Z641⟩,⟨(R u65 Z1689 65),Z5866,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2391 126),Z7584,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3522⟩,⟨⟨Z783,(R (R Z5020 u63 63) u127 127),Z783,Z783⟩,⟨Z1830,(R Z6837 u116 116),Z1830,Z1830⟩,⟨Z2634,(R Z7777 u104 104),Z2634,Z2634⟩,Z3762⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31325 ok31325)
