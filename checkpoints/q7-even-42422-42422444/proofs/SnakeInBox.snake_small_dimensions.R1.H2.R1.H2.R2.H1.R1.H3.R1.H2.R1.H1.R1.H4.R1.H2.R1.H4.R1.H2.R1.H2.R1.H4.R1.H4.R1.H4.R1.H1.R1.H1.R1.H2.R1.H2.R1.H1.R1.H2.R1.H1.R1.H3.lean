import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s20018 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117653515976744) (lf 155653) (lf 155653)) (node (lf 792728653582860428) (lf 918844283200045128) (lf 792728653582860428) (lf 792728653582860428)) (lf 128108474179749) (lf 9060171816)) (node (node (lf 1187975) (lf 1053936877918699564) (lf 1187975) (lf 1187975)) (node (lf 12819218590) (lf 1053967664244621408) (lf 12819218590) (lf 12819218590)) (lf 7986798679) (lf 1053954472319729740)) (node (node (lf 88520954929301) (lf 117655797940278) (lf 88520954929301) (lf 88520954929301)) (node (lf 44535120453641) (lf 7010429357724455305228) (lf 44535120453641) (lf 44535120453641)) (lf 3260715) (lf 1026904284635512856)) (node (node (lf 53328528777241) (lf 119854821228602) (lf 53328528777241) (lf 53328528777241)) (node (lf 114912791167120) (lf 96768029491236) (lf 114912791167120) (lf 114912791167120)) (lf 3457393) (lf 85769960472604))) (node (node (node (lf 9463472261) (lf 7516667944) (lf 9463472261) (lf 9463472261)) (node (lf 11745452199) (lf 8634103157169387765832) (lf 11745452199) (lf 11745452199)) (lf 127558852591782) (lf 94567060602924)) (node (node (lf 5435957261) (lf 918828890037256236) (lf 5435957261) (lf 5435957261)) (node (lf 55531042021443) (lf 720652914447876108) (lf 55531042021443) (lf 55531042021443)) (lf 15973728446) (lf 128649974775815)) (node (node (lf 32437673631771) (lf 109955995140154) (lf 32437673631771) (lf 32437673631771)) (node (lf 58829979623499) (lf 7010483405318030360596) (lf 58829979623499) (lf 58829979623499)) (lf 3473729) (lf 83569326686232)) (node (node (lf 1351717) (lf 109957605818432) (lf 1351717) (lf 1351717)) (node (lf 1745044) (lf 114360350015526) (lf 1745044) (lf 1745044)) (lf 3539321) (lf 963856087936139292))) (node (node (node (lf 1122439) (lf 117654187327528) (lf 1122439) (lf 1122439)) (node (lf 11879694480) (lf 1035940071998275660) (lf 11879694480) (lf 11879694480)) (lf 15973834922) (lf 9060614202)) (node (node (lf 5570224147) (lf 112155286782006) (lf 5570224147) (lf 5570224147)) (node (lf 117111747322053) (lf 15570763899) (lf 117111747322053) (lf 117111747322053)) (lf 3244301) (lf 6346382606463792283672)) (node (node (lf 33537051025429) (lf 1026930672914726970) (lf 33537051025429) (lf 33537051025429)) (node (lf 1495239061920104516) (lf 96767089967126) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3539285) (lf 8486529178191163850776)) (node (node (lf 11678310534) (lf 981901273039798336) (lf 11678310534) (lf 11678310534)) (node (lf 12765696389844703002698) (lf 14899675230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 83571943735320) (lf 918820093944234012))) (node (node (node (lf 1155211) (lf 128650914381864) (lf 1155211) (lf 1155211)) (node (lf 11585104751533025091626) (lf 1053959967663194198) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 202317723713616) (lf 125353386082368)) (node (node (lf 30238247673875) (lf 128649974513718) (lf 30238247673875) (lf 30238247673875)) (node (lf 56630687899719) (lf 87970057289736) (lf 56630687899719) (lf 56630687899719)) (lf 3244315) (lf 1026904284635398168)) (node (node (lf 2080595991) (lf 116554675683386) (lf 2080595991) (lf 2080595991)) (node (lf 14966989007) (lf 7453376403172240179226) (lf 14966989007) (lf 14966989007)) (lf 3457381) (lf 85769960357916)) (node (node (lf 128654404575370) (lf 125351037239360) (lf 128654404575370) (lf 128654404575370)) (node (lf 122610245099679) (lf 122059750096976) (lf 122610245099679) (lf 122610245099679)) (lf 85770967105564) (lf 8486529180390187106332)))) (node (node (node (node (lf 1106053) (lf 7516635176) (lf 1106053) (lf 1106053)) (node (lf 96768634421388) (lf 8634031099575349706824) (lf 96768634421388) (lf 96768634421388)) (lf 15369535652) (lf 116557292929064)) (node (node (lf 1302667) (lf 918828887084367916) (lf 1302667) (lf 1302667)) (node (lf 11806208975238779502624) (lf 128650377511008) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 206716307161204) (lf 1035944471588290644)) (node (node (lf 101715631349911) (lf 125351037239350) (lf 101715631349911) (lf 101715631349911)) (node (lf 110514274869385) (lf 7010483400919983849484) (lf 110514274869385) (lf 110514274869385)) (lf 3359031) (lf 83567179153432)) (node (node (lf 53330676293657) (lf 8053850170) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704933443) (lf 108862657576996) (lf 5704933443) (lf 5704933443)) (lf 3359091) (lf 954848888547131420))) (node (node (node (lf 10000375941) (lf 117653516058664) (lf 10000375941) (lf 10000375941)) (node (lf 16040452263) (lf 1035937873511891016) (lf 16040452263) (lf 16040452263)) (lf 128108541542600) (lf 117656804573238)) (node (node (lf 5436088337) (lf 981879284283686956) (lf 5436088337) (lf 5436088337)) (node (lf 55531042086981) (lf 11141079078) (lf 55531042086981) (lf 55531042086981)) (lf 3260675) (lf 9060614240)) (node (node (lf 50031738707987) (lf 119852807749690) (lf 50031738707987) (lf 50031738707987)) (node (lf 129207314784459) (lf 1044931880505704468) (lf 129207314784459) (lf 129207314784459)) (lf 3178821) (lf 83570937298968)) (node (node (lf 88255274378863047984037892) (lf 109958679560256) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 52232641470487) (lf 12349472816) (lf 52232641470487) (lf 52232641470487)) (lf 3391869) (lf 1035913683047809052))) (node (node (node (lf 1122313) (lf 1026940568519524392) (lf 1122313) (lf 1122313)) (node (lf 1351829) (lf 112158240014412) (lf 1351829) (lf 1351829)) (lf 62129856929895) (lf 112155286831111)) (node (node (lf 10182728842672787832836) (lf 6442926134) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 117111478853765) (lf 13959651408) (lf 117111478853765) (lf 117111478853765)) (lf 3260687) (lf 7379400274593406222360)) (node (node (lf 10478020867438799962124) (lf 109959216431162) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 112713566560397) (lf 114359276273686) (lf 112713566560397) (lf 112713566560397)) (lf 3440987) (lf 83570937692184)) (node (node (lf 22542605918217) (lf 1053958868151468096) (lf 22542605918217) (lf 22542605918217)) (node (lf 122610245001371) (lf 108864402407486) (lf 122610245001371) (lf 122610245001371)) (lf 83571943931928) (lf 8634031075386093895708))) (node (node (node (lf 1155085) (lf 1053936877918666796) (lf 1155085) (lf 1155085)) (node (lf 4094124077) (lf 1035945570093285462) (lf 4094124077) (lf 4094124077)) (lf 974947) (lf 128651921014848)) (node (node (lf 84023517438318590189256710) (lf 1026930672914726966) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 127007083520195) (lf 91268592222216) (lf 127007083520195) (lf 127007083520195)) (lf 3490077) (lf 774702702684110872)) (node (node (lf 6375596055) (lf 116555749425210) (lf 6375596055) (lf 6375596055)) (node (lf 53331750412361) (lf 91270202834976) (lf 53331750412361) (lf 53331750412361)) (lf 3424615) (lf 7379472334386467536924)) (node (node (lf 33538393350187) (lf 1035953265466703936) (lf 33538393350187) (lf 33538393350187)) (lf 193520556818464) (lf 85771235622940) (lf 1035913684256079900)))) (node (node (node (node (lf 872488965) (lf 112155286781992) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 8412697192288196706376) (lf 7449485359) (lf 7449485359)) (lf 61029808136231) (lf 9060614184)) (node (node (lf 1433735) (lf 94564442964012) (lf 1433735) (lf 1433735)) (node (lf 5570601027) (lf 1053967664647323748) (lf 5570601027) (lf 5570601027)) (lf 1007707) (lf 117656804655190)) (node (node (lf 101715631349897) (lf 1053967664244621366) (lf 101715631349897) (lf 101715631349897)) (node (lf 128107132035209) (lf 93467883945996) (lf 128107132035209) (lf 128107132035209)) (lf 3391803) (lf 83569326637080)) (node (node (lf 88521223381137) (lf 126451891093562) (lf 88521223381137) (lf 88521223381137)) (node (lf 6107586627) (lf 7305703377987562766374) (lf 6107586627) (lf 6107586627)) (lf 3539315) (lf 1026906483658801180))) (node (node (node (lf 13221666949) (lf 126450682822696) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605737) (lf 954875278705459276) (lf 35737416605737) (lf 35737416605737)) (lf 15638233288) (lf 9329115190)) (node (node (lf 14026940557) (lf 8634103141776224976940) (lf 14026940557) (lf 14026940557)) (node (lf 97926090784102505085681668) (lf 855780694075883568) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 3547567) (lf 125353386180708)) (node (node (lf 120407194837147) (lf 128649974513722) (lf 120407194837147) (lf 120407194837147)) (node (lf 129207314768067) (lf 108861583835156) (lf 129207314768067) (lf 129207314768067)) (lf 3391821) (lf 918817894920978456)) (node (node (lf 125905692565637) (lf 981896874993221696) (lf 125905692565637) (lf 125905692565637)) (node (lf 12618104422856248672326) (lf 114361021104176) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3506557) (lf 900805693824106524))) (node (node (node (lf 110511187370117) (lf 128649974775848) (lf 110511187370117) (lf 110511187370117)) (node (lf 65425170161687) (lf 1053958868151566420) (lf 65425170161687) (lf 65425170161687)) (lf 13503521126143398363182) (lf 116557292929088)) (node (node (lf 10537345173) (lf 8053538870) (lf 10537345173) (lf 10537345173)) (node (lf 125907840311429) (lf 76974940848136) (lf 125907840311429) (lf 125907840311429)) (lf 3195157) (lf 702645112806801432)) (node (node (lf 87971467575444) (lf 112156629106746) (lf 87971467575444) (lf 87971467575444)) (node (lf 114362968211596) (lf 87971265249306) (lf 114362968211596) (lf 114362968211596)) (lf 3318163) (lf 900805692213231644)) (node (node (lf 1400875) (lf 117654187327552) (lf 1400875) (lf 1400875)) (node (lf 122060489179290) (lf 114362363281476) (lf 122060489179290) (lf 122060489179290)) (lf 954846692946640920) (lf 963856090218020892))) (node (node (node (lf 95118293049477) (lf 900814488306401324) (lf 95118293049477) (lf 95118293049477)) (node (lf 4094009373) (lf 119854821277786) (lf 4094009373) (lf 4094009373)) (lf 811091) (lf 9060679744)) (node (node (lf 1253401) (lf 1053954470104891446) (lf 1253401) (lf 1253401)) (node (lf 7896134315035445444742) (lf 12349145096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 3244321) (lf 8633850929201975492632)) (node (node (lf 12819112095) (lf 1053959967663112250) (lf 12819112095) (lf 12819112095)) (node (lf 62127843418185) (lf 12349341728) (lf 62127843418185) (lf 62127843418185)) (lf 3391851) (lf 774704905331245084)) (node (node (lf 26941055082509) (lf 126451891093568) (lf 26941055082509) (lf 26941055082509)) (lf 7181475939) (lf 981870489734168604) (lf 94561892663336)))) (node (node (node (node (lf 1409392645) (lf 6442926120) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 1026930672914923592) (lf 7449600047) (lf 7449600047)) (lf 131407277777063) (lf 94562295316487)) (node (node (lf 1695919) (lf 94565516705836) (lf 1695919) (lf 1695919)) (node (lf 111063963566275) (lf 126451891175526) (lf 111063963566275) (lf 111063963566275)) (lf 1958111) (lf 119855828041818)) (node (node (lf 828746454143238280) (lf 126451891093558) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1044949476249747592) (lf 15570403340) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 3350935) (lf 83570937249816)) (node (node (lf 88521156264080) (lf 918844280247222336) (lf 88521156264080) (lf 88521156264080)) (node (lf 1531287650685304900) (lf 12349390886) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3424633) (lf 85769960505372))) (node (node (node (lf 73735) (lf 1053954470104891432) (lf 73735) (lf 73735)) (node (lf 62126769446953) (lf 1053954470105055308) (lf 62126769446953) (lf 62126769446953)) (lf 13355992209000575549482) (lf 116557292929082)) (node (node (lf 14027202705) (lf 1053936878858616876) (lf 14027202705) (lf 14027202705)) (node (lf 125907571876035) (lf 127555160940592) (lf 125907571876035) (lf 125907571876035)) (lf 3227913) (lf 126452897874022)) (node (node (lf 18143888236565) (lf 954873077803057210) (lf 18143888236565) (lf 18143888236565)) (node (lf 8634058123378647646346) (lf 7305631311597431685142) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 3391829) (lf 1035911484024815640)) (node (node (lf 30239724216359) (lf 1053954470104891456) (lf 30239724216359) (lf 30239724216359)) (node (lf 14430027926) (lf 12752191550) (lf 14430027926) (lf 14430027926)) (lf 9060220939) (lf 7896125283639350624284))) (node (node (node (lf 106507) (lf 125351842578472) (lf 106507) (lf 106507)) (node (lf 1515672) (lf 1053958868554301524) (lf 1515672) (lf 1515672)) (lf 16040943791) (lf 117653516058635)) (node (node (lf 14295474325) (lf 117653516058678) (lf 14295474325) (lf 14295474325)) (node (lf 8412634141899923931268) (lf 82472499068936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 3277079) (lf 83567179005976)) (node (node (lf 2214846491) (lf 112157702848570) (lf 2214846491) (lf 2214846491)) (node (lf 7449747535) (lf 12349292570) (lf 7449747535) (lf 7449747535)) (lf 3514795) (lf 85768349745180)) (node (node (lf 90067113590792198824411146) (lf 119853210615872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 53332690001951) (lf 114362497499206) (lf 53332690001951) (lf 53332690001951)) (lf 1053925882802143239) (lf 1035913683048071196))) (node (node (node (lf 7527046280383705464964) (lf 981879282807029804) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356244511) (lf 1053962167089184858) (lf 35738356244511) (lf 35738356244511)) (lf 958549) (lf 954873077803057163)) (node (node (lf 18143619751945) (lf 116556286296118) (lf 18143619751945) (lf 18143619751945)) (node (lf 8486466157489704943750) (lf 108860778528776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3309863) (lf 900803493190090776)) (node (node (lf 14966579351) (lf 1026940568519524410) (lf 14966579351) (lf 14966579351)) (node (lf 53331750363153) (lf 7305658340891777351716) (lf 53331750363153) (lf 53331750363153)) (lf 3309935) (lf 918820090991263772)) (node (node (lf 11068316686594672459788) (lf 8043699260418551283784) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 1876069) (lf 85770967580700) (lf 1026915279751708712))))) (node (node (node (node (node (lf 286725) (lf 6442893352) (lf 286725) (lf 286725)) (node (lf 96768634470564) (lf 8043735289215570313288) (lf 96768634470564) (lf 96768634470564)) (lf 15571132612) (lf 9060220968)) (node (node (lf 1302673) (lf 94565516656684) (lf 1302673) (lf 1302673)) (node (lf 35738221944865) (lf 125351842578528) (lf 35738221944865) (lf 35738221944865)) (lf 7986798647) (lf 112159246647372)) (node (node (lf 84122774184073) (lf 1026940568519524406) (lf 84122774184073) (lf 84122774184073)) (node (lf 44535120437257) (lf 7010456379322219577356) (lf 44535120437257) (lf 44535120437257)) (lf 3375405) (lf 1035911484024471576)) (node (node (lf 53328528777233) (lf 125351037239354) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912656949392) (lf 1044931881579446308) (lf 114912656949392) (lf 114912656949392)) (lf 3482023) (lf 85766202408988))) (node (node (node (lf 10000343173) (lf 8053538856) (lf 10000343173) (lf 10000343173)) (node (lf 12819226795) (lf 1026930673720262728) (lf 12819226795) (lf 12819226795)) (lf 1071984270166769830) (lf 94566053412871)) (node (node (lf 2214731785) (lf 7896161321232462676012) (lf 2214731785) (lf 2214731785)) (node (lf 46734412161093) (lf 792721503199559712) (lf 46734412161093) (lf 46734412161093)) (lf 3162371) (lf 128651921014880)) (node (node (lf 32437539397651) (lf 112155286831162) (lf 32437539397651) (lf 32437539397651)) (node (lf 120410416455883) (lf 7305631310497920057364) (lf 120410416455883) (lf 120410416455883)) (lf 3506497) (lf 1026904284635594776)) (node (node (lf 55528088969251) (lf 1026930672914726976) (lf 55528088969251) (lf 55528088969251)) (node (lf 14295793812) (lf 15570616358) (lf 14295793812) (lf 14295793812)) (lf 3187075) (lf 981870486714056732))) (node (node (node (lf 1237127) (lf 1026938369496236072) (lf 1237127) (lf 1237127)) (node (lf 11879678096) (lf 1035940072535146572) (lf 11879678096) (lf 11879678096)) (lf 15772237994) (lf 109955995140103)) (node (node (lf 1220629) (lf 116553870164022) (lf 1220629) (lf 1220629)) (node (lf 125907840344261) (lf 13154345028) (lf 125907840344261) (lf 125907840344261)) (lf 3162383) (lf 702645108377616408)) (node (node (lf 18143888187405) (lf 1035937872303685690) (lf 18143888187405) (lf 18143888187405)) (node (lf 1495239061920104460) (lf 12349259798) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3359063) (lf 1026904285978066968)) (node (node (lf 15436406918) (lf 116554675683392) (lf 15436406918) (lf 15436406918)) (node (lf 12765696389844703002650) (lf 1900728) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 83571943850008) (lf 7896161312436369653788))) (node (node (node (lf 1269899) (lf 8053981224) (lf 1269899) (lf 1269899)) (node (lf 11585104751533025091610) (lf 117655798022230) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 202317723713584) (lf 125351036977163)) (node (node (lf 30238650343447) (lf 7516717110) (lf 30238650343447) (lf 30238650343447)) (node (lf 98530627489893313900199942) (lf 90169080578056) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 3277083) (lf 1053925882802274328)) (node (node (lf 4228112411) (lf 1026937269984591930) (lf 4228112411) (lf 4228112411)) (node (lf 13893198023) (lf 7674737332057157451802) (lf 13893198023) (lf 13893198023)) (lf 3506533) (lf 774704901438930972)) (node (node (lf 128654538793098) (lf 126450683084864) (lf 128654538793098) (lf 128654538793098)) (node (lf 1004422578034032798) (lf 15570960464) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 85771235541020) (lf 8634103132980131954716)))) (node (node (node (node (lf 1597573) (lf 8053506088) (lf 1597573) (lf 1597573)) (node (lf 1433647) (lf 954873079682203720) (lf 1433647) (lf 1433647)) (lf 127558718357668) (lf 117656804573224)) (node (node (lf 1433739) (lf 954857684640202796) (lf 1433739) (lf 1433739)) (node (lf 1441187619047604256) (lf 128650914381920) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 206716307161204) (lf 1053958870097805396)) (node (node (lf 101715094462601) (lf 128649974775862) (lf 101715094462601) (lf 101715094462601)) (node (lf 128107132035271) (lf 7305631306099873546252) (lf 128107132035271) (lf 128107132035271)) (lf 3408183) (lf 900803493190123544)) (node (node (lf 87045020344130017658339344) (lf 1053967664244621370) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 5704933395) (lf 114360215797796) (lf 5704933395) (lf 5704933395)) (lf 3391859) (lf 963856087936090140))) (node (node (node (lf 11074117765) (lf 119852807749672) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1053952272021405768) (lf 1450033) (lf 1450033)) (lf 15638249700) (lf 119856096297014)) (node (node (lf 5436219409) (lf 981879284820557868) (lf 5436219409) (lf 5436219409)) (node (lf 46734412128261) (lf 127554489901094) (lf 46734412128261) (lf 46734412128261)) (lf 3449251) (lf 8053850119)) (node (node (lf 85231410240267290920763402) (lf 6442975290) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 120410416439491) (lf 12349243412) (lf 120410416439491) (lf 120410416439491)) (lf 3211591) (lf 7527172385566955733016)) (node (node (lf 10773348921001831055364) (lf 109959216431168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 47834326425623) (lf 127555698294832) (lf 47834326425623) (lf 47834326425623)) (lf 3416479) (lf 1053928081825726492))) (node (node (node (lf 40134926082057) (lf 119854821228584) (lf 40134926082057) (lf 40134926082057)) (node (lf 12416491669) (lf 963886876543598676) (lf 12416491669) (lf 12416491669)) (lf 62129856929871) (lf 112159246352448)) (node (node (lf 83418980732527781374738436) (lf 125351036928054) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907571875973) (lf 1900661) (lf 125907571875973) (lf 125907571875973)) (lf 3293455) (lf 8412417942723020161048)) (node (node (lf 10478020867438799912972) (lf 954875276826345530) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 114362968260804) (lf 130851950936086) (lf 114362968260804) (lf 114362968260804)) (lf 3473755) (lf 774704900767809564)) (node (node (lf 26940786663433) (lf 116555749425216) (lf 26940786663433) (lf 26940786663433)) (node (lf 14899962058) (lf 114361960628286) (lf 14899962058) (lf 14899962058)) (lf 83567178874891) (lf 954848890426392604))) (node (node (node (lf 42334217805837) (lf 94565516623916) (lf 42334217805837) (lf 42334217805837)) (node (lf 4094124061) (lf 1053959968602800214) (lf 4094124061) (lf 4094124061)) (lf 974931) (lf 128649974513675)) (node (node (lf 86871620378758) (lf 1035937872303685686) (lf 86871620378758) (lf 86871620378758)) (node (lf 127007486189767) (lf 1044926382142177288) (lf 127007486189767) (lf 127007486189767)) (lf 3522845) (lf 774702703086764056)) (node (node (lf 6375858207) (lf 116556286296122) (lf 6375858207) (lf 6375858207)) (node (lf 62127843434569) (lf 828759099197227040) (lf 62127843434569) (lf 62127843434569)) (lf 3457383) (lf 8412490002516081475612)) (node (node (lf 26941055131661) (lf 1053967664244621376) (lf 26941055131661) (lf 26941055131661)) (lf 1585320401457250336) (lf 954848891969896476) (lf 1053928082765594652)))) (node (node (node (node (lf 1409359877) (lf 116553870164008) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 8486484168583169130568) (lf 3154468903) (lf 3154468903)) (lf 13208400242012121219110) (lf 9060679720)) (node (node (lf 1695879) (lf 1026915279751872556) (lf 1695879) (lf 1695879)) (node (lf 13356277955) (lf 1053967665184194660) (lf 13356277955) (lf 13356277955)) (lf 1007675) (lf 1035945571099918422)) (node (node (lf 6789122479188201341064) (lf 125351842578486) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1044949476249747652) (lf 12349177868) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 3473723) (lf 1026904284635545624)) (node (node (lf 88521290514584) (lf 128650377510970) (lf 88521290514584) (lf 88521290514584)) (node (lf 6107586579) (lf 96768163708966) (lf 6107586579) (lf 6107586579)) (lf 3252619) (lf 1035913683047759900))) (node (node (node (lf 13221798021) (lf 128649974513704) (lf 13221798021) (lf 13221798021)) (node (lf 62125695672361) (lf 954875279242330188) (lf 62125695672361) (lf 62125695672361)) (lf 61030076801099) (lf 9060220986)) (node (node (lf 10805715081) (lf 1026915281094344748) (lf 10805715081) (lf 10805715081)) (node (lf 97926681079912863791333380) (lf 882802292242808880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 3383707) (lf 125352379449351)) (node (node (lf 86871888846986) (lf 7516717114) (lf 86871888846986) (lf 86871888846986)) (node (lf 8043708269824413548682) (lf 114359142055956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3457357) (lf 954846691940007960)) (node (node (lf 15369281669) (lf 112156629106752) (lf 15369281669) (lf 15369281669)) (node (lf 12618104422856248672278) (lf 122057602613296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3539325) (lf 8412616103305648078876))) (node (node (node (lf 684626317392527492) (lf 7516979240) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1396180759832092710) (lf 116556286394452) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 13503516619794991923246) (lf 116553870213131)) (node (node (lf 117108525703317) (lf 109955995140150) (lf 117108525703317) (lf 117108525703317)) (node (lf 125908377182341) (lf 5534689829625983565832) (lf 125908377182341) (lf 125908377182341)) (lf 3227925) (lf 774702701744554008)) (node (node (lf 87971467575436) (lf 1026932871938015290) (lf 87971467575436) (lf 87971467575436)) (node (lf 5436465227) (lf 7305658335394219212826) (lf 5436465227) (lf 5436465227)) (lf 3408225) (lf 918820090991149084)) (node (node (lf 58827831877675) (lf 1026938369496236096) (lf 58827831877675) (lf 58827831877675)) (node (lf 1826911) (lf 1044949475913236548) (lf 1826911) (lf 1826911)) (lf 963853892201398296) (lf 8486484144393913319452))) (node (node (node (lf 112710479093893) (lf 918828887084318764) (lf 112710479093893) (lf 112710479093893)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (lf 13651140118578578866258) (lf 8053587979)) (node (node (lf 18143619768341) (lf 112158239719478) (lf 18143619768341) (lf 18143619768341)) (node (lf 8486430125394151096454) (lf 127555697967112) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3277089) (lf 774702706307989528)) (node (node (lf 10671579287) (lf 117655261069370) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192781) (lf 127555698163744) (lf 62128917192781) (lf 62128917192781)) (lf 3441003) (lf 774704905868115996)) (node (node (lf 33538393350157) (lf 128650377510976) (lf 33538393350157) (lf 33538393350157)) (lf 7181492323) (lf 981870490002604060) (lf 94562295316520)))) (node (node (node (node (lf 4630618117) (lf 125351036928040) (lf 4630618117) (lf 4630618117)) (node (lf 11879702699) (lf 1035937872303882312) (lf 11879702699) (lf 11879702699)) (lf 128108608413863) (lf 94562295316491)) (node (node (lf 7600842271574581133446) (lf 94566053576748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1613893) (lf 128650914431082) (lf 1613893) (lf 1613893)) (lf 1958079) (lf 119856096542810)) (node (node (lf 828750302635278472) (lf 128650377510966) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1044949476249731208) (lf 82473304375316) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 3375425) (lf 900803493190172696)) (node (node (lf 2617548835) (lf 954873077803057216) (lf 2617548835) (lf 2617548835)) (node (lf 1531287650685304852) (lf 127555698212902) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3449251) (lf 900805692213428252))) (node (node (node (lf 188423) (lf 112158239719464) (lf 188423) (lf 188423)) (node (lf 62125695639569) (lf 112158239883340) (lf 62125695639569) (lf 62125695639569)) (lf 13355992207350703931434) (lf 117656804573242)) (node (node (lf 1543675923) (lf 94566053969964) (lf 1543675923) (lf 1543675923)) (node (lf 117111747289283) (lf 127555160989744) (lf 117111747289283) (lf 117111747289283)) (lf 3293449) (lf 128651921064042)) (node (node (lf 18143888236557) (lf 963880277192015930) (lf 18143888236557) (lf 18143888236557)) (node (lf 8634058124478159274122) (lf 87970996813846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 3424597) (lf 1053925882802733080)) (node (node (lf 56628540153895) (lf 112157702848576) (lf 56628540153895) (lf 56628540153895)) (node (lf 122060220711062) (lf 13154844740) (lf 122060220711062) (lf 122060220711062)) (lf 117656804573195) (lf 8412634117704157593628))) (node (node (node (lf 221195) (lf 125352379449384) (lf 221195) (lf 221195)) (node (lf 34638710399019) (lf 1053958869091172436) (lf 34638710399019) (lf 34638710399019)) (lf 16040911023) (lf 119855827861568)) (node (node (lf 14295408773) (lf 6442975286) (lf 14295408773) (lf 14295408773)) (node (lf 8412670170696942895236) (lf 8191029983444245594120) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 3293463) (lf 900803493189976088)) (node (node (lf 2214846487) (lf 112158239719482) (lf 2214846487) (lf 2214846487)) (node (lf 6375989319) (lf 104463939911706) (lf 6375989319) (lf 6375989319)) (lf 3375461) (lf 1026906483658653724)) (node (node (lf 90068884478223274941366282) (lf 1026940568519524416) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12913148743045081579550) (lf 122059079008326) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 83571944325144) (lf 1053928081825988636))) (node (node (node (lf 7527046286980775231620) (lf 94564442914860) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 35738356211759) (lf 1053962167626055770) (lf 35738356211759) (lf 35738356211759)) (lf 8121147495) (lf 109960223391816)) (node (node (lf 1261025489527685140) (lf 1026938369496236086) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1646665) (lf 114358336749576) (lf 1646665) (lf 1646665)) (lf 3457321) (lf 918817891968008216)) (node (node (lf 1318945) (lf 1035947767908483130) (lf 1318945) (lf 1318945)) (node (lf 62128917192721) (lf 91270471270436) (lf 62128917192721) (lf 62128917192721)) (lf 3342703) (lf 954848888547098652)) (node (node (lf 97318390292645) (lf 8486421118188385828936) (lf 97318390292645) (lf 97318390292645)) (lf 1603345245797105732) (lf 85770967646236) (lf 1053936877918584872))))) (node (node (node (node (node (lf 286739) (lf 126450682740776) (lf 286739) (lf 286739)) (node (lf 96768634470540) (lf 8412670170690432434248) (lf 96768634470540) (lf 96768634470540)) (lf 15571132580) (lf 109960223064104)) (node (node (lf 1433745) (lf 94566053527596) (lf 1433745) (lf 1433745)) (node (lf 1441187619047702576) (lf 125352379449440) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7986667575) (lf 116557293027412)) (node (node (lf 101715094462613) (lf 119854284357686) (lf 101715094462613) (lf 101715094462613)) (node (lf 1477224663142137864) (lf 7305604284502109274124) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 3457325) (lf 83570400346136)) (node (node (lf 53330676293661) (lf 126450683084858) (lf 53330676293661) (lf 53330676293661)) (node (lf 5839167571) (lf 127555698196516) (lf 5839167571) (lf 5839167571)) (lf 3506545) (lf 900805692213379100))) (node (node (node (lf 11074084997) (lf 112155286831144) (lf 11074084997) (lf 11074084997)) (node (lf 16040452267) (lf 1026930674257133640) (lf 16040452267) (lf 16040452267)) (lf 130857387475110) (lf 109960223064118)) (node (node (lf 3288473609) (lf 954857687056285740) (lf 3288473609) (lf 3288473609)) (node (lf 55530505183301) (lf 792724801734443046) (lf 55530505183301) (lf 55530505183301)) (lf 3195139) (lf 128649974775819)) (node (node (lf 50031738724379) (lf 116553870213178) (lf 50031738724379) (lf 50031738724379)) (node (lf 120410282221763) (lf 87970862596116) (lf 120410282221763) (lf 120410282221763)) (lf 3522881) (lf 1053925882802470936)) (node (node (lf 55528357437477) (lf 1035937872303685696) (lf 55528357437477) (lf 55528357437477)) (node (lf 14295793812) (lf 96768432144426) (lf 14295793812) (lf 14295793812)) (lf 3219847) (lf 85768349941788))) (node (node (node (lf 1368199) (lf 117655797940264) (lf 1368199) (lf 1368199)) (node (lf 1515685) (lf 1053954470507790412) (lf 1515685) (lf 1515685)) (lf 130857655943338) (lf 109960223064128)) (node (node (lf 46731190509587) (lf 117653516009526) (lf 46731190509587) (lf 46731190509587)) (node (lf 112713432342661) (lf 936859781019861066) (lf 112713432342661) (lf 112713432342661)) (lf 3211535) (lf 702645108646051864)) (node (node (lf 33537319477269) (lf 1053952271081603130) (lf 33537319477269) (lf 33537319477269)) (node (lf 1495239061920055308) (lf 127555698081814) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3359067) (lf 1053925883205468184)) (node (node (lf 126455515504774) (lf 1026937269984591936) (lf 126455515504774) (lf 126455515504774)) (node (lf 12765696389844702937114) (lf 15973417070) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 83571943882776) (lf 954848889352650780))) (node (node (node (lf 1400971) (lf 94561892745260) (lf 1400971) (lf 1400971)) (node (lf 11585104750433446215706) (lf 8634103164865969160278) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 202317723467824) (lf 126452897726528)) (node (node (lf 47832447000599) (lf 8053588022) (lf 47832447000599) (lf 47832447000599)) (node (lf 98531217821735768159698950) (lf 1044925282630533128) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 3375389) (lf 83570937102360)) (node (node (lf 6375596059) (lf 1035944469373550650) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 828753601639006240) (lf 14966972619) (lf 14966972619)) (lf 3359079) (lf 774704901707366428)) (node (node (lf 1417261) (lf 128649974775872) (lf 1417261) (lf 1417261)) (node (lf 53332689952801) (lf 130855843250256) (lf 53332689952801) (lf 53332689952801)) (lf 85771235573788) (lf 1026906484464451612)))) (node (node (node (node (lf 1597575) (lf 4295442472) (lf 1597575) (lf 1597575)) (node (lf 3288719403) (lf 954873080219074632) (lf 3288719403) (lf 3288719403)) (lf 1892455) (lf 9060483112)) (node (node (lf 1695883) (lf 963864884029161516) (lf 1695883) (lf 1695883)) (node (lf 1441187618913386528) (lf 8053981280) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 25233924212) (lf 116557293158484)) (node (node (lf 101715631349909) (lf 8053850166) (lf 101715631349909) (lf 101715631349909)) (node (lf 128106595147913) (lf 87970325725196) (lf 128106595147913) (lf 128106595147913)) (lf 3522871) (lf 918817891968040984)) (node (node (lf 87046200935750735069642768) (lf 125351842578490) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107619411) (lf 7453250308979743342630) (lf 6107619411) (lf 6107619411)) (lf 3424627) (lf 981870486714007580))) (node (node (node (lf 13221601413) (lf 6442975272) (lf 13221601413) (lf 13221601413)) (node (lf 62125695688745) (lf 109959216758856) (lf 62125695688745) (lf 62125695688745)) (lf 128108541542600) (lf 8053506055)) (node (node (lf 9731940489) (lf 1026915279752134700) (lf 9731940489) (lf 9731940489)) (node (lf 55530505150469) (lf 101166881873968) (lf 55530505150469) (lf 55530505150469)) (lf 3482023) (lf 9060679776)) (node (node (lf 85232590831888008332066826) (lf 125351036977210) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 129206509461699) (lf 127555698065428) (lf 129206509461699) (lf 129206509461699)) (lf 3342663) (lf 8486421091800106762264)) (node (node (lf 11611185285) (lf 954875276826345536) (lf 11611185285) (lf 11611185285)) (node (lf 52232641372183) (lf 104465416306736) (lf 52232641372183) (lf 52232641372183)) (lf 3441021) (lf 85769423683612))) (node (node (node (lf 79790579942186610048679940) (lf 125351037239336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12349374612) (lf 8634058127770183745620) (lf 12349374612) (lf 12349374612)) (lf 62129856929839) (lf 112155286831115)) (node (node (lf 10182981044251920580612) (lf 126450682773558) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 125908377247941) (lf 1900667) (lf 125908377247941) (lf 125908377247941)) (lf 3326223) (lf 8486204919017992585240)) (node (node (lf 88521223397517) (lf 963882476215304250) (lf 88521223397517) (lf 88521223397517)) (node (lf 114362968260748) (lf 7010483408616565243930) (lf 114362968260748) (lf 114362968260748)) (lf 3490139) (lf 85765799608348)) (node (node (lf 26940786647049) (lf 116556286296128) (lf 26940786647049) (lf 26940786647049)) (node (lf 14899962010) (lf 108864805060676) (lf 14899962010) (lf 14899962010)) (lf 900803497418096664) (lf 954848890963263516))) (node (node (node (lf 80999653353768227677749252) (lf 94566053494828) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575917) (lf 117655798153302) (lf 4362575917) (lf 4362575917)) (lf 1007715) (lf 9060614208)) (node (node (lf 117657945956486) (lf 109959216431158) (lf 117657945956486) (lf 117657945956486)) (node (lf 127008023060679) (lf 96766150443016) (lf 127008023060679) (lf 127008023060679)) (lf 3178785) (lf 7822194189957278826520)) (node (node (lf 10805829787) (lf 117654187327546) (lf 10805829787) (lf 10805829787)) (node (lf 62128917192783) (lf 7305703374689027883040) (lf 62128917192783) (lf 62128917192783)) (lf 3539303) (lf 8486276978811053899804)) (node (node (lf 33538124898341) (lf 125351842578496) (lf 33538124898341) (lf 33538124898341)) (lf 193520556703776) (lf 954848888546885643) (lf 85769960947740)))) (node (node (node (node (lf 2483101701) (lf 117653516009512) (lf 2483101701) (lf 2483101701)) (node (lf 7449468971) (lf 8634058121173113978952) (lf 7449468971) (lf 7449468971)) (lf 13208400238163494748198) (lf 9329115176)) (node (node (lf 1433759) (lf 1035922479140831276) (lf 1433759) (lf 1433759)) (node (lf 13624713411) (lf 125352379547748) (lf 13624713411) (lf 13624713411)) (lf 1007677) (lf 117656804786262)) (node (node (lf 720660063086346376) (lf 125352379449398) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 936859236700815496) (lf 104463000387596) (lf 936859236700815496) (lf 936859236700815496)) (lf 3506491) (lf 1053925882802421784)) (node (node (lf 88521290514576) (lf 128650914381882) (lf 88521290514576) (lf 88521290514576)) (node (lf 1744981) (lf 1044931881713664038) (lf 1744981) (lf 1744981)) (lf 3375481) (lf 1053928081825677340))) (node (node (node (lf 7231862348606289805445) (lf 8053588008) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 963882478497087564) (lf 62126769446957) (lf 62126769446957)) (lf 61030076604459) (lf 9328656442)) (node (node (lf 14026940553) (lf 1035922480349102124) (lf 14026940553) (lf 14026940553)) (node (lf 112713432342723) (lf 936845487368699952) (lf 112713432342723) (lf 112713432342723)) (lf 3178761) (lf 125352379449355)) (node (node (lf 119857371897994) (lf 8053588026) (lf 119857371897994) (lf 119857371897994)) (node (lf 8634004080183119200394) (lf 7305604289999667413014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 3490125) (lf 963853891194765336)) (node (node (lf 125355869642884) (lf 1026932871938015296) (lf 125355869642884) (lf 125355869642884)) (node (lf 14899929286) (lf 15570698288) (lf 14899929286) (lf 14899929286)) (lf 3383707) (lf 900805695434719260))) (node (node (node (lf 900799099506311300) (lf 8053850152) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1396180759832092694) (lf 1026937271326900308) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 16040943847) (lf 116557561364544)) (node (node (lf 14295441557) (lf 112155286831158) (lf 14295441557) (lf 14295441557)) (node (lf 8412670172896167502018) (lf 81372987424776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 3162391) (lf 83566507917336)) (node (node (lf 86321998758028) (lf 1035940071326974010) (lf 86321998758028) (lf 86321998758028)) (node (lf 5436465223) (lf 7305703371390492999706) (lf 5436465223) (lf 5436465223)) (lf 3440993) (lf 954848888546983964)) (node (node (lf 58827831894059) (lf 117655261069376) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332690034775) (lf 15570862148) (lf 53332690034775) (lf 53332690034775)) (lf 981868290710913048) (lf 981870488727535644))) (node (node (node (lf 112711552966797) (lf 954857684640153644) (lf 112711552966797) (lf 112711552966797)) (node (lf 35738356244535) (lf 1026940569861783642) (lf 35738356244535) (lf 35738356244535)) (lf 991349) (lf 9329115200)) (node (node (lf 13745439023113) (lf 116554675683382) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466154191170060422) (lf 104462731952136) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 3195173) (lf 774702706844860440)) (node (node (lf 12819095707) (lf 117655797940282) (lf 12819095707) (lf 12819095707)) (node (lf 62127843418129) (lf 108862389141536) (lf 62127843418129) (lf 62127843418129)) (lf 3457387) (lf 85765799723036)) (node (node (lf 11068316686594672508964) (lf 128650914381888) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 6913024067) (lf 1026906483658555403) (lf 918828887084204072)))) (node (node (node (node (lf 4630683653) (lf 126450682773544) (lf 4630683653) (lf 4630683653)) (node (lf 11879702695) (lf 109959216627784) (lf 11879702695) (lf 11879702695)) (lf 130857454854342) (lf 94567328645164)) (node (node (lf 1140957193) (lf 8412616112101741101100) (lf 1140957193) (lf 1140957193)) (node (lf 46734412128323) (lf 9127813128) (lf 46734412128323) (lf 46734412128323)) (lf 1827007) (lf 125353386082400)) (node (node (lf 828750302635262088) (lf 128650914381878) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1663051) (lf 7010456383720266088468) (lf 1663051) (lf 1663051)) (lf 3408193) (lf 918817891968090136)) (node (node (lf 2885984291) (lf 963880277192015936) (lf 2885984291) (lf 2885984291)) (node (lf 1531287650685190164) (lf 1044939578295173158) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3473785) (lf 918820090991345692))) (node (node (node (lf 319495) (lf 1053958868151468072) (lf 319495) (lf 319495)) (node (lf 62126769446929) (lf 8634103159368411021388) (lf 62126769446929) (lf 62126769446929)) (lf 131407411765419) (lf 9328918586)) (node (node (lf 1812111379) (lf 4295442486) (lf 1812111379) (lf 1812111379)) (node (lf 125907840311491) (lf 1507451) (lf 125907840311491) (lf 125907840311491)) (lf 3178765) (lf 9060679792)) (node (node (lf 33537319477275) (lf 981894675969933370) (lf 33537319477275) (lf 33537319477275)) (node (lf 1679437) (lf 7305649325995941199894) (lf 1679437) (lf 1679437)) (lf 3473749) (lf 83570400690200)) (node (node (lf 88858040197222780681601030) (lf 112158239719488) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122060220711062) (lf 13289062470) (lf 122060220711062) (lf 122060220711062)) (lf 9060483083) (lf 8486421093999130017820))) (node (node (node (lf 352267) (lf 126451891093544) (lf 352267) (lf 352267)) (node (lf 34638710399003) (lf 116556286525524) (lf 34638710399003) (lf 34638710399003)) (lf 1076488969238724782) (lf 9060483136)) (node (node (lf 954848893111279748) (lf 125351036977206) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 8412670172896167501956) (lf 84671522357256) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 3326231) (lf 918817891967893528)) (node (node (lf 4228128799) (lf 963886874261880890) (lf 4228128799) (lf 4228128799)) (node (lf 7449862223) (lf 7305793443383040573466) (lf 7449862223) (lf 7449862223)) (lf 3391845) (lf 1053928081825529884)) (node (node (lf 129204361732267) (lf 119854284357696) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610245099727) (lf 15570878534) (lf 122610245099727) (lf 122610245099727)) (lf 83571944390680) (lf 85769423945756))) (node (node (node (lf 81605370723245044590002182) (lf 1026915279751823404) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35738356211743) (lf 119854821408858) (lf 35738356211743) (lf 35738356211743)) (lf 8121147479) (lf 109960223457352)) (node (node (lf 1261021641035644936) (lf 1035945568885194806) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535120453701) (lf 122054918258696) (lf 44535120453701) (lf 44535120453701)) (lf 3195179) (lf 954846689523843096)) (node (node (lf 53328528793629) (lf 1053962166686400570) (lf 53328528793629) (lf 53328528793629)) (node (lf 114912791199944) (lf 1044926384021225508) (lf 114912791199944) (lf 114912791199944)) (lf 3408241) (lf 981870486713974812)) (node (node (lf 97318390292621) (lf 8633995070778330677320) (lf 97318390292621) (lf 97318390292621)) (lf 1603345245797105700) (lf 85771236081692) (lf 94566053412904))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 128649974431784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119165653132) (lf 8486457146985404858440) (lf 95119165653132) (lf 95119165653132)) (lf 127558718357668) (lf 112159246352424)) (node (node (lf 1695889) (lf 900814488306450476) (lf 1695889) (lf 1695889)) (node (lf 1441187619047702560) (lf 126451891093600) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 206716307161204) (lf 1026937272333533268)) (node (node (lf 88520954929289) (lf 119854821228598) (lf 88520954929289) (lf 88520954929289)) (node (lf 128106595147973) (lf 84671790792716) (lf 128106595147973) (lf 128106595147973)) (lf 3522861) (lf 83570937217048)) (node (node (lf 53328528744465) (lf 128649974775866) (lf 53328528744465) (lf 53328528744465)) (node (lf 6107603027) (lf 7305766427282834440228) (lf 6107603027) (lf 6107603027)) (lf 3539313) (lf 918820090991296540))) (node (node (node (lf 13221568645) (lf 116553870213160) (lf 13221568645) (lf 13221568645)) (node (lf 12819226791) (lf 1035937872975020104) (lf 12819226791) (lf 12819226791)) (lf 128108608659657) (lf 116557292929078)) (node (node (lf 3288604689) (lf 963864886311043116) (lf 3288604689) (lf 3288604689)) (node (lf 55531042054213) (lf 792724802137096230) (lf 55531042054213) (lf 55531042054213)) (lf 3227907) (lf 128652189450336)) (node (node (lf 50031738740763) (lf 117653516058682) (lf 50031738740763) (lf 50031738740763)) (node (lf 129206375243971) (lf 93468420816916) (lf 129206375243971) (lf 129206375243971)) (lf 3547567) (lf 83570400428056)) (node (node (lf 55528088969221) (lf 1053952271081603136) (lf 55528088969221) (lf 55528088969221)) (node (lf 14295793812) (lf 12349423658) (lf 14295793812) (lf 14295793812)) (lf 3375485) (lf 1026906483658850332))) (node (node (node (lf 1630343) (lf 119853210615848) (lf 1630343) (lf 1630343)) (node (lf 1515669) (lf 1053954471044661324) (lf 1515669) (lf 1515669)) (lf 1957999) (lf 109955995140107)) (node (node (lf 46731190509573) (lf 119852807700534) (lf 46731190509573) (lf 46731190509573)) (node (lf 125908377215173) (lf 13959602256) (lf 125908377215173) (lf 125908377215173)) (lf 3244303) (lf 702645109048705048)) (node (node (lf 10478020867438799962132) (lf 109958679560250) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 114912724082829) (lf 108861718052886) (lf 114912724082829) (lf 114912724082829)) (lf 3391835) (lf 1053925883742339096)) (node (node (lf 26940786663461) (lf 1035944469373550656) (lf 26940786663461) (lf 26940786663461)) (node (lf 12765696388194831515674) (lf 1044942878440718398) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 83567178874887) (lf 8486457122796149047324))) (node (node (node (lf 1663115) (lf 94562295398444) (lf 1663115) (lf 1663115)) (node (lf 4362575931) (lf 1026938370838528086) (lf 4362575931) (lf 4362575931)) (lf 1007735) (lf 128649974513671)) (node (node (lf 84022336846697872777953286) (lf 981894675969933366) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 118210990497987) (lf 7305658325498614562824) (lf 118210990497987) (lf 118210990497987)) (lf 3391773) (lf 774702702415675416)) (node (node (lf 4228112407) (lf 1053958868151468090) (lf 4228112407) (lf 4228112407)) (node (lf 1712209) (lf 7305658338692754096160) (lf 1712209) (lf 1712209)) (lf 3408231) (lf 774704902110019612)) (node (node (lf 26941055131685) (lf 8053850176) (lf 26941055131685) (lf 26941055131685)) (lf 193520556818512) (lf 85770967187484) (lf 1026906485001322524)))) (node (node (node (node (lf 106661890015364) (lf 109955995090984) (lf 106661890015364) (lf 106661890015364)) (node (lf 3288719399) (lf 963880279473832008) (lf 3288719399) (lf 3288719399)) (lf 56631493189671) (lf 125353386082344)) (node (node (lf 1302663) (lf 981879282807078956) (lf 1302663) (lf 1302663)) (node (lf 4765294659) (lf 1035953266674679908) (lf 4765294659) (lf 4765294659)) (lf 1007723) (lf 116557293224020)) (node (node (lf 101715094446217) (lf 1035953265466703926) (lf 101715094446217) (lf 101715094446217)) (node (lf 128106595131529) (lf 6494001588452941152268) (lf 128106595131529) (lf 128106595131529)) (lf 3359035) (lf 963853888912834584)) (node (node (lf 88521357631641) (lf 125352379449402) (lf 88521357631641) (lf 88521357631641)) (node (lf 5839151123) (lf 1044928583178731558) (lf 5839151123) (lf 5839151123)) (lf 3506547) (lf 85768349892636))) (node (node (node (lf 11074183301) (lf 125351036977192) (lf 11074183301) (lf 11074183301)) (node (lf 62126769446959) (lf 8634031101774372962380) (lf 62126769446959) (lf 62126769446959)) (lf 15638249672) (lf 9060679734)) (node (node (lf 10805715085) (lf 94566053838892) (lf 10805715085) (lf 10805715085)) (node (lf 55531042021381) (lf 101166881923120) (lf 55531042021381) (lf 55531042021381)) (lf 3514795) (lf 8053850123)) (node (node (lf 85232590957989897410068490) (lf 126450682822714) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 129207314800843) (lf 104463537258516) (lf 129207314800843) (lf 129207314800843)) (lf 3457353) (lf 8633995044390051610648)) (node (node (lf 15369347237) (lf 963882476215304256) (lf 15369347237) (lf 15369347237)) (node (lf 65426780905495) (lf 108863462883376) (lf 65426780905495) (lf 65426780905495)) (lf 3473789) (lf 85769960554524))) (node (node (node (lf 79791760533807327459983364) (lf 126450683084840) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 981901275053113428) (lf 34638307581975) (lf 34638307581975)) (lf 62129856897071) (lf 116553870213127)) (node (node (lf 10182981046450943836164) (lf 128649974464566) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 117111747289221) (lf 15972917358) (lf 117111747289221) (lf 117111747289221)) (lf 3178773) (lf 8633778871607937433624)) (node (node (lf 720662262378037388) (lf 981896874993221690) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 112713499443340) (lf 7305631313796454940698) (lf 112713499443340) (lf 112713499443340)) (lf 3277151) (lf 85766202261532)) (node (node (lf 1333091880732508196) (lf 981902372551442496) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 14698496154) (lf 1044946177378304068) (lf 14698496154) (lf 14698496154)) (lf 900803497686532120) (lf 8412679153700431380508))) (node (node (node (lf 81000834017446539126980612) (lf 94562295431212) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575901) (lf 1035947767908532314) (lf 4362575901) (lf 4362575901)) (lf 1007699) (lf 8053587975)) (node (node (lf 117658348609670) (lf 954875276826345526) (lf 117658348609670) (lf 117658348609670)) (node (lf 127008023044291) (lf 1044931879700398088) (lf 127008023044291) (lf 127008023044291)) (lf 3211553) (lf 8412490000317058220056)) (node (node (lf 10805829783) (lf 1026938369496236090) (lf 10805829783) (lf 10805829783)) (node (lf 53331750395977) (lf 891813892027105312) (lf 53331750395977) (lf 53331750395977)) (lf 3359083) (lf 8633850931400998748188)) (node (node (lf 33538393350181) (lf 125352379449408) (lf 33538393350181) (lf 33538393350181)) (lf 6913040483) (lf 963856091224653852) (lf 94561624227880)))) (node (node (node (node (lf 4630585349) (lf 119852807700520) (lf 4630585349) (lf 4630585349)) (node (lf 4228243495) (lf 981894677983346760) (lf 4228243495) (lf 4228243495)) (lf 131407277777095) (lf 94561892663303)) (node (node (lf 1695903) (lf 1053936877918748716) (lf 1695903) (lf 1695903)) (node (lf 13624729795) (lf 1053968764695822438) (lf 13624729795) (lf 13624729795)) (lf 208915397509180) (lf 117656804851798)) (node (node (lf 828750302635278484) (lf 126451354222646) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1044945627757707400) (lf 108861046964236) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 3522875) (lf 83570400378904)) (node (node (lf 88521290481808) (lf 8053981242) (lf 88521290481808) (lf 88521290481808)) (node (lf 46734814781461) (lf 909828290939273254) (lf 46734814781461) (lf 46734814781461)) (lf 3408249) (lf 85769423634460))) (node (node (node (lf 1105927) (lf 109959216431144) (lf 1105927) (lf 1105927)) (node (lf 35737416572945) (lf 981896877006602316) (lf 35737416572945) (lf 35737416572945)) (lf 13355992209000575549514) (lf 109960223064122)) (node (node (lf 11879587985) (lf 1053936878321745964) (lf 11879587985) (lf 11879587985)) (node (lf 117111478853827) (lf 11812167728) (lf 117111478853827) (lf 117111478853827)) (lf 3211529) (lf 126452897808486)) (node (node (lf 1286173) (lf 918844280247222330) (lf 1286173) (lf 1286173)) (node (lf 8634058124478226456714) (lf 828750302432985110) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 3375445) (lf 1026904284635856920)) (node (node (lf 30239321546787) (lf 1035940071326974016) (lf 30239321546787) (lf 30239321546787)) (node (lf 14899929238) (lf 130853695766576) (lf 14899929238) (lf 14899929238)) (lf 83571943604235) (lf 7822338307344378200092))) (node (node (node (lf 900803497552822404) (lf 1053967664244621352) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1396180759362191382) (lf 1035944470581657684) (lf 1396180759362191382) (lf 1396180759362191382)) (lf 16040943823) (lf 117656804573248)) (node (node (lf 10537312389) (lf 116553870213174) (lf 10537312389) (lf 10537312389)) (node (lf 7822338331541218279556) (lf 6124994647185017716744) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 3227927) (lf 83566776352792)) (node (node (lf 87971467526284) (lf 1053954470104891450) (lf 87971467526284) (lf 87971467526284)) (node (lf 6376005711) (lf 855785094605422618) (lf 6376005711) (lf 6376005711)) (lf 3490145) (lf 981870486713860124)) (node (node (lf 58827831861283) (lf 117655797940288) (lf 58827831861283) (lf 58827831861283)) (node (lf 53332690001999) (lf 1044957172494745668) (lf 53332690001999) (lf 53332690001999)) (lf 83571944194072) (lf 1026906483659112476))) (node (node (node (lf 7526974222789667537028) (lf 963864884029112364) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738356244527) (lf 1035947769116541018) (lf 35738356244527) (lf 35738356244527)) (lf 958565) (lf 954873077803057159)) (node (node (lf 18143619768329) (lf 1053958868151468086) (lf 18143619768329) (lf 18143619768329)) (node (lf 8486466157489772093574) (lf 107761266884616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 3162407) (lf 83567179120664)) (node (node (lf 14966579355) (lf 119853210615866) (lf 14966579355) (lf 14966579355)) (node (lf 62128917192777) (lf 114359947362336) (lf 62128917192777) (lf 62128917192777)) (lf 3285391) (lf 85766202376220)) (node (node (lf 11068316686594672508940) (lf 8053981248) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 6913024035) (lf 1035913685262712860) (lf 954857684640038952)))) (node (node (node (node (lf 4630814725) (lf 128649974464552) (lf 4630814725) (lf 4630814725)) (node (lf 16040468655) (lf 8486529204579442917448) (lf 16040468655) (lf 16040468655)) (lf 130857454854310) (lf 954857688062918700)) (node (node (lf 2214731789) (lf 900814491527741484) (lf 2214731789) (lf 2214731789)) (node (lf 55530505150531) (lf 720652914045222924) (lf 55530505150531) (lf 55530505150531)) (lf 16040845503) (lf 126452897726560)) (node (node (lf 1269787) (lf 8053981238) (lf 1269787) (lf 1269787)) (node (lf 50033081294923) (lf 84672327663636) (lf 50033081294923) (lf 50033081294923)) (lf 3440961) (lf 954846689523925016)) (node (node (lf 2886000675) (lf 981894675969933376) (lf 2886000675) (lf 2886000675)) (node (lf 1745092) (lf 108862791794726) (lf 1745092) (lf 1745092)) (lf 3506553) (lf 954848888547180572))) (node (node (node (lf 581639) (lf 116556286296104) (lf 581639) (lf 581639)) (node (lf 11879694508) (lf 1026932873280389196) (lf 11879694508) (lf 11879694508)) (lf 15973834954) (lf 128649974464519)) (node (node (lf 1812127763) (lf 109955995090998) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 15570763893) (lf 125908377182403) (lf 125908377182403)) (lf 3195149) (lf 702645107438092312)) (node (node (lf 15944730714125) (lf 109957605818426) (lf 15944730714125) (lf 15944730714125)) (node (lf 44535388872717) (lf 1044926383081701398) (lf 44535388872717) (lf 44535388872717)) (lf 3490133) (lf 83570937561112)) (node (node (lf 88859811084653856798556166) (lf 963886874261880896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 52232909840411) (lf 13960151120) (lf 52232909840411) (lf 52232909840411)) (lf 702645113813434392) (lf 8633995046589074866204))) (node (node (node (lf 614411) (lf 128650377510952) (lf 614411) (lf 614411)) (node (lf 34638576050203) (lf 981902374564741206) (lf 34638576050203) (lf 34638576050203)) (lf 62129856716849) (lf 125351036977159)) (node (node (lf 1237015) (lf 126450682822710) (lf 1237015) (lf 1237015)) (node (lf 1630279) (lf 828750301493461000) (lf 1630279) (lf 1630279)) (lf 3490073) (lf 83569326489624)) (node (node (lf 6375612447) (lf 981901273039798330) (lf 6375612447) (lf 6375612447)) (node (lf 14027448523) (lf 1044942876024799258) (lf 14027448523) (lf 14027448523)) (lf 3424613) (lf 85769423487004)) (node (node (lf 95669055742090) (lf 119854821228608) (lf 95669055742090) (lf 95669055742090)) (node (lf 14967070935) (lf 130855172161606) (lf 14967070935) (lf 14967070935)) (lf 85770966990876) (lf 85769960816668))) (node (node (node (lf 1187979) (lf 1035922479140782124) (lf 1187979) (lf 1187979)) (node (lf 34638576148527) (lf 1035953265466703968) (lf 34638576148527) (lf 34638576148527)) (lf 8121147447) (lf 112159246516300)) (node (node (lf 1261025489527668744) (lf 117655261069366) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 40136939708425) (lf 15570370568) (lf 40136939708425) (lf 40136939708425)) (lf 3244331) (lf 83569326604312)) (node (node (lf 35736342732825) (lf 119854284357690) (lf 35736342732825) (lf 35736342732825)) (node (lf 114912791199888) (lf 7305676355290286866468) (lf 114912791199888) (lf 114912791199888)) (lf 3441009) (lf 1026906483658768412)) (node (node (lf 95119232770189) (lf 918844282663174216) (lf 95119232770189) (lf 95119232770189)) (lf 1603345245796859940) (lf 94567060045864) (lf 4295409704))))))
set_option maxRecDepth 524288 in
private def p20018 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31360bd836707d9310e2348486987b147c1434c35846a07da5f7c49708ce121a2a5c5330a951dc602f805d09dd16d624385b38b3215ca2d8c373068516be02d80590b5709bc0a4c1850291164e27d85490a57166424344ef87e210e226cc387078d01b60c584d900d9138625f852a87bb008403b433f87ba0f2a147c1730265039e0b3824f01cd006e050801b067e01ba0bcc17901d504ae095859309c100fe147803e89b312fc277400789b2001a2d4c4bb1879169661a818c8b47149424b459b88020b6a2c9c4d30191163625884728b07125c2bdc525050d13062d6855707cd10ee29a85ac8723016426042b187220ac204ec15b1885013602c809c8007056c001403980720132027c039009d10e6247843a886f123c21c43c5891e10da1e0c49107890b8e24883c08257016c095406f80b201ba0edc05d03b504b602d812c825f016c097406d80b201b201fc03f05c50b9601f82e4837f00f40df40e9807603a2073c03b01cd15e61b98340873b11e41ce439b88f20e6a130c49304c10f1e24883c6878712441e1426589260992131c49304c50e6623c83988aef2fbc3b843ff88ee0ffa1fdc47707f50ff623b83fc8ad3166c2c6455f8b3615a22acc59b0abd14c62d585a88a4f16ac29844e78b56139a253c593094d134e2c984d28977168c25d44a38b46128a292c5270a49145e29385168a0f149c28344eb8a4e13aa2abc5590aad15362ac854c8a7f156429f45358ab214d2274c55909d115d62c185748ad7160c2b545338b0614ca297c5830a5d15862c18560895316d4254456f8b6a15ba2b2c5b50ac9146628c857a8aa315442bc454f8aee153a279c57709e512962d284a489eb169427a44978b66125a2d6c5b1092d16a62d484968b4f169c24b45918b5e125a2c7c5ad092d11ce2c884728b13163c23944a98b1211ca003c4a9000d129e2538006894b129400344a38946001a625c0ad004230fa27dc49109f5014e0208052872701941c9407b80c201ea03cc06100f10cd603383348673019c19c41c3808a070a0e2c0450389078e03281e283bf01940ef41e180ca0782179c04705e503ae02180ea81df010c077407780c201da076c04301d9015602080548267018c09942f5808e0bd217bc04705ed0bc602382f098170a5c60544f189e2062a624c04302de0424075410182de010c08080ea820f02940838c4c8a0b160c2824c37814a313217cc04705f1302617683b889930104012805480fb132403e458b804a302227cc38517f91306260806e89b7161c293852505190cde0338336898f01f426380e8899b133403e425184a22ff2261c2bd081112ee261807c837b16ac2c58472800b00e40e480150099000e07b80a30396083c01c84bb0aa213e40de8005000630da25dc0390976136c62444c5800e01f426284a48a5b146429644c1989601f2083c107019112e628f828c813b00e404e806d009e12e426044fb871a0f541e141c1808a07020ecc05d03b1073e0e784fb0b39314e1368231051914462d585108a3f166428f44898912314624b85970b5616a227dc58309f5122e23a8387091512be257853e838308740e045478b56151a28dc4d709fd143e28785b50a3516662cd85988997132c03e45398b5614e2268c285096712cc287410789a2169425b40538166041c02944fd83b601f426284fc8973164c25c4c4d807a072c6264c4f8b6a143a626c013009912fe2d284be97fb11cc24b8bfd0b1130c62398c310ab5312e26185a309793126026800101cd311e033835f01353116622807c89af164c26b44c789ae164c2634c458992136407344d58b461352621c03b002a028c07b804d185f01f461784b4988301140e044e38aee138a27bc5a309ed30fe0208052898b16942624c3d89da063261dc0a71873062c03e8c2f09d930de073804d09aa168c25a4c35819213bc619c5a509a130c62da85888ae316ac2b84c2f8b46130a113c045044e070202bc04100ad160623184ad895a160209ac063026930b61bb83828a1b0b041cf44b189621432245c39b0a7e122c257c4af0b3d146e28d8286985711ec2434147824a051a614c19102ad306660c850e89571664255851f05090ec624082e1076112ce259851a984f0fa423c83850aaa14ec1cd4c25805606d2611c0d9074130861438255183f146c284c5b50a11307606983a09837039412a458d8b1a11ca29dc59b0a75137e25784de8a2b15342ac85148a8b16d42a24c198b6a165260bc3c3182b11cc2a4859b0b19304e29b85438b6a150a1c9c22303bd0ac61c383930562001c29485a309453046194834a8707121c1f3837d8b32166c2aa408786fa021c1c14c0f88f20e141cc4333852e0cca19dc06706c60a5c19d44d98aee1362606c4970abe166c2d64c0b808e0d8c1784c0981660104088805283330204047819483270664041819286c30d841c04c07816e0902199c06706c60cca602c497050a16a42d5851c980706cc0074c0187822ffe24b854517fb16d42d34bfb88ea12241fe8bf98b2e15762d5855c97ef125c28285830b5d2fd62488321078d2fce23a847d0915123623a848c97e311d423f848a8f2f2fc4133826f0f2d2fc63d6826b12652fbe137827111311dc63d6826d0ee12fb611a846497d7124c13a826704c12fa624883d5071a0f02243c475090d2f9e1b883771475) (ReplayFast.packedGroup 6 0x20402282e507022e845858b8a969f0bfc18082fb012602041c08bd09667023c04084a495f3000c5998b39008e010457c8bbd04962c2c5c44b39808e01145cf4b33808e2cc457e82fb196a2c8e1808b32961707243064b058952165257ec04115a92bbe0bd811487d7010457843b195de2baa001c09301020bec0018381000a010457d4379881210c2001c3b106f2001417d8afd091a167c2ab83eb0496000a00ac3ef07f5000e051809301220204022804317c20e045a48ba1171603dc00a81c9033600e425a84f7000609045d84003808a2e840218b49041e000c5e581be95fb0ec41bc800505f6024c040804507022e841258b8b0392184a2edc0431692023c04080f101ee065c5bb459b808e2f7226ec38117c50ec600282fb196a2cca1bcc00505f6024c0408381177d0b9600680090b35001602382e5177a0b941bc84dd076200142ed449d893a2d3c09f8b0a893b050c09c8b04800b03c418182fb008e0114021800d00122bf45ee8bcd168e2e7c59880bb07420b6c2008b89000a12d426a80e7093a2f222edc3b11972137418182e5008e010c5a38b3101ea0e842ee85d30ba212be24684af181d0ec60478081076212960868196876332e426e85db15fa0bec1bb836f05ca011c5ee8303179a2c8c5ba80c3001a00241d882db01a617e40c284a48763011c02282cd09321a3421283b09647011c0228b9f001a002416c84011712072430345db89ba0ddc5bc85da95b7023c04081968d33011c0218b3901ea2c8a296c329087d137617283898082011c57c436980ea0d42172c36906ee0c0417e86bd091a165c2cf85390aae2e445ed868d181e0e741cc83e907160e241c3869909ba03cc17285da89bb1a54021804107be2b6a172c0f105f6056c07484dd0a5a0b94206842e97b72e441bb836f0d060bf418082fb00822bdc166843097230c0435bc04115fd129632e83770cd9013e252804e87631adc34a83850762304c1bf40e3996e1822070c0e301c2131257ec04700822bf41808bda96f3011c0218301168e03dc5ba4ae7808e01140208ae716f207345c84be5838e07245764bcb808e010c5a48bd9049e10445e5849f17c932e60238043077132de34481bb0c4d2f86049808107022f8265ac08101260e02577c1c715dd32ce0488081048130860d7840882c7011c022842082c305840b18c209963307c1434caf86460cfa656c0ad00a932ae0c48c3d091932a62c885750789329e2cb855d07f5305e2488125182d008e0118056994b0a9c651c3f107f5328615283fa993f0a9c6344c9d86520d3a29ac5350ac531b62028403006631b264dc5910a660d1221dc43b0af1326622483f30789325e03a8204992b0ae4165800e9927019c0328442992315642bf4c8f85360e8a18bc2c7062d32362138402983706941ff4b5b87de11dc5fe4b5786e613025a6cc7d07d12cbe2c48b278a7e0e62592c53f0b112c862988b1f8b2e123258ec4930c612c5662c83e8960301840328b009623018403180d902a91a6e23f863188ea12222fec32105c5178e0338063079d097e2428c1a82770e1c1cd41018c62097c080813b011203ac077808b05021a6c2f185fc8d3717f403183d10d3604945ab45e3821204142f1463184be04ec31882750ce92c262c884ad08c1144e2ba85128b0316042c84b078b222c0e2b083fa960306bc10344cb892609a4265462b87e20ff22f9c4930995178e030806316022c0a12fc08901de0f44080813b01be2c942f1862b0be6097c1398c8e84bf2c24583806100ca097c588813f164d2c260308b1d165e04fc58a4b0196022c8409f8b08963b018c5ad45e98a22142a2f1cb25020204ec2f4808900fe06542f145e988fe037c58e85e904ea323258ec125160f2c745834b0396062d3258ecc491639178e2f18125160f01840318b07163d323e23f8c8d84aa121c5a8c4b10b412c1e5a88143160d2c96044808b05022c925acc38106992c9604480eb020a2c9409d43d180ce018c1e84b2580ca018c5ac8ba704be2ee2080c06100c62c940808154964b0224075806100c603440a745e5895e0e6a09dc13b0bca022407580d10276179431ac06100c6055209dc635164a04ea62ecc5d0b1d2cae6358398827701840318b59162604ec5b84b258c6a040458ec06100c62caa586c475090e165c31ec55d0a6211b41fe4635811203ac08281090c6a2c340c2863c96072c740a18b02960304e409d8b00961b01846468b25027e2c32646c06316a10f461ef83d096572cac5ac813f1625132e0e985a7189e0982106c05d041a132a0bac1750265322e1f88bfa99130ffc5fccbf9090d321e136828698ff010c63f4c5188ea2fc41368c50990b09b411a8c049907118c640c4ad0b3931fe02383ba98fb155c2d644a5894a12da263c03b098d31ee04c81c498e70d8c6394c7982ea090e1118280847f090c042823e98ef01d40ab47898f1209bc4924c7587de0ff21bfc385073502c6058837e98e70a5c17942dd8ab215ca16ac2d500160b72638c591095a1192637c02d069231b614a82d698d714fc2d64c698a7215741fd84710731319e16683a498cb16442ba843898c70ca41e544e989d216b2630c37d090d317e29f859f090d317629d839a98b7165c2434c598aa6155429c8599073611ac2434c5788ea14c262ac39b0732030c14d815706a2)) (q (ReplayFast.packedGroup 6 0x2e2e1b98b898466066a5c3c26d1641160611a858096ff15141e145858aae16125bcc37306de26a25bbc37306de282a5bacc9508052db611a846296cf0a6c35144078596101a5b1c2a3181d2c5e1b383d307cd14a608f8b16894f10740ecc229188106760ce84a709fe0762159c4a30a520aca5b0c189051914f61c3832105460dbc1cc83410a6614f25acc47f16b12d7608f814e96b3317c02c4b55870e0f0a5a9c38717e92d3e23586a2969311fc23d88de949b12442478a4c968f08cc6384b3d84620a12046c06100ce01fc0468b5896730e1435145cd8006173259ac3f3089210da599c3d514d923660c88157015a045219dc47f08fa23620a9c19702a5025e19d8337012e0ef2057c15102aa02bc0cb4b318b422fba595c5a70a8a2fd2593c0d3074d2c8e08f83c6962f05ec0a84b0b8a622c1e28e828c95fb03ac1de4afb86de0f9a57cc033005e0e9257bc23118092bd65fc8ca28ac7158c6514aed854e32942b1cb270ac52b761c38adb870a297a568c2a90d451e261548c688e6f06945fd46cf870a12a233fc67f0ac51ade1f7847b17f51a8e23c8b2a8d3b00ac03d4699830a160a348c22b04051a160e382848cff14fc1ce4645819a08222edc0690411175e154800c866b31ac1ce4319852e0d8c19a43138626009c18c45c1891e0fc42decc0d07f916ee24783f1195116d60c2817f0e6d0b9617287a68b4b061436745a398c20fa22cdc0030c8915ee28a8264812f025c075448988fa12222b9c21b03c5150626a848c8a570ddc230452385860da225cc4b9090d13de14d84f586ce0da226ec18f013513562cb859f0a72155c62a44c78a7e158a25fc47b0b6a326225bc2c3191912d6274814a894b0fbc583442d86ee004a1fccc690b2d0f96176817687bb317c1ce43af8b460a221cac3ed06fb0df424643918ad215cc21c43898af615021a9c185069330f45f841b185a206c42044301830a004a16ec2dd07f90bfe10d824085cb0604391421788ee085a16dc47d0a550b6611081e285af0c2c212842a843b06144fb4217891e0fc4632414784d6051a026c0110099083e0108cac83e308840ef41bf86e60f9a0d5c57d08c506a60d28c7483371194640848c82ef0f7c1da413387be0f32083c78904ce09ac3cf40e784ce09ac3d040cd815a0f72050c1770265027e0508359072101de193843e80db08740e2400d88f60fbc65384868007024c040804305f60034001806d06020e045a4406d8086010456c4059870e0e62009cc7d07d9001604f806c8007003402c8005000603d418080130176030c0478081008a010c02085dd022a1a145d08195026e32cc0838bb080b30bec0498081070232e4006800506020bfc5e880451742137400180c305f601641d683af090e167c1d0855705ca2e2c0e483e70c190166001800501ea003418080c30086010434885d3091a04542cf817b0aae0fb2002c07700b20bec65a80410006030c021811515c22bec00285d680b300343428003017601dc0208afb06aa0244047805905022bd202cc041011e02040ca8059008a2ba401b8217049e059c62280ab19662bb202cc05900b62b440a68adc81970a341f680a58aae148a03bc041000603cc570806f81e22b6a02fc4d701d1003602f804707ca2ebc17d834900060e240098047001a00241a980f5017601bc2cd8b390396083c61b84b5096e13dc61984f5019a2e240cd81bf081a01dc16d83f9035501de03b82cd085901de040800d001201dc16b8137019501be0238bdd06a602ec07a80a500260bec0238b39039630dc25a84b709aa12fc61984f5019a2e2458b819b001a002403781f1067a06a41fc82d880df011c03784a503ca07ac073839316fd033617283950199039e0238043167a2e1c05d80e686930e2402386850691127611a826d05190f960488c0686932f341818bd880bf011c02f834919662db21a4c0030712017c02380c3008a2d9c0e586990082010c08a85c081970e54065405f869200141c4805f000603e4051801306a602ec0ad85a486a7011c0218b4686931a140238bd880bf1a14001808f008e04dc09c805f02662d8a02fc003026e0e24181805f011e04ca02fc139026e03e40518047010201140218037001212745a98b3516ba01dc0ad834916c232cc02f835316aa30dc1078c2e800b0f9400244a583e201ba1f5c59d091902760e98bea8007000c659868507d61a7404e8389011e0204252867e813b0fac26380471672010c5ec8baf168e0d5c0e5820f04962e245998b7507ca16f404e44c787a631fc022804306022e845a48bb10bb600e61ad803702d20eb42dd8001814a072c10784bb098e12d400080388d3b011c57e8b2316611a1617d8cb487d7011c1f58bbd06022efa26ec4dd0d6d19fe1e98c7f008601045708afb15b20f941d6869089bb0c045f143ab8c2208d430142e18ca208d4346400395f2000c3568047008a0eac18082e10d3e32e4348847d090e16742568425088e118435443ab89ba2be400186ad08ea010c0208ad9153a0e7c170869f19721a441d583af090e0a6c02380450b2e16742978305084a115435486a3037a0dc41f8867f059a1a72170c2e119721a4226ecaf905f6024c040804109ba1a1457b82fd07022bea342c0030d5a1a1414d848d0b2e14e41ce44dd80062be417d809301020c045a784dd0126) (ReplayFast.packedGroup 6 0x34943b382670ec9349613682690f05348e138826b110933260238cc8866b11e419a4575892615d2690c93f031224820b8c171032a02141404d1f83a62cd22b6c58f08da0fea274cae50ada2fd20a3c26b09d2051a68ec19316e112ce13a8beb09660a2203bc1df03c2089403b4d1b804a015a68cc37308c1073e2438239039d345e15483fa859f0b3c1d24407884e101a68ac0c315dd344e24680fb09be167a210c2ed084134460258af2954309bc133878c953f119c5e445fd917622bc1b988a0896b2a7c55084b48a970c842a585fc81ef03dc5b8421f995e087c22e83a787be318a160c2c1074d334e14d8cd287330e1415483989a1f0ca42214ca1892211e465041eb88920fcc0f5416b86ae05ac25d4c7b810a3102178c29305e10bce02a8c7b05e500fe17e803e89a3099c268443d887a107a5cdc42706f12e162478491092625f2179c00b05e5032e13780ca860309bc180482d970a2e6c0e48af28d7f1afc416818903021d3a416c82d02fe1d6235fc6df0db2061435f4d0d84de099c3c24027804e0152685c0d10c6917ce13382750be534261b983ec983309a40e9823509a116ee5f88c1917d50ebe13383ae8a0703541d0406180c20194103444588ee16ea21bc06700ca11120f5c1eb03a610dc2814d07989e2faa682c26b0926061458541218242048c2624ccf811a0b0c6674d03891e14c2680c48f0c6133fe138853099fb0aa4651456d896215b267dc25d0785147e28f8c2a986330c41fd410982120eda67cc41f084a0bb42184bf589062fd267bc45508811a46133827517d60a140e8869099eb09d4679c49304ce3012272c22b09c902861e780a1079507ae13481ea98b731a462d4cf1844e1092677c493194b09ac3184b9588aa107203dc02900f52df60d784048e7b1cfc36f873d091a16842928b7d0e421bfc3888b8384ce02b25bec2390e410b36166839e95d7115420f4ae58376094a1d8caeb07622b92575caeb039607245c14aeb96fa07345ca4079838e2baa010c02100f12fe65fc8ca48bfb0e342fe4ced864a0a62266c15d015213320f1c22503c533ae24181bb0d5113465f5827509a133a65c28bab038e2e6a366c4790a6103de57880f716850d8e253842085f31f6436681890f5108861108c4082df31040128085187d02be057816f02a10a5e1b1829705f1338e1ae835907cd00f601d803d04ad001e12b8ce30076001a673c329079d08a611481c488d311dc586846908ce16f2672c0d507450ef607583bc99c7094c12b816701d11a7e19883ca8aeb09ac29844e587e215842ba869f07f90526135814904ea1394670cc4f04c5337e23a826f16410d1e0198ae081630d1c0584cdd87be0f2a28ac5150785004e249818104d6004a619cc0f0d5a0fb25dbc04700860eec31440bb81760e3c1d94ae7824a13ea356c29b062b0d9c18a460d808e010c1ef83bc8823104430645e58bca121a354c27504a51a7e61981a103a2080a208c411088e1aa466e86ac8cbb08ac0d081c715cd10460228047084a1aa432e869f010202441208239008a2e4c11c8047175e10445db4cdd8cba123411c8c82991b0b1c646434f80ea0d3a070c03b01c1058623b8b4c82b305640b04cdb804a003a66cc4770a6118f623b863c973f2e7c2434cd79742201a66ac2391809334e0d083fe99a306141f4407f888207c4212406380c6018403f4ccf80c2019c1a740ad84ea0a1203cc0ad00f105b60b68134999b04241dd41f5935e0a8c4ce41eb83a607d20f3c1e70509054e15f83a481132e9c5d481eb162501fe03f808902a52b860338ae0985303446144ccb84d218c2075c17301d52b8614a800e86730ce414a840881f32b8456c80f916752b8607980f515c12cf61368b3c98bf2bc45d481cb17310d2e192834a95b70cc421f456f98be2b6c527413182620f3221bc56f086d3326149800e998f06246294001807a0002662c36f07d9330e12c824c998309d41338348997f03641264cbd8262063c0a84cbb95e62eac0e58b9a996f055c0aa818f026932d60d78208869b01d41a64cad81a2093258cc98117d6241a26ec19109b9013657f804d1631329e1b78ca6956b2ad46384ca9843e0902653c2a317a132861c38b7e82f30ee40bc83b499330fc46504c9188622f0a21cc1d1063a10e21e2c3f1078932060728b42939f0e1c1c289ce98fb11dc5904c65855231925bfcb7f0b4d31ae6188c7498cb0a9c50049f9855227e2630cc7513e127e615389f889f3121427c4c5f870e0e3452541ed889207b2244c475091131560348156812f0d9404b4b2b891e2caa622c47f0e6d0aee15d83a48e6f0fc439b41ef83de0ff22e0c6cf0ab50fae2a28b5483df15841f541ed88ee07b429885a70b8215f42b7846303ce30ca0f6c1ef0afa15742b8862b03da30ca4ffc2a9054e27fa2a5c54b068130f60398156986f0fbc0de42dd86e6004a0f7c3f108c607a40f782dd18652d8611a826d16c130ce1f88436981b123c6068ca289b7136c232452184da08d45f68521050930be6488464916f08e445b4c1387e6120c2248bf58376104a5f7c1bb15492f86061839c97b70f541f44bd9911e06944154bcd88ee17022b1c2a90ac52f2e0dd8b92979311d45904521895a14822c9c47d0b252e8611c819a970f11d45c34b9f990211925c8c235046620aa1b2c365066d))) (q (q (ReplayFast.packedGroup 6 0xdf41f44039800204340bd84110c5e011c0208bf30b2e167c29c8557074230cc31340019972023c07b8081032e01bc00085d10bba00dc2e98bf30b2e14442e1803901b2054408f85c501f3099c366403980de03dc2ee84110ba62fcc2cf855708fa00dc2df81850072334207bc08f0102065408d409387de2c0a000c00100de177402180410126034408c4093800201bc2ee81990235000600084108073011c0cc8b6f00862cdc1d68038800300dc04980f7000203e41058629090e1684292863b04ce09d4143403980de00dc0238045008601040cc85ef166e2dbc5b28adf04de00e425c40f9808e010c1dd810b07a6030c58a400181ee024c01b806f011e02040238045008601042db81970b862cdc5b78b6515be11fc5f8824f0b4616841ad81690a4a000414540f7812600dc037817b030a03e408d85c308fe171413380f681f3010c02085d30bde0344089409380de0244047804300822fcc1c285970a720e6c06180f902f6044c2e18b430502024a07ccbf30b2e14e4607829b0b3e155c07c804700820c541f640f78c1a1754248863080df01bc07b422783421a2430f86b7035e1a1a07cc22701f10c46127834881ef010c02080f681f3010c02080f88237010c020811a844f023c0408227032d0bf606c83a4844f023c0408195832a034408540f9823603dc2e64093977201141278b98806f19b465c8037082219c432b847d090e167c2ab81bf0c96165c29c859b00860104286865101f20e142f28d150b4500de3388047008a00dc33281630cd2024c0c5c4470849058e023804508aa1092049c0370cca166c04984270cc2180c1e983f1044e0114021804108fa2fec64181cd038e19741d68ad6812700dc0b18664806f104404984490cd2113c1ae844708f6121c2cf85570b2e14e429383d3008e010c17e80f10776195c1ea83d90cb614b4243859f0aae165c23a85b9006e192c6848373173e029c25d84ed031615d431942fd87a6172463f865707aa196c07c83cb18c60c7432585791a120a6c0c083a501b2179a07cc657011e02040cb85c90086010432880f906fd024e1e98093044f31fc32b4093881a089c23d84870b3a12b42088091012611741e98d1907aa192c631865a844f0f4c02380430776089c32b42b387ea0aca113c04700862f7c1d68b4a84270734574420d88ee1292105c47d08fe18a2102c26904d61dca0ecc85510c2211441b884b06aa20ea085c0410215071601981b482df10fc221822503bd059e0b3893706e6251a0b3c36f06ee2562085c04302310156225836b08c100ee13a8ae516a230aa012c02500760152081cbd517ba0bf45f1403b8076070a045c47708f22952029c239046a1d2a01dc2450116106418880530442070462082270416103401d8bbf1772059c5e28ba906b2117c0558451174e154410640538386014c045c02500820764620808b08361072029c053038504061c689c0819b09ac3ed40538492014c0b780cd0b162d0a066c245022d014e0128427036a10640b781c50622084c0208053044e040c085822103823104080800f0882025404c80ef05320ed410280cd1a260cdc1a5c3c902a10336066834b177e2e145dc8c7b178a117c5d44c7b8f2e2f24270c91f13ee09d44cb441b85d2003a184c3e30941084e187821285e7218c3fe82351069084e0ec81c306121072085c10b02dd067e0cf821303b50716186841b05e602140e2403f807e138400d4b1798222c5c63145b3985616cc59a405598f6015205cc0b9070119fe154867f1a2d0b0e161842e9937349c1434c5d824a143a612c1250d992c6e23b857495b332c467545e98d9a17a46754ad588ee30323edc38709263172287c2750a1e1b32264c4770d3102ce05984c88f631d8411c87ec8a2b0aa44c7410f824a0e1c28a8262820b1ec4082810f15b11ec658d810b15a91cee2498bc88d9b09d413143358d9a154c23c82a306de0cd41f6814319351b260c4817f0f1d16961ef8133051e0eda2a5c5a513ca1f6c0bf873a843b2a3410e87ec86bf1b243cd81890f610b6616c81e3083d0d561ea836f0a9507fe19280a080f3073403c403f86aa00fa0b9c1ff184902c61af80b0826b05cc09a42d785ae10c266dc04119b52cbe23c8b2e966311d459841ed891e07b269bc2930749344e188830f06d107e61f781f88b4b16940c081890f5516962d2872498b711dc68243af89260eba5a7c2a918b50e565a7863085070a0c1ca43f987f21232117c22f089e118a065c18501952c2e115836708c9131e1f78399098e345a2a1c47718e1141613a825e89e311dc11c8b0a85670fbc1fb82b281cb039468944d389062b921d9c47b0c6107e669b8c0e82b714140fc40c989f604f45ed40bb870a11f424385a30b2e16542cf85390a86155c1bf8c0f076602ec1f3801d02b603cc06480a909a613c269dc47918b92dfe0928b7e9907320c2434be185362f8266ac26f19a934e6137858e9a6f131c1fd4af984ce18c21f0caf9036904c61f0813097ef09c40358bf703f134d622a843e9a6711dc23c8a0489fb06bc661405d80ba13f2698c1bb1a5f039412b4d2d824a098a695c54d0a8e16b42a9814507d134a60d086b69a4f307c1294d2584e6128226dc18509b52fd624981bc946315fc2af8bf493ff27fc50582a5146111ce1f7848108e508a620c82288ecb) (ReplayFast.packedGroup 6 0x2fac0e8869b19ee28a2047c0a5092e145c4758d3508aa110418e81d1011e0f4c250827304c105b61c3826704d6082c4d588d30f3611fc03a816d09aa26820b4c387014a0fbc0b48483037a2ff42cb816d84ce121c4d54169814a234c0b488ec82c7029449e8949070e2c844908d0d04da21c403a8541127d053e5088941134623a45118a25014a11fc13a8c85113a121c13385970b421444292826304c20a1409281d10456325c3d9412983762e8a093c127140224dc0528bc904ce2662093c1631a6602940a78a03127219e45048a0b0cee28144cd832104ce169c6068217088a1514627829f055a075c0ea8447089605b409383c107a634941314127824e04a4262416d86ea08f4638414f9a66058c0b6814f0552062c50a8c0d04ce267a0c5cd3302c605b40a7818b1a66029413385910b1e15842cc82a91946345c6218a2a83170e1c2b189a6829f28844d18a2314220c841c380a504ce2cac2c8858f0b5a047c09285330a76155c3d98a19027634242d880c302f601a40a7416d928a250449e83870ac5058e0f38197032a062c0b1819502da04d4154811f014a073c50989a5070e099c35141cf814a00540e7855b133e15140fc8387078626741e983b683cf10c40f342278f122c7a0f3cb9503730ccc69a41959282079c49c416382c60ccc0dc8a01126e065423d822713f506e60b183330372089e2188b94837306e45088a03142e175c50941b9814a089c0dc424b84ce266a113cd33014a0e1c1138a2d144e288c4ff83ef08f630c2113c42905aa05b415480a503ce021c5e983731342073c50d420b84d2099c44341e79292175c4a141cf84ce08320dcc939141a281c4cd816988f62be20b1c16302d1066613483b282d334d40b48197940224dc4fd847b032b029457c899882d334d421482d5014a05a449e8a111406284c4fc8bc716be097410641699a6a10a416a816d1a6a05a449c818b941a281c23d80a515f2266a0b4c2a902d2126421f416d9282289450f847b014a2be44d1416997ae2f3c1df8b5e82c7126c21f411b85521292027c185009d042e1548ac281ef10bc63640e3941a319451240b780021a7c00740a5892624840528493101e05ec24980b71a421c2a05bc0b701a21244249893d016e055c0348949091e251424a8b310a0e24fc4a38ba10472059c63b8d0f10e207440fb40b7892624fc2498785030a029624989471292119c24a84b90472203a051c55319a1013e1f6858517d9005e00b80a3009d02460b68156811f1244600403f875a00fa040c00101ae003a037c0b705fd0136233846f0bc9011e1c28d3a808b0e145fa401980320012021c3d504d62dfa020c26b021d00e60dc827f04a5000e2248b6c800300040018258806f09b413a81e717d5002623d80388007000c00480370cf900e62248c82806f0024001867b006e000c00486250c0a2fc411c85a10a4a2e0c31b40098072013402081a10012010c23f81af008a0b1c03780f6808b00dc02380450c121a3405281cf1906038c223842708450026020804d0002092c00483a10d1d0026020800104960e84004406f964e0662004c03908fe00dc0048041036a07940268047008a182434682390236089a020c08f009a0244040824100de011c022804107620c5c304406f81220204120808f021601bc0268039006e011421380f70d1a17ac304868f01c608e4137847f154e18c2089c29b073d023e04880810482042c037804d007200dc0228041008611d423f84870b2e03dc2f5860904de340c1d881630d15010e085804d00860104047868e82170664037c04d00de3074347406f80de013401c8037183a18e45f8826704ea12aa052c2e10c3d01be0268037183a182411c868c809b00e4052810b009a11fc24385a10a4a165c288803700de0eac30086910bfd01be2d085250b2e144401b8239046219043488620809b068401c810b08fe00dc052806f026e03c4001804117e2165c20881130c2208c431081af0d62322c3c486bb0d0601d4026816382c610aa089c1a1006e08d411c85ff035e183c2348c890f120a0c14d84f50c0d042e08580a4821b01d410440a5821a01bc01c8091010209040688037008e01140218041022a05ec2088baf17262d041d6824f07d20294145410d8086044c34b810d18121ae2086c113021a00e2089c03908fe01bc0898695031605a4349418b807211fc24385950a1200e401b860b19d618ea0b4c047008a046e0c58c82822711fc023804307760f4c02180410822168c0688aee80df00e40238043008201bc23f8113023605a42f783bb07a618342f8841116b21ab41c14169806e09bc0488081008a010c5f885a10a4a0a141208b93049e2d0208dc06f00722fc42d085250b2e0e14089847f08f232cc01b8047008a010c5d78b93156e2d0412783ad175a0a140de8bb304de103c24f84250bed044e0378039006e044c208803704de0114021818503322da41888b3a8227177c11c85f8821b024404080450c2609045e5410b8d7a00dc11c861280df00e423c8cb30bf61af43098037047201140218b93156e2d041278cd4807300e40218041022a030c037862701ef0104021808f81aa0452037c06f06fe14fc2cf8bf30c5d01be01c80370822010c0208bb707a60454061862f01aa189c62c8cd101a2178201cc41102f600e45db83d30c5e)) (q (ReplayFast.packedGroup 6 0x11d4045405b80b604822dbc49316fd15b623b856c828f124c0a344e9890613a2259c267096511ce23b84728b370974040458b875206fa21cc21708720d3a20dc7a70d9606243eb436b80620372073c0e706d6106a2c2cbf908d62bb21d1c26d04ce1ba2181c303111609a4492430384da099c43a40ff892a09bc13386c90f1e1dd4246847f0b3e2bd426f855705360fb418183a3018603fa24ac49504de099c36242718d8e09c4375457b8eee09c4433457987e21b3a0cdc267130e139438a822718d206240cd895689eb099c2ae89710e1e25744b68ca303121e2414d83ed09ea25322adc8bd04d61dda24ac6c704d61c22227c7a504d624aa20dc0e7124d039613782670eea1e2c36286c90836039219dc33b090e1654284859707d60d5424a847515ea0fc414d82fd0ab6113c13489250d9e249a227c475089e2234022886e8ab70d5419d8af505360bf41f884870b2a14241f5849508ea09b4133844f0d9e21da2aac551112e09a4498455184da099c44045378a6e225c13887aa8a6f09b4137876e867711f423f833b04ce2312299c4ab169e041a276c9b904ce255a272c96704ce2722255c4ab124609ac3ce44dd896a24c413587aa897725a413389ca894b121c2cb855d15ea327c64c84a504ce26b225ac26f04ce1e52255c26f04ce1e1a026cbc9009a2932253cb851791129615382a51295127e66982fc893729e44ee890512fe0ec4454448b85760b3a228c38d17e90b3e06d82cf001d113e44588751146141437643bd85da0ef2222c101137d10ce219879104de24b2219c26704d61e9a214c2e9056a33b2211c2ed02f1108623f8800880f06cc203441f86c61076174800e879b116c20f43bd87be0ef41e6441b81860e9220cc47d08fe23fa208c2ed094e1082207c97907aa25ba1bac37504da099c43f43bb8926123c40f437d87760df21f3c631078711ec1f34395872a0f0c3d3440d881a1db413687a8881b09bc1388894880709a449542c985fa0ade16482b7001d0fd60988afc8103020412643eb87d609b4133886487d722f4134886687d306141d743e788fa11fc47e43c9857e036a1e1c27111250f061e0826704da220a1e0c89904d224ca1dfc493091e264a1ddc26704da21f21d8c1d30b750eae249848f110100860108156805f0af4201402b805600bc0ab439b84fe055a1afc74f101a049441542f98926123c498411985f205fc0c28738822f0d7c3cd876918a61d42059c1190166045a1cac26d04de1daa1c8c38515a10df6449826912590dd644a8269125d0d563b2835504d609c4437434389260d0a1b5c26f0f150d7614d8c0e86b709b443d40db81b6003a1aac26f0ec90d1e0408156841f124c1074343891e262a11ec18504790cde079848a841f09a466c40eb81d60f320a8c433068503ae07583b6826b05441078135022907e60fc843e82d3074c0b44317830a0c5603584b4839f0f541c68c16832b074c1c8416986420e34092857b078d02960928592811f05a44d18477011e07540528b21135505a604781cf08ee06544a48a2d143a05a43da4195811e07540ca41cf811e07540e7431188622dca0b4c1691a09075668681d512410bfe22a84a0812302440aa42e196160da20c7c275031232c412f411d823a04640c780ee85b701d465b42c783a61342105c20b124209b443840af81d602ba047cc23011d00060008b7485170004623428180020d1a13fc00109b9098e0008ae084c3000464a425d8002300a04dc0010135003e000800e849f061424e424b84de05fc146423d97b60b6c2aa41f9981610920ebc31902ed0756133826b0f3505b608f813281c70fbc2408c6a817326641cc899c811f05b40478d3301c602e45168a0d014a26ac1338a1d0a62163c24b85530a76141c0ea83d307be283c5a683e719a20dfc607817b06ce1ed4061829b02ae304463b80691456227c0e98c3483ab23b413380a50b4e313c366811f0799065e0e8822b192d02e604780e302da02e41ef819504ce082c135899b134226743cd818b870a11f403a84d5090d02e60b680b90496065205cc08f02da065c071819504ce082c13589a10f36123403a859709aa1574634847105360f2c1fe83690646068405c820881c705b469980a501c628344cd82671641038e0cb816d014a075413380e3145a27fc1ca40e382da099c0478d33014a163c29d818b1402038c50e843b07320c7466e8a0e83ab266411389aa832f268c0ea816d924225044a3894902da065c45f419b853613d41f641979272029423f84870b2e24fc3188c6918a2343414d887106d20d9c141819a82db25044a48939044e24da0b1c3f31649050603a834f02aa0c74591413d87aa050409d8c270a6e04f41f54141828234ac5aa414f84ea1a62093c12519c1023e047899b1a6624e40cb8a0c811f058c0478a17133e053c473408f9a66049c047816303ae07e40b68a2b179a06844d580a5092e145c476827517d61b3426581d1024a227c3da821780ea081a0fcc12702c605b40c5cd330315079e25684e508c5075e4d181d584ce073e0528bc91449058e0938d3302c5023e0938d3302c6023c50b899f032f099c0c5414f84ce029434d408f9a66049c0a7808f02c506560528bc8831702945904169847220da047c387014a05a40b68531092e165c28b808f03162fc44d5418b814a) (q (ReplayFast.packedGroup 6 0xd9c29182930563109c5e142938e720dcc396425b88fe121c2ce84ad091e1b7c12d8465050618c212dc36706e60ddc36e85230db503f6070804b04b21b6407e823f0dd608ee1198ba881fb012c2e585c70db2038409b802908fe121c2cf85570b3a12b439080fd08ca1184116823b0896069e1f6838302be30e207ec36706e60ddc38e85230e350386025802908fe121c2cb85110e4e0384379809d0e2d0386393847f090e168429285970a2206bc3488716809700a412c80e1009608fc07e81a7049708e45d441a781c200a4025847f0bae340207ec3c1097d012e23f84870b4214942cb851104b22c040d784fd1842166c34880d705260ae402b817915e2171440a804b12750386070802908fe121c2ce84ad0b2e123c12c80fd047e03fc0c381a700c6166c0f481cd85de05e20d3c2590b8a2ea4119888c830f1fcc665880c81ff0f0468040fd84b203f45808c210b360a4c0bc40fd88fe09642e289bf035e174a07dc10d00df01bc10b40e5884e1042070c02904b2037617e8b11057e166a026c4870b2e1574651829b0c5606841f885710c1210e444c402988fe0134014848f092a18c2014c259009a064c01485b904b2096c23f84870b4214942cf84df0b3a12b42cb85710aba123c3158ca30ee2068c0d081a701ca037411c8ba10496118c226844b0d36099c0838cc30d921e3c15080c306f6038407d40e584b211fc24385970aba18ac651829b04b61684292859d0ad6123c06e82391826092c07285ff0d920a32072c26701ca1e4c07f8423011d03763cb869a8053096402681930b72013423f84870b2e1574247862b034203f431883551986037401482070ae6082207ec259009a096c23f8487091e165c2ae862b0342097c0d381a30ae21dc465183f1030e03f4661808f0862008c6884187891e315a07ec1a108fe121c2cf855709be16742568597091e11d42278cc3018606f414880fd0a1a12aa07ecd1906e63424226844b08ca061c07081cd01f9097e3cb8bc884b7064c35f8b70809b11fc24385950a12165c2ae848f04b2097c026825b05620cec31882670e250cee23f84870b2e15c4247833b0ba20e8c34d433b88fe121c2d085250c1608e45d08b830e220dcc38642b1891e18c413386d684b72c4465f82fd024207140d081ad086218ac3898cc906c61b846758740809b096464880af0c0e097c23f84870b2a14242cb85710aba123c12c847505f60ef42ea83f10c56328c3b88737034606840d3829b1986030c01e833b037a17ec19e82b100c602041738299063a0c94277849b10f2013412d823919e50ef6057860704be0ef427a80630c1e2e841b38369056a0b14007460f95060624660898c89eb11fc24385a10a4a123c27a823917422e0c4a98373130513d65e4826713190ef623f84870b3e155c2ca859d0ad6165c2b885390aba123c23a862b0ba2068466180c30c1608e45d08c130c1e2d3c2bc813b0c6213d41338955077a253a307c47519ea18364a5837312c1182e5e480f584ce12ec5a78958815f096465f80d90242346c057843115e62d1407a8b2c8c0f097c24786070bae1a6a303c47f0c0e21340c48cc11035181e24385970ae2123c2e8863104ce0cde40982ed969e204212fc47f090e167425685970aba0964303825f0e461c9c3158ca30e6e068414d86eb197e0b8438f8b4f0e39097e12c8c9104b211fc303848f04be179c090847f090e16742b585970aba11d41f8862b0e6e06842fb88990c3a222c437808118262fd444a838708522f6212fc259024211fc30384870b3a15ac17689ed13c2271460989e9066e097c4da433793c201d426a8387070a276c1de89d284bf197c331847f090e167c2ab85950a1216742568d19037e3424223844d08960f4c0af818700fa153c250827304be095419b83da85db048423f84870b3a15ac2cb85710aba18ac2e881a11986030c3048c130c16183417689c28c1b121c2cb8539169e04ec4db83bd13610bb62cf85570b3a12b44d689c71a3206fc176844707a633c4250460b88fe17144df8b4f135d18264e58b4f1375181e24385970ae21574417862b034232fc2f8880d0ba2083c3f94605912206045b84603891e11d43a78cff0fe5180615f800e8baf099c13687f087631b5c1d886d28bab11fc24385a10a4a165c288837d0baa175c43e881b198e260a1a6c36904c60d320e2ccbf038a0bf22ffcbf10b4214942ca850908fe09d466086a9050a071c35f433b891e0cec34d45fb88fe123c2fc8b4f0bc21a6a2fcc48f06061a6a2fbc5f1034a222c5a788888b8b09642e245f1904e2d3c41242e185c204322f7c43911a917ae23f84870b4214942f5874513262a240c48cc08bd7154423f8b1d11021c545b089868b670be42aa86308337066c4c544bf891e1a6a0f4c48f08fe18c423f847507820c0c1ba83f3089212fc2d98463063a07a466e886f111e17a61c38bf48bcf0df431845e184ce09b443945df911209a449145dd863a33722ebc3b104ea32ac45645d58dde027438945d3849a3084061829b07b9174664583f115ea17360d0829b087117266288bc904ce21da2e2c0ed1901170e13782670ee916fe137826d0ec5065e2d98197001116e61728b708b6b1eb40c487dc88370b4c00742e5883616d417289e0831f099c0c742c984ce17a201dc47b0075048658882c88117) (ReplayFast.packedGroup 6 0x18c4000847f031a121c2cf85570b2a14242ce84ad026e002407880170172029c03a8541070a00f432c899d13aa015408040a7890e167c2ab859d095a04dc247800901e203fc105805506ee1184232818707da113405382330c32186c0d340b9801203c423f818d090e1674256859f0aae000400b85970a72149c05c80c3017626744d7836f198a0a8c0bd8c55068902ee243859f0aae167425685970a7204dc05d83d7025a2d8c326864913760406295837708ca11341f680fd814e069a05cc37f03ea0f7200bc137137e194c327899b01fa272a000c0170002274405c848f091102e600f804988062242000c47f091e18c400b8001096e11fc243859f0aae16742b5848f001203440248375030e304c07f40498a46313463b400188fe123c318801708fe0634243859d0ad6000400f8049003e177c2478187090e165c29c8137181e02ec15583d307b20f5405c892904d2223a05cc4870b3e155c2cb8527026e002407883cb063a03fc68485b11716001200fcb01035e098420440018caa00044e58827084e304c4e3401788fe06342478101002e007c24385970a7202e44e289d313462d8c4da40b98a7215740828585017104164d68c991335040623f84870b2e11d44e189d113c20e141f88bf51255005e23f818d091e005c00fc01f0c61033e03a8540803f121c2ca848f08ea007c1be83030af2012649382691119007e24385970ae2174403a89c513a60e142a0401785f6123c23f819b0c6211fc0c684870b3e155c2ce84ad0b2e14e42938137001203c423a8017138a274c1be89b50176303c1c281e505560f6449689ed17ea34241b98d19000a054200bc47f090e165c2ca848f08ea0fc425481b70af2040423f84870b2e1574651862b003e11d42478595036e15e41f881a109520e3c09b85710ee217c40d182910a1200f425184cf019e26b46228cad0b3e155c0788cbd01de005c02481050b1601320dbc9af0f1226fa00bc47f090e165c2ae8ca3091e11d41f885950c5612a41488509007a007c2b887710b3e155c09b8579071e26b425184cf019e013468481bf002e0ea4569419b81a200220c6cc1d001103f602a8377185a118423283ed07b203f2096c6430c8e26a44cc8b791a1234640df846502be338c07ec44d187500a623f888b138a1cdc4134009801200a4025c8e1119e099c39d4029801211fc24385a10a4a00a439286e300961bc459e82750e29012e00480290e4a1b8c02581e50bb211fc24385a10a4a165428485970a8e144409b871504ce09d407c8cc10d5216ec01c8255050a05640db81d103b602fc115823709fe140464b805d09ae138c279872f01d204b40c6831f17d100a60048029009709642a58d1c806f1fec01b881e805300a402580090bd502be59e88b7050902b63fd885f103e08d40564029809611fc24385a10a4a165c29c85110012096401480dd035e13f4610869101860a6c1ce89668053002402580fd0052066c0f7807508fe02bc4288a8108fe01d4057847f090e168429285970aba1a9454486a104722e8425c828519060d9c1ac827b06d2133414d8519002a114a0f7c47f107a296411c84b9031229420cdc19b06861a6a0cdc47f090e165c0f7824b0f12291411c84b9031228e2014c00908fe121c2cb855d04b200a207ec009009611fc24385970aba0964014800904ce167c2ab819b0b2d00a607e802910ad092e52881891982259a0f7c83d0f1220e2025c0090096225c11f8259001220cc11d89f2838b03740e240af8c6211bc2a0404b88fe002412c804b13d603740d785d31391012e00489f308fe121c2ce84ad0b2e157412c802913921e2463489b9053601d417081a113ca0ff423885408053127c65f4009891e00a402586f700122e1c37340098052012c37b86d5091e0964382800919be1b0a004c23900121c0c5d080af0e020ac437f83770df102be24685970ae215741f881ef1946068414d8cbf08721bf43c486fa8097012c014825904e202bc2478b87047e092c4354271809600a412c87ff10ce238c11f823a815f12342d0852510121fbc24e81891005012e057804b0052170c14940af809600a4247855b1791012e0148259091a165c29c804b01ba2c0427e8c210b36030c14d82bd0572021c1ce8bbf11ea2ddc477404b809600a405740fd997e04840d6808f0862015c68840af815e123c07e8bc9022f099c46540fd891a165c2b8855d091e0fc40f78ca303420a6c21c8bc904ce230c3c488c0809700a412c848d0096165c46e853901ba13f46108be111ad012e1f88259091a07bc2cb81a10aba15c46618cbf1946030c46b829b0cfe17ba014c48f08ea11fc2438599009600a407e81171a72123c62886c0822f11fc24782710c6100a60258259057e00a407e823f091e092c23f84870b42149435f849d19be1d2a014c2bf009600a407e8259047e11fc24385a10a4a16742b58597091e11d40c9860318260bf408b823b0c09045e08b87670f4a0ddc5c442fd85fa0cec2138bab16e608cc0c08890867733fc44a42fd8ece1ea4119842717550afe02580fd0aee0a4e2478bc881fb012c01480fd09fa0dac610425b82fe16d207ecb0109fa03861e48c20809700a412c804b01c203f412d823f04960ec212dc47f090e16742b5825904b6304c5d082930e7a0dcc1bb872b0b9e308415e859a8527))))) (q (q (q (ReplayFast.packedGroup 6 0x16742cf84ad0aae00144dc807509aa11c400b813b13d5005e2ae8c69002e0ff2002c3731a3234240df846519c608440af8c3a80030014000804d046e00a2000c48f0d3601341aa8009000200a423f804d183a123c2fc869b090e165c2b8855d08ea099c136837d0c2e2bd431580f5055e0a841c3838b10f217740ce404d809a04ec002404d800200a400480a70a06123c096869b08fe121c2ce826f04ce10cc3cb804d17f2079c224808f07ca1e4a053c005000211fc01484870b2a14242cb8511001202f403a80a701a2055408f80f9131a260c40d80b9174225e41bb80df011d029e23f84870b2e01d405e8c1d0a2203440aa811f01f2258a026c47f091e1a6c2198aa1070e04aa014c48f009a0514247847f0c62002400080050a060134014847f090e165c2ce84ad0092029c25b81e8828b11fc08240298052013400480010a06123c23f84870b2e167425685e717f2023c0c3814507ca07a20a2c55d08fe11d41f8862b188a2f642f4886e80530134004850300510136002804d027706bc2618b010362003a05dc15300b101360048001000a0134281812d009a11fc05d84331a0102ee026847f090e11d40958597070e169405d412d891e11fc0838630825711d4243859701eb0fc424781bc81771e8c2ba8928809b034431a804d035e01ba026c47f01a231dc0bd8c1d03ca03d405d804c817b121c2cb85710aba02f205dc197090e167c2ab85970ae217444f080bb13d20fb41f280fd86ee023a026c04d13d903d6243859d095a165c2ae89c513962bd431580178536005a06fc3df195e0edc1f280df04aa09cc250821f08ba089464b40bd87e22bd42e6862a817727844ed80b9870e033a024c04904ce0d6a030c2750d0a1aa2002c061000a123c34d847f04ce09b42f0887b036e0f02030c00517e2168429285970a22123c23f8061017206bc348863104de1e3c25581b70f2d02e6247847f0c62018423f81db0a6610ca030c001000a2fc42d085250b2e14e4288847f0012307403081af0022007c34884090536129c05c8059127a25fc4bb819b06e2253a05cc4bb0c1a066c4b04061891e1a6c0048001183a001423f826700c2254c13380f5007306dc4c1401d870e04ec02c8b5306420b8c00e80bd02ca04aa002c48f08fe0014082848f08fe18c423f8005091e00240008c1d0072061c243859d0ad6165c29383030bbe0f04609837501ca082c05382a306e222441a281f3173d0016247847f0c620024002803908fe121c2cb859f0aae167425685390a4e00040f280b9095602ec24780f1089e097c0ea80191a120a8c07e40bb842a041a05cc47f090e16742b5848f01ca02ec677880d125e304c12f4005800200e423f800901e204dc60e81af003e121c20485970b3a167c14d852f095a155c00885390a4e07940028059136200644ec4011835e102400f8cad1602307466e83df06320a546378ccd068d00164e189ad13362bec1b78cc5060a0d140af8011000900660968b79003100e6247847f001200e42f3847f01720d5468040b988fe30742fb8c8a807311fc6808039001202e421940fd828a0e7205cc47f090e165c05c85328073123c23f8631000211fc03089e1001211fc0008061105e26d432f8663090e167c2ab85950a121674256813701e224b401c89ed1a3234241b98b9f19c603f201ac0d1195a00d4125800e80c3121c2cb855d0012307406883f107f618ac14d81a1195a1294047824b006a0184007403580e2014401a424b85ce0ee41da829918920d2c1b24019998a2bec151834502be00641ce421581aa040205cc0d50171062e09280f881eb03d44c6400183b600040c5821506aa12fa0a8c1af02a1062e247847f031610cc318418b88fe121c2ca848f08ea1a6c083857901cd059e12280ef016501be20482bd05a2003a000c009031600040ed816700de08de23f848f0c6211fc243859d0ad6099c13685d710f60f045d08c1306ee21fc25b88708317002400081db02ce01bc23f848f0c6211fc2438595091e11d4181837d0af21722037c0d108fe121c2cb857118ee174403a817b1982062c0d7806f1969062e4b18983031625ba10ac47f090e165c29c848f0c6206bc083815101cd059e247869b02ce0004133826d0bc2175c43d81f587820dcc5d0416783ea076c23f8001090e168429285970a2206bc00f869108120a6c25f84870b2e14e410a8167033625cc60784ba842b2584607896c83eb07d425f419d8ee20f142778215033907d6000826703b611fc0fa898312a606dc4c641f584ce03d40fa8961169e25420fac267090e16542478475033618341b98579129907be0c28cc083b7140c004412f825e16aa0dbc3730335069e162803483370a0c5cf41538536102207fc9cf08890006000848f08fe03fc082c3550c6103fe000847f01fe039c68040ff81fe000423f81051a0206bc24385970a72041c0a8c35d0811041600480d5091e18c41aa8101960230840a9841a81ff0004247800901fe274c0738c7c81ff11fc2818d01086611fc68084870b2a123c23a8579020d02ee3a787ad18261ea205cc55d191e328a017c02f04ba101202ac3790815005e0d082e08003063423f8009090e165c29c85470002005c4e189d1097e26845b189b3070a303c1bf829b0186012463b814106d20d3c0c889d906460e0200bc47f091e) (ReplayFast.packedGroup 6 0x256a0eac26904da24d20e3c88504ce226a0dfc9bd11e6228404e8a46836f0dd456a8a96815f296c057896a836327dc1338996828b342c031407780ee05120d5c5e10bbd067e5298a5d06e628ca0a4c125029106760ce8a5505460a9c51f419d854a0a9c51940df97ce037a0cdc40904c605ba0c0c18102fe279a0cbc22709550636007807702b1061e23b85bc82ef18ac63a8a9682d72b7469d416587fe31d41548a4082c70cc40504041808229520afc491092626020acc145001d0556248849312f1054e248849312fd054654d8bcd1529043e52e87ed14fa043c4cb4145864e110a097c55d18e904b6197833e82570aa452e4123870a158a08bc081035a003a086c2051a461e6207ec43106c503d61998178817302e443040e998460b5206fca2d14020dcc50e40d3844208a422040cf97ce292452e8ca7151902fe6058417087d02260448be515c6072c5c040899726084c5bd403f81122d0c5e08b13177a2efc01f8bba806711242314031806200cc12640238046346c12640bd963606aa05cc83b0642212a057c1d3114901063f3898f008229d2056c37f070a11e4242816281570fcc22484e8814f124c1358d3a80270ddc009407d94623462026c087177d012e66e8c7302ed00663d3812513b5005e0868573042d004666e8325001d0006000801100950026000801100120fac39d88ce801300240088001003204ec4784009800200444858009183a23dc00c88f11236244400b886907d611a40d28806802f123406785970b3a11c4256801680330004008891b121623841b98cd680230004008801902760fac14940198526004400083eb03b60064026806f019e11ac05e811711b9013646b826711850046149848d0002004400cc8db04ce2322008c00100de165c29c807d009a000400483eb035e006413388c301760544463801111890066026800107d6002400f81e5026e167c2ab859d095a165c29c852700fa03c446a801911ad01f6149804d00020024053821500f9029e000800901a604041f5406f8b86156a026c48f1792013400081db00dd01f62df857a80df01bc13787790efe089c3bd406f91aa237411388d6809b0a4c0048001009a099c0c6805f9186232c11388c0809b235446e8227183a235a01ac275015d00a60dd8aa6803708c455b4001803600042aa803508fe00a424385a10a4a01340568ccf047e02bc0378275110208c43188245155d013623f84870b3a12b434d84930756261c4ab8993006f0dcc5f6403588fe00d424385a10a4a006c000804d006e1f8c4588a81030a314c42b40378a6e11fc24385a10a4a165c288863d0c620eac0d28036809b11fc01a84870b4214942cb85110036000400480d1009a262c458827501f214a4643404d8002006c01a855108fe121c2cb863d0c62124c1d581a5103d00d600089eb0036225c23f84870b2e083c498402988fe00042d9801b806a04ec01a802903ca000400480f1009a12d405380b908fe121c2d085250b2a14242cb85390a22006c528898704ea03e45f586a904aa0a1c0ac8123033e04e427f837f00bd006e23f84870b4214942cf85570b2e14e427381850b5e0a341a4827d04f609d44c589670c7e0fb42d180ab02d60d5c25e807d09c6153c00d83db092231f200dc18507da12bc1bf8bdb0036031409740b9896a11fc24385950a12165c2888795092609d407c8beb0d52122412a8159017e067c28d80e8814f0354160808f014e02e415d86a7059d02e623f84870b3e155c0c28cc107da0ddc4c940a7896a11fc24385a10a4a165428487e30f2a1d741d282750d520a6c14281c719110136000802913d6137417c8c7c806b000423f8035090e165c2d085110a4a01340d7869112ae0004014847f006a121c2cb804d0a22168429281af0d221e54137869b08fe121c2cb85110b4214940d786910b3e155c4c381851a120efa026c035000200a423f84870b2e16640048503009a11d42ba8957006a0004014847f090e165c2cc80090a060134137869b08da11d42ba855d12ce345c4c5404d8aba1efc3f187c9055212d42b64035800211fc01487ab08ea121c2cb8575126100a6000847f001200a424385970a22034401a807502aa047c07c813b18ee05ec2cf85570b2e01344c5898707da13dc634404d983a259a01ac0350012013460e8001005211fc24385970b42149429c8511017206bc0088691017625f201ac001014e00240268c1d145e1a0451e847f090e165c64f8c6913fa0a6c01a81a109da2c32053c009183a0004014847f090e165c2ae859901be2a0452882a9014d037e0048001005211fc06f8b4f06862f240db8a9081bf307423f80b8809b013406f8029000211fc24385a10a4a165c29c8511035e0544348897081bf000406f847f09da2c744ab40df809a11fc01484870b2e14e400080df169e29941a18a91036e122206fca6107322a02026c02900020024026821514a228bc52c8373174220f2026c47f0002013405cc96709ca2c72026c029000200240698b11074a013451c8a4510722e8415b80fc809b002406983a5053611fc01484870b2e15742cc8001009a029e540856d04ce261a026c029000211fc0538009090e16642cb8631009a0d0a053c267036e264a026c55d0ada0a6c59340298002002460e89c913e619ac333813708fe03c44f284870b2e)) (q (ReplayFast.packedGroup 6 0x20d444d89f113ae0e3423b80e28293057c0a489ef106a226c3d789bd08ee06945fb823313ed05260af8355029211dc24b832d0962145c0c283490ec21e64675878081c7069407141558786121c3188597092211b424981550aba257c68b894e828709f40a1810f94fa043c5998a8c8287010c0f58239077e050c0adc7cd0f321e0423c8cf48287057c1aa83bd08f206742c882b70286056a1dfc86d116a22143b983b9115507ae42a883f0ec2208c17984791a0903fe430885d0ffa208c17981ea8087057c4ef89cd0f5e275c49a89e701fe11e4021427d87860d5424385a10a4a09f4318406b837601ac58743bd949e23e452b883f12d60ee609282c8876b2d9c02a43b188920fcc03e43ab9096241c53b8981115629ec0dd81d3171d0e8e11981ea860b057c5318a71071a24345438a8509062d6a0edc2390971004e009808e838f2a5445981db13de263c0e38914802706dc0af830508ee004a1bec37d0e790e7622a8064872b1f9c54a88b303b62a144f7898f122a061411a84b2871f243427d8900857f0afc3d7826b1269049e219812686fb2434531898913ce12141be41d591660dac0ea4317937a0c5c398438b890a0e141f88b2e870726543a389f514d624740c78a8a86ff07c4575427384e6260a0a8c58f02a215640bb898f151e22cc549823503d50df628283850b1902be4b588f9139a229452e80af038d0d164cb88bb09c2132c54d431593de0c54289834486eb12c4239416b82be05aa193c9cd064e1cca1b8c18d02de01cc194809086d70d1c4f7419d86d60afc0ce893486d7057c2c7836b0b59010653a8a6700820f54542419d833a1eba11bc15f0b22125c2b08517046d0dbe3f48a6914ee2b9c54342d181160d542c8856105a2022c1aa85910ac20dbc24b851706e20dd463a8a9886eb31d43f48919116a2a1c13a823507d10dc648a822506850dbe4c88c75131d0dae29d854d06d60dbc3e6837f0fa10dbe1b780cd06fe297a1b7ca4b149e2b9c529436b92d60dfc4ba432382be2a645368a5d152a096c1c28322846f08dc168cc6113dd096e3f6899709c234b453e4237869208dc63a87e6808327bc1a38040846f0d2463a898f122a062c53a4181801e0b44204414b846e226a0a3c14702be06040a5822b0bb5004e0f487af0e5224d44f3801313ed07a61aa82a7065a07a412d43698c6a0f7c05b409388ee024a1b3c7af137a279c4e6833513550d9615488f286bb26443f48a6914ee290c0b488b486b724b44c181850f210d5e4c8897512b6263c263896a869729a452b839914850d264c887e914ee309448c412b82562922093c15f13de263c3f38a75068e049c2d34347931e09d448a434595262a5454781db16690d0e4f78a93131e24542f988b283b7076c5494315922a2a4c4c7809d11650b56248849312510b064f789f1137a275c26389cc819f0b540478087019d052651f898f0fce24545428a75116601ac0a4417f83260c0c061835500f607b418a822906aa05fc160433f857e341c2d3433b86320fd2171c2bf05c611dc18242e3857e0a9c298824b160d06060af82bf060a11dc29882e3054e14740c0828c865b06dc2c182b709c1083e045820e864f23e4525896b031e294a191c51708e508de4368237115d0c7e2498698862f28ec4ad88f3031e28d218ac6f50e621b4418b873e85830b043a442b183260434158417f88ee0adc66c817f0a161e043e885050f310c2654d8a4914da22ec3f68a7d02d2265a182c9ef05ca0bea181c493091e26520f6c9f713de07b44f842fd95362b5454a42fb94ea1f9c4c78c5d12290a9e39f86d1054e1a6217cc1d309650b9e38c87490dea1c1c3948c190e8d08a611489ee85830b044cb419d93be03344e6414b857e125c27582e30296092c0ce42e38f3208443c041478f5e24d44ef8217028d0b864c4827512190afe13782670f310ac6158889a83d30afc64281e90b050b4e584820b0bf90b164cb874913ee0b0648f8a6d031e2a3204ac1df0726025404c84590611083e4f7820f13990afe15b824b054d0aee24b85070a2e30d44428beb10d90ade24b85830a4a1274442827510d90ac63d789bd042e0c52114c2291509043e270810e854f1c6413a870683d307a437a42a3865a115c21f40658882019456d800e852b178c0b1c3a101b7058c06d42938aca169a008c3d100210a46233849304aa26320f8c1f119ed0a16142835517910a16248849304fa147c4bd428386aa315a112c22517d509f6249849102a621e4494878d049e25da13dc4910926119c0aa895f169e253a027c4910926054c43c894f0f1a24a44bb8373009d09ce13a890884e318c434d847b119909b64c1879119a224b2134c49318f9098e1f78b0484bf0df41818227035509564ac8b4f12d1092e0c4817f0fbd08de44286f5031e229a114c743122a263c0c78a66844b0744687421f8302085c0c487de842f1ca40c087ae842b25ac34888f883db27d40f6889a842724bc65287a88423099c29884970a3a145c348412f890e18c42cb8395025e1032107c9f1023626f2105c26d0b0108164fa8267132907ce52d88a512d623e404e89cc83d305fc3b941d5952a32144f741c7846a13420cbc107032e10ca0cec1850e7d033e067819d17a106de0ea81c68127164404981b683cb0b4c30041db931e074c45941bf837e) (q (ReplayFast.packedGroup 6 0x32943bd4165870e30da052c77f04d602920aac7e10f9e34c436540a58766243a050c19702a901ae14a803700d602840af8067057e058c0f780a508ee0594480890712321e041c68ae707de30520b2c19d00ce05940f6806703190676033819d1095029653a80a510b507be15f806702be26444c08975131e0e345ad416382c626220edc433131a24b440d835b03b507b63d787d10fd20e341ba8cea831b11dc09281cf13e206344eb41cf830a143a0cec47710ba21143b0818d87de073a0b2ca770faa277c42581bb04ea061464d416393ce29c442a87df024a0672064ca7510b6263c052c7e7151e245409282c913dd028605080a500de0f0c2438597019212441f340c98efa2c6c46340a5878602941e18165090e165c23a80c9092607b40b181ef0f4206343d441638926058a0f6c1ed0f4607be135826883db330401d81850fa503261e18165090e167c2ab85970a8e05fc24881ed0f06249c0648c7c83db12441e184870b2e11d40a1878b0f2606361c68c3682ff24a43c68aa1030a076c4bf4165878611d424385970b2a1444284816502fe06344f189d107de11420c6c0f919d604943ec417f93b233ac537416592ee24ac3c78143892209bc63e40a5814a038e0718817101a205411e874c81c7038c249814302c7099c63e414386be164c41440e3905607bc3ab40a588ea211c420884f185612441c68262814300dc035807b878601ec05080a5019723740658908814b10cc05284870b2a142412981bb13d20d4c3f040a593c229fc01d898281430f0c05080a511ba032e3bf8903047a23ea052c4870b2a142405280cb13a609d44b740cb8b3e155c2cb854707aa13ec136827500310296539897919d6276a050c27313c1024e12c8bc280f721243ad881b10860294426406b835e0a32033c0671202120448c406789061214534404f90da22d424182c6806f070c03d8037009e00040f081ed00ce07fc2f182cf01b6014a033c001072a11dc0f6842b06060d541d5827d046e0c142d681a50a9a208c4228ae70ec1013e01b835500f601dc0b7806706520b3c04a84410116111c142815f01c60c8c105827c806f00dc000830300f60d541ca84770126169c14d8c4f037e0aa40f983a50a0605fa01bc35500f6070c11f842b009e028403380370196058c0358ce9025d032e01b842b06aa0f0c5608630806f091c01b404f80f60d540278149060901ee03d807d0342091412481b30196000463381428197324c0c6407d880a0b0c204407b80fa068412280cb000201ec0a1c34901fd032e03e81a106aa324c0b7825d0662050c03e80ad84920e8203ec19b00f6014c000807d0186036c056407d849a032c12c407b80fa178c0f283a5048e01ea03ec00102ca01f415b419b880a10240cd82cb085d0a3664981e5081108d61c28a34820b022c4f78835126a27342498104815b000418188e513e2275c4e680ad13e9053e0008303114a11e40a741e982d227d206dc0af03d611e4146407b847e035406d800106060b140a582cd018601ec15881e9046a2ab206dc5e301b50ade000891d13ea0adc3f543bd88562f0a1ddc3bd0f990ec61df889a87472214249814e86bb2a143f3818513dd0c261e18acd0c610b1e43688b5110a2fd42b38c12821b21b445a88af0762228203ec10d06120b1c1f9844902d221b4457807d11410b1e086835c82d308cc22484630afa15fc2b8855f1a3e304c4684165821a05a2082c2c7113501ae215808b0386068434e810505820d5c24985910ac204bc0358a5d02ca2a52097c83f1076217442d84c7108904161e18ac1025d013e1e1804f02090d261a48a5d08f20d121a4c349113627c449a83a313e90d2611f823902b60b46556828c80d708fc11c806b02b505a60b487fc81ff03fc43142c791ca27c44eb848307de17040d4429190c22b5442d414f86aa21b444287731136053c457428f90b62114411883b107e0e142498ad085070a3c1e741eb8ee608c4163419d921a2a1c164898880a700041dd8835033a1ff201bc037085608fc1aa81eb00a60e8414189ef139a23944f889d7126a0e14241849316b50a0e045829103aa0cb4168821d034a08e444287731a0a22ba0f5c42b047e0f0c0f58283020a124c148878285070f0c24385970aba10ac1418cef125a24bc0d4886e850708fc141829189262aec11c8231110507ae1e1842b047e04142498abb1042203411a87f0806f0d5401b80530742022c1608357092614c42c781d50a16156429d834b19d606a4436405390aa216c41a876110460bcc62d4037885608fc1aa84750786121c2cb803703d60e8429882911576014c1a441eb88ea08fc1aa83a10a6215d41488abb047208cc43740378786121c2ce84ad0b2e11d401b83a10aea204440d8813103a131c40a40cb80020c0c1aa8503015e07ac23c85310ace0b8414680ca85c3000447289f113ee304c4fa428d80020c0c196821d030a0b8466a40cb8f62056a035c06b14ba13844cb8a8d08f20c7a035c23900d60614065828d033e0dcc28e84790aea256a035c8af121a2a1c0358a3a83d707ac41a43498f3a1eb43d28b8b0ecd00de3a9875f0eb21d2c01b874e858f1e643c082c70fd505a642588610ec22114411816910750ade4ca8a7b07722a5a13ec3bf0ff90676430883f1016208c0e98479067d038e0af89df13de) (ReplayFast.packedGroup 6 0x1040af88d112ea26544c0898f090a0e3423b83f117f9022641a818b1095006600080330036006422a8441044207e45758425061a05dc16b81550a5a07440cb80890832032c30482550b760632065c9ed131a16ec489408981122a7c234863109262aa45648a9d0c1a072417640898112232c47d84930911022623a847f090e166458e898312a6163c1b98ac880330004019801b08aa11040bb822115d60b5c0fc8425060e34d419980cb061a07440aa808901c60064037817f0b7609ac3a740e390b2214c071880881130884044817306a1006600c812318f9032e0fe83508033032c246847f0b2e050c28885bb003209920bbcb7d02c200040b5c455017e034c2124161884e2df20aac0330002029622a844104422bac0fc80a50849053e045830310c2202c422883f10b604fe1f884f88273215442287610272212a080c407084e107a053c47d0841014e62f824501110116220843f084e088421e401b808a00cc00d810100a6029c06d89f6814f014c1818355029e02bc06d823308f21ebc49a89d713ea125c0e983850a0e145c13281f7027e029a09ec1d3174904e61ea85b682030114019801b06aa11540f8837f084a02fc213830701160254296828f0202265c3f684e113ee0c7c5464101811608fc1d182330202124c559896b0a2a256a080c08b074608cc1aa859103aa31c42b0819f18360aa44ad81ef11e5006e11f8355000211540f8837f084a040405f830b1792124c09189330036220a091cab71592117c567410186aa2f240808493104104061aa8bc91662124c29287f1101a2064127874c817b0fc40d28186808b011405e8503047e09640c982c502960b9c0738233043e2daa073c8551016208c422818f1069038604380df156902f60008045806611540f8842506fe011421880a5860e0e7a04ac09519ed011621f807f191a302a01dc975132a263c4b5812312b500de4ad87c1148626f41dc8a36806700ec000806706060afc022803700d602f404580470a62159c2be82e1014a246448e891f047200ca052c00106060afc03080a4817b000415f806b060606bc09d80bd11f224343c0891f11ca23cc23c818505b902f60008303057e02940558479139a1f3452e8a53033e08e426d40ab8a62169c28e8567189e1a4417040a592d611e4055406b80ce0c0c430885d108a20fc1f9838508f22ff2022c03b008a00dc0208067014a011c05e891911a21e0448e891f11ca112403540bd808e11dc15f83030156018623b85310b1e142c28e85670ab20b84030817681570c0c4c88995132e0a4c60940a5857e010442a82911016208c42288350536063c1d280d50dc901ae11c80bc808f2a4c54a8a8f122a0dac055404580760002020cb0101c2040201ec8f91232046c479403b807a124c01d8067006e010403581f30116011448a88f9120224643c0838507de09ac5fe40458926022c0228d0f19ce0afc0e8811f04ca145c24b40458926022c0978045008e029413587d10fd2131c3e040a58b22163c2b0853b06960fbc5ad8d170469011e2498a850d661f9c5478a670d6a2a5451f826b070a0dcc35182dd16ae011c5fe8c71053a0aac0be818307ae03141fb822d09890116249808b14ae294c3e68a4b033e29541f781bb04d615d42608bfd0a160ea412b403d806e0104035803b03e610ac0458991104623444ba898f12d60d5c1f781bb070a0ca46878ce705060afc1108c79167e2aac1288b9c807700dc035804103e604e401d83c3090e165c288803d1a1e339c03781d1023e099201ec49307860634052403b82720f0c01b806b008207cc04584870b2e144401d803d1a1e0744673811f04ca039c219403d890e167c2ab85950a121674256859719de011401e87e4808b1e243dc80450f7900f601e87bb0eb61f5c2fa87e102aa33ac0788004808b0fbc022403b890e165c288803b044a271458d879e8077121c2ca8509007a167c2ab859d095a33bc3aa87b70f8a1f0c3e385ed0f9600ec0dd8d2f000904e61e1803700d601040f9813900be230c0b588c8827300dc035804103e604e41e184870b3a15ac2cb8539027a05840b5c4870b3e155c0ed83f905362c5a0b0c42b032e0c2209ec819130a25b44c181bb07de0e642098951088e14b209cc42b1026259403dc1bb03862e8a020c06b006e07cc03d8041011602842b7806702be04e43ea87610fbe1f443f4878107aa0fbc5fa856916b6142c2a48cfb09a504e60af826b0272142c2b3813d1202241c0b5890c827b09ac033815f027a05840de8b5b14d106f60af806704d604f40b5cbff15cd058642a8a8714c606ec1f7841504ae0eb460b413d96b629da09cc0670a8e0dbc1f78bf48143057c0458799130225d44c7898912d60f5409e816b02c204e4650407b806e01ac0f980a100f60f0c24385970926082c073c493078611d463e80e704ce0e145fa83ef042505fe23a88131032205c40a874d092204f4244414392c6260c4bc896f0f220e1420785a30bca04e42c940a1806e02840ff806b078601ec2438597046e050c1f781bd092225dc0bf8816837b11d463e80e7070a06f20a1c97b0f26050c497423792be1244105c10718f907fe0d7807c814301ac01b80a103e72c040d78409080a098421741ef937a20ec3e081ed84ea33520cec3bb13990636249818d169e32943bc418d8926)))) (q (q (ReplayFast.packedGroup 6 0x27d44f789bd15aa0a6c15482a5139a01e44d5406d806e010400c801300860c0c15f80a100da022c2c781230ab201ec11c815b03da23cc48a8cfd11f101ee15f84970a2e1694065406d8032004c02080370086169415f806d08ee0d7417d406d857e0c0c050806d047214c42c78123024e15f42ac84651946037c14d807999ca108a036c80b0ec2216c42a82750991010e22a802319f100de02082bf002600dc1818043106a01b425b82cd1356273423c89e706ee31c409d806e80db010401b804306060afc009801900da03941b3406d8082010c33a8037002600640f28c21106a01b4037c2331135010e0208037008601bc166813b01b501be0218239008200dc1818013057e006403780e5035e102458080df03ca1194638857d0b0e11e42888525042901be11c806d847e0c0c15f80e501c101661818c0508f202ba021c041008604ec0614043806e01043b086150606004c15f80191076030c42a80e5035e102441b81e5066a20fa01bc01300321154011843f006e1092020c0130032000422a8023084a33e421f8037803600ce1778455086e003c0d9818080471154110844080370ccc1ef82ff02ea04ca009c01b057e010400d82bf00260064019813b006e27bc49a89f111ca20d423b849307de120c5fe8061074e008c4ef8387139900de00d8013006604ec15f803706060284021804708ee048c2c881e7179a11240d080ab1231010e42e886110b6112423b81e70b2100de00c80130066006c15f83a703fe058c0af80c908ee125c0508517019608e40118d0502b500ce02c801b00661ebc47289f1090620d40dd893509260afc00c89ef07de083c1068b1b0536159c20a8ce505be05e2019c01b003200cc02c8239057e00dc46888f3122a124c23b8c7106e6243201bc2390b4a0afc0b1815f019200dc1b985428067006c00c880b00b21d844118493057e216c23b85a7189e1694044401b803600643cb80330d360ecc48b40338b4a054a00dc00100260064019801b00da0e9c0ff82d50856010c23f807b0425008e0ff842b0a06143412c81c30046023465d882d035a07ec0ac406d803600cc009801900b210ac036404380de010a036c5a503860b5402184ab0866113c037837308fe2e7c109822b0d6e06843228078808711d42c7859917e230ac46f401b8066000423a8013003208e400d83a703fe10ac0568043179210cc550810700de099c137838708fe2fc41318792808712442498abb118e01b402140ad8a06143412c81930386008c5b9882d05ca34a408c405983e6004a00dc033002600642d281c303e610ac02c806f0e76006c4634059847211d423f8bf1173e1664021869b1a7212ac13383730f1d010e2488493155606ec4bd403380661ffc406874f092609ac34d403380b211d400c85a50066124c021405984ce09bc3a640138026000402c88bb123e265c43189f7043a2a6c11882f880b3004c00080c300b227c40f4889a80b3004c00080c3047e08e406d81eb0a060964168401386aa02b4009804189c22a6448f899710c627dc10e8ad8802702b41aa80190186038c19e83a702c6057c1d8823301ce24d44f888e50f5e19bc33989df0906004c4e68479070e03342c78c7117fa031c062853b06ee0acc02c401380320e9c05685030a1a010400940e7815a030c00c80e3074e0ec4119810f01ce056a087c0ad0186006407183a7076208cc0af850300820b8a071c0ad018608fc1aa80e3126a27c44f3889b11ca26f4249810b837608cc1b98c7103862a92071c0ad018608e400c80e302b61694073c163033a057c0c284790659038e05680190b4a01040a48162818708fc42a880b10461d84179883504ea06141d78aa302e22ac2056c0190b4a0a12051c033092611d4021c58f0b321a6c61588048083324c0f280ad081100ce40b801b892209c200cc019057e006402080430066006c04580a30606053c05084970a4a030c4fb84e1043a0a1a061c3030116055406189cd13de239409f89d68187022c11c815b1a0a0292051c08b08aa110429681d10442033c1478aeb084a0c1c051849301aa0cfc061891e81ab27344f789bd0722275a061c49304720cfc638890d06e623ca051c96b131e0284085895a80370064020801b00662df40d78161173605ac14d80a314da29744fb84e1043a0e2460740a381460c0c0d780c301c608e406a815a81c727344eb838507690356052813b010e037c56383008187211459c883e814b215448689e714a611e40f640a386061e644c4896b132e24d44a4818508f210b2020c019057e006400d8033014a0c0c051847700821fb454689f709c21a6205dc0e70dc90106019801b0032029402083030142028c23b815502262b52051c0410a0608a2050c8230f3226244cb898f126a0614278404380320afc019801b0032030c050856f02be043c051808b0b4e010c09c85450472056c0a181ed024a0e3a051cb7d035e05845cd829b02d604ec04380df03b22b1c638823906cd02863cc8975131225ac050898107aa06bc05d8539014624d2061c019057e030a065c80b01121d82061c0190066006c05280cb0082038c23b815f092e145c12d8155179a2b540d0829b074a030c06a814682ab048c4fa4143909607b448341238fd621840f6891c81c72a143f3891514ea04940e789ee81970064019801b014a) (ReplayFast.packedGroup 6 0x4c00a8c2302be00a40b081af000e0ce401980391536292453e8a8d14ba14f45164039810e037c11c8465095a00e423c8ac5149e28cc1908a5a8073057c2c8804d04ce081402d89888067202c411883f08f20842014c005036e004c611815f0052218c2708a5d117611e457b4029800a004c0048c2302be03440788029047200ca00ec981003a2652019c1b702be04dc01c803f08f2016416985a718e20cb40ae8219189e02a41ac81bf06e61abc35585a8802b00140af80130012034400a803300ba27c44ef88e513de0fbc2418477183a27341c3858918622d6c2a6829b028206da02ec04900ba022c4cb891f10c629f454c8a5d152a33ac241838707de2fd4285405d809203440af82db009f022c215823f036e0754014801b065a164411c83ef041a05ec2b084ad165201346028c71030e055c0d48463045e0e5c0ae80a9034601a4311804f06b2017415d404981a218d424540338026002406880150c6a00140af813b006627dc4f88835113605a41b889f480670b3409d80d1047e0104014801b047200cc23c8ab911f202bc0698bee806708e40db832d0b4e16440bd8509095a055c2318069088e112415d81d10882005a00ac00502be00240098049002a27c44ef88e5137a27bc1f7848308ee30744e6838700650056024800502be00240098c1d010600545248a5d152a0aa402f4015811608e4026808504ce256c4c88989131e0aa400a4085811601346028347007a09d44ad811b1321020e045808310b5017e0d88a99041a2a5200ac373185e0052024c00503e606dc11f815f009227dc4f889e711ca20d44de810b11350126009800901a207cc002801902be06dc0208029003600fc01c84790b4e0b4c2848449002f005c4ca401b9322246452b801b1169010648f886309c22a6445d8b3d183e134a01fc1b702be00e423c832d0b4e0b4c0bd8545189e111c21f8441063a074415d8b1900d20e1c5ae83c6807325ac47c88a5033e09d429040299016208c41f87fd003709d423c8c848033308c0094005802600240008005001b034431a82db06e100160008005000f115401181b90849001600480f1002604dc00c8c1d00362d2413d8475090e165c2ca8509000a00a401c8227138e249446b89c1001a1adc1f781bb053e0ab40d18bf504ae0304329838d000d00e64db89b102ca26b2014c825044e209a002c59f0aae1674256865f000a27b200dc27b08562f24133801b00be11fc014833704722e7c30681c308fe2d3c09489548053099c01c8952800b26d44f0866300090066009800903e603c409b801905aa00a45e4804903560f042468b8b0b3a167c30d8619095a155c0024029906220340cc87f2803307cc11f81c3003200fc5e484910926054c43c8b9112f600a4463403f809207d40d540198bae028a00bc91d19d62a5a004c03f170a004c0048019006e0104036808b002e0b9c0db8343010a02244fa8835017a226a044c1890659021654588af017a215200bc0750122092400b406d8026096425b808d0b360af40e68c2100ad01060098019006e00fc0048041019e108c1938383062e08a42b78562809b25ac67a88f88083004c00c803f00120964031859b039a0b1402b816101be013201bc259038a03640908b1101ba045c69b80fc803301e4009803f00122e1412c80dd03e602bc17381b708f200640a2859b0a62130c2b381a101fe0b841968189151a2a1c5458c131219006601f801304b2037400481f3015e11e40db82e703862e1400c806d0a62159c0f0809705c201041968189006d01b60f98013007e002402b403f807e0964009806d08aa008c0218425086e0bbc2cd408390ba208c41d883f04ce046a036c259077a004c01f8259192607cc03680f502dd00fe0098259007e11540118aeb086e109405f82e9022e025201fc03f00ae01ee0f9807880af02ec1628259047e08ec0a5403f807e015a036c1ff00ee166a02bc259157a01b201fc079002609640e18c9303e6166c11f800b0546317c0768c4b00ae30fc5e182b9010a020c05a830d03be0f8c01f406d80da01e6215809280db096407681f31792175c1f5882919021b6202dc95b130214f44a4404192b6264441188d1130226540dd8321172d00de4868a87147629c454588af03760c840e98b8c80670aa4618401b92b22634113896880330c0c42e880b1046218441f884b01721ff424183f308f20e1c0ca40138032004c01b87970036010c000830309c21fb403689f6803700dc3cb80190036247c4cb87ed008227da00dc0190026006c0008455004600cc212401b806e004c00c805b13ee006c000406d952a11dc34c8a8c80b700dc3cb80130032006c000891f132e1fb4020ca8d039e047c092813314f9006e22a8023087e006c21240378026006402082bf006e010c181806d00b624d43d7883513ea27bc23b80bd092e169c2c8889b0a2e15140f38079139a01ec2d289de80f70494132843509b101e6281850d04b2064c10b831080b701b419e8041006e0064009804306060afc05080790116048c29884970a3a15f4275851700f608e40ad81ed014a18b448a88f9030a02f41448ad5179a31c4231827704f20abc15081a306da0dec04f805b0b5501ee40580cb02da03e203cc2bf0a06143412c819308622afc5b9824b054d01b600c8013006e010c02082bf00da)) (q (ReplayFast.packedGroup 6 0x336c12e8011085609140d6823f197603fa006c013001203440018005000e337419283d107be002e656800f021230f2004c0050072001e0098003000a005400580d1197a18d40038c7701de03ec0d6800f048a10a40594007800e000400681a103c2005c1f08009011600040db8303038e14c45e6801d0a3a00a44fa40178026001400580d1197a005400184b702cd003600380010026000c11f80050016034431a801503c2003400c8431002e002200cc0d10c6a10a4007807300a2069a006c4b703020af402a400b802a004c0018005001a002c03182590002045c03684290862024a00ac0130006001400a8075028a00640688c2918ee03ec0d6834d001e0c941a783cb056a0d8200cc07b002b004c0068007002a068400c8c2300020c5423b81b70606054408240198026034431a8003005e06cc0098003000a10bc20080d10c6a0914007811d064a0c3414c4015800e00041818013001a034431a8003091601f4082804f00810036003800100ad001e0018013000a0514003825901a20dc2003c1451a1e01dc0068081036a05cc0188c9c800700140018cdd07be04cc00381d719ee31e417f40078006001466e81d7000600140098015000e03440f9842b19ba18d4198801f0031001e002800307be337400381d719ee0e4c17f40078006001466e81d7000a004c00183df002a33740688635197a04b41988007085600641b4802b032209fc01b84a10446110200cc0050026000c1ef801519ba034431a8cad001e012c1db80511892055c01680b10635001e12e819a8007004c00a80d10c6a000c00c8007003600040678021004600940d6841e804b008c009801500060064003801b0042000406780d10c6a0d8c16c82e905d6003c038839b040207041e640238026005400280030032001c00d80210002033c0688cbd01de18d446c8023035a003c1748245023a0c3c0128299084a0cac22d809a8047004c00a800501a232f400180ef11b20064003801b0042000406786350046090410d802706320c341e78115029a081a011c2030412008c038841c804f07046548424804708840f1842480430004010803b0606022c03382c1008e099c030803c8037004c00280150006034431a801b1a6a1154197844100ca0774038839a8037004c00a8003000e0014215801b01a218d465e80ef11b200dc220843f00ca077414b828b0625007e0d680488037001c009842b01d2021c047810305ee0a8c17a40078032004c00280150006034465e81af003e07cc077840506f205ac46c8001004e0c0c08a8007003607046548c07084a0264178401b840608840294007806620d2001c0070032000c00d4021860600fa00dc00101160d0c0db8303029e035424b8525006a0d12001c007000200640db8013002a034431a823f03c2000c0048101003627dc45d84e10462016200bc001176a2b2c00b83448037021c06f8bb1002f08e40374009847e21843fe882305e604f2001c001036e01ac0008009000206dc18180af08f20d142d385910a12159425682e1002e000c00d40078026001400a8019008600841bf84310046034465e863501de236401b8425061a08fc0298007036e0a3a010c42b047e03440228bb503862e8c5e181cb15fe04440104045825e001e003804c808700640228013000a00540688635197a03bc46c803715b610fc032825d01ee0b2c204403788b2115c04d4015800a004c00a800b008600da01fc80b1076216c422883f10c20aa41c5403780b6004c00a800b01da00fc12c80370002022c1c1830304520c5c162832707e22d0c1be85630f120e1433f83730aa61cd407983ec80b700fc03c400b802600140318259022e002c024c0b70932019201fc013000a00540d78cc304b2035c0f9801f073a021c00082c501be2efa00ac0050026005401f83df0262010c17f824319ed00fe02b8013007e308c0244007814e124c6658006809b204c40d82271021012612c825f157a2f2201fc03f002a0004022c4551a6a0114605807e808733741ef833a802b005401fc00500ae00e61ef80ea802b004c12c8005028a000403c800d8b360cc40b740099176043445c40078ff21fd45a787f6800b004c00480d1000e0b6c003801300120034002815f036e01240458039068614c42d3851d189e00541a28035113602f44fa4035836e08e400e8029017a21b413a8058805300d448e401d910a02f44ca40159016208c41a87fd013a2182003c0130012005400680050052010c003801d13ee277c4de89ef13ce27344fa837306420aa41a0853519f9007600e81b1152a04ac17e401d84720074133820512b626244b5898f06e630bc67e401d8472022c0af80f1026e00fc045815f0b5a14fc2d38545009a016c00e895a80b7022c0268cf3068e09d41b240438116057c4318823106a20ec41f885510b6099c154828f0876010c05c403f847200fc1b58c04807f2b546388a4706e62a2a01cc00d002a010c04a402980263074004400d802a00140af8013184600a425b813b036e00344fb883513ce27344d5889b08f20ddc5a3400d802600240028015184600a425b80d1027600340af80af08f20cb40bd813502ad00360098009001a00a600980151846001401489f713be20d44de89e7139a11e401c81611356001c29e89f4807326f41b9815f036e2d1c44d4029800a) (q (ReplayFast.packedGroup 1 0x1c1ef800319ba0c9465783d10002002c0088281187a01cc0c8835107ca0e02005c0d1001500060028003000e0e9c0008cdd064a0f440e1800d0342) (ReplayFast.packedGroup 0 0x4c00480d1000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20018 : (runProg 6 (evenMask 217) (s20018,get4 s20018 0) p20018).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h44 h46 h52 h54 h64 h84 h89 h90 h94 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have good : Claims4 f s20018 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5093 u84 84) u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1123 u94 94),(R Z5661 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2602,(R (R Z4134 u84 84) u93 93)⟩,⟨⟨(R u71 Z319 71),(R Z5231 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z5839 u112 112),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,(R u57 Z3032 57),Z4540⟩,⟨⟨Z573,(R (R Z5479 u91 91) u124 124),Z573,Z573⟩,⟨Z1825,Z6892,Z1825,Z1825⟩,Z3522,(R Z4807 u91 91)⟩,⟨⟨Z771,(R (R Z5564 u93 93) u124 124),Z771,Z771⟩,⟨(R (R Z2081 u112 112) u120 120),(R (R Z7518 u44 44) u108 108),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,Z3829,(R (R Z4964 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5112 u84 84) u93 93) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1167 71),Z5694,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2663 u113 113) u123 123),(R Z4242 u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z5266 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1720,Z6043,Z1720,Z1720⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R Z4657 u112 112)⟩,⟨⟨Z602,(R (R Z5509 u93 93) u96 96),Z602,Z602⟩,⟨Z1879,Z7073,Z1879,Z1879⟩,Z3617,(R (R Z4831 u96 96) u112 112)⟩,⟨⟨Z864,(R (R Z5591 u96 96) u112 112),Z864,Z864⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R Z7623 u44 44) u108 108),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,Z3864,(R Z4982 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5158 u84 84) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z5744 u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120),(R (R (R Z1233 u84 84) u96 96) u120 120)⟩,(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R Z4410 u93 93) u120 120)⟩,⟨⟨(R u1 Z402 1),(R (R Z5420 u91 91) u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1749,(R (R Z6563 u28 28) u52 52),Z1749,Z1749⟩,Z3375,Z4734⟩,⟨⟨Z658,(R Z5526 u93 93),Z658,Z658⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7244 u44 44) u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3715,Z4889⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z5609 u96 96),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R Z2316 u46 46),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R Z3978 u84 84),(R Z5010 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5188 u84 84) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1469 u25 25),(R Z5798 u112 112),(R Z1469 u25 25),(R Z1469 u25 25)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4446 u96 96)⟩,⟨⟨Z496,(R (R Z5439 u91 91) u96 96),Z496,Z496⟩,⟨Z1773,(R (R Z6789 u44 44) u108 108),Z1773,Z1773⟩,Z3445,(R Z4762 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z5544 u93 93) u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2012 71),Z7377,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3780,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R (R Z1074 u81 81) u93 93),(R (R Z5632 u96 96) u112 112),(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨Z2440,(R (R Z7843 u44 44) u108 108),Z2440,Z2440⟩,(R Z4062 u91 91),Z5042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5099 u84 84) u91 91) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5668,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z4150 u84 84)⟩,⟨⟨(R u71 Z324 71),(R Z5236 u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1630 u64 64),(R (R Z5847 u112 112) u120 120),(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4570⟩,⟨⟨Z578,(R (R Z5488 u91 91) u112 112),Z578,Z578⟩,⟨Z1848,Z6937,Z1848,Z1848⟩,Z3572,(R (R Z4813 u93 93) u96 96)⟩,⟨⟨Z777,(R (R (R Z5570 u93 93) u112 112) u124 124),Z777,Z777⟩,⟨(R u57 Z2091 57),(R (R Z7548 u44 44) u108 108),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3833,(R Z4969 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5118 u84 84) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1174 71),(R Z5700 u124 124),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2713 u120 120) u124 124),(R Z4334 u91 91)⟩,⟨⟨(R u7 Z343 7),(R Z5289 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1729,(R (R Z6435 u44 44) u108 108),Z1729,Z1729⟩,Z3323,(R (R Z4662 u112 112) u120 120)⟩,⟨⟨Z618,(R (R Z5513 u93 93) u96 96),Z618,Z618⟩,⟨Z1905,(R Z7126 u52 52),Z1905,Z1905⟩,Z3632,(R (R Z4836 u96 96) u124 124)⟩,⟨⟨Z887,(R (R Z5595 u96 96) u120 120),Z887,Z887⟩,⟨Z2202,(R (R (R Z7693 u28 28) u44 44) u108 108),Z2202,Z2202⟩,Z3874,(R Z4986 u96 96)⟩⟩,⟨⟨⟨Z141,(R Z5166 u84 84),Z141,Z141⟩,⟨(R u90 (R u89 Z1322 89) 90),(R (R Z5750 u120 120) u124 124),(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,Z2826,(R Z4425 u96 96)⟩,⟨⟨(R Z461 u26 26),(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1753,(R (R Z6675 u44 44) u108 108),Z1753,Z1753⟩,Z3386,Z4739⟩,⟨⟨(R Z676 u46 46),(R (R Z5530 u93 93) u124 124),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1957,(R (R Z7283 u44 44) u108 108),Z1957,Z1957⟩,Z3737,(R (R Z4901 u120 120) u124 124)⟩,⟨⟨Z973,(R Z5613 u96 96),Z973,Z973⟩,⟨Z2336,(R (R Z7778 u44 44) u108 108),Z2336,Z2336⟩,(R Z3998 u96 96),Z5017⟩⟩,⟨⟨⟨Z247,(R Z5218 u91 91),Z247,Z247⟩,⟨(R u62 Z1509 62),(R Z5809 u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u57 Z2939 57),(R Z4454 u96 96)⟩,⟨⟨Z515,(R Z5448 u91 91),Z515,Z515⟩,⟨Z1794,(R (R Z6814 u44 44) u108 108),Z1794,Z1794⟩,Z3456,(R Z4770 u93 93)⟩,⟨⟨(R u7 Z723 7),(R (R Z5548 u93 93) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2035,(R (R Z7419 u44 44) u108 108),Z2035,Z2035⟩,Z3787,Z4925⟩,⟨⟨Z1078,(R Z5638 u96 96),Z1078,Z1078⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4072 u96 96),(R Z5049 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5104 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),Z5681,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2632,(R (R Z4178 u84 84) u120 120)⟩,⟨⟨(R u71 Z328 71),(R (R Z5240 u96 96) u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1668 1),(R Z5857 u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u62 (R u57 Z3130 57) 62),(R Z4594 u112 112)⟩,⟨⟨Z589,(R Z5495 u91 91),Z589,Z589⟩,⟨Z1863,(R (R Z6978 u44 44) u108 108),Z1863,Z1863⟩,Z3591,(R (R Z4819 u93 93) u112 112)⟩,⟨⟨Z795,(R (R Z5579 u93 93) u124 124),Z795,Z795⟩,⟨(R u57 Z2100 57),Z7581,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3841,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5122 u84 84) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1193,(R Z5714 u120 120),Z1193,Z1193⟩,(R (R (R Z2718 u84 84) u120 120) u124 124),(R (R Z4364 u91 91) u124 124)⟩,⟨⟨(R u71 Z364 71),Z5299,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1734,Z6497,Z1734,Z1734⟩,Z3339,(R Z4682 u120 120)⟩,⟨⟨Z629,(R (R Z5517 u93 93) u96 96),Z629,Z629⟩,⟨Z1914,(R (R Z7154 u44 44) u108 108),Z1914,Z1914⟩,Z3672,(R Z4857 u124 124)⟩,⟨⟨Z909,(R Z5600 u96 96),Z909,Z909⟩,⟨(R Z2210 u44 44),(R (R Z7723 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3878,(R Z4995 u112 112)⟩⟩,⟨⟨⟨Z182,(R (R Z5174 u84 84) u112 112),Z182,Z182⟩,⟨Z1360,(R Z5770 u112 112),Z1360,Z1360⟩,(R Z2850 u63 63),(R Z4430 u96 96)⟩,⟨⟨(R u90 Z478 90),(R (R (R Z5429 u91 91) u93 93) u124 124),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1757,(R (R Z6727 u44 44) u108 108),Z1757,Z1757⟩,Z3413,(R Z4749 u124 124)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5535 u93 93) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z7303 u44 44) u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3756,(R Z4909 u84 84)⟩,⟨⟨Z1023,(R (R Z5618 u96 96) u112 112),Z1023,Z1023⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7808 u44 44) u108 108),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z4010,(R Z5027 u124 124)⟩⟩,⟨⟨⟨Z290,(R Z5223 u93 93),Z290,Z290⟩,⟨(R u62 Z1520 62),(R (R Z5821 u112 112) u124 124),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2945 57),(R (R Z4462 u96 96) u124 124)⟩,⟨⟨Z546,(R Z5460 u91 91),Z546,Z546⟩,⟨Z1813,(R (R (R Z6844 u28 28) u44 44) u108 108),Z1813,Z1813⟩,Z3471,Z4780⟩,⟨⟨(R u71 Z739 71),(R Z5555 u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2042,(R (R (R Z7449 u28 28) u44 44) u108 108),Z2042,Z2042⟩,Z3803,(R Z4934 u120 120)⟩,⟨⟨Z1088,(R (R Z5645 u96 96) u124 124),Z1088,Z1088⟩,(R u57 Z2512 57),Z4090,(R (R Z5059 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R Z5108 u84 84) u93 93) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R Z5687 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2646,(R Z4201 u96 96)⟩,⟨⟨(R u71 Z332 71),(R (R Z5244 u96 96) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5866 u120 120) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u128 (R u127 Z3245 127) 128),(R Z4638 u120 120)⟩,⟨⟨(R Z596 u108 108),(R (R Z5501 u91 91) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1869 u108 108),(R (R (R Z7032 u44 44) u52 52) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z3613,(R (R Z4824 u93 93) u124 124)⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5587 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3860,(R (R Z4977 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5144 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1200,(R Z5734 u112 112),Z1200,Z1200⟩,(R Z2741 u54 54),(R Z4382 u93 93)⟩,⟨⟨(R u71 Z370 71),(R Z5308 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1741,(R Z6525 u52 52),Z1741,Z1741⟩,Z3353,(R Z4702 u124 124)⟩,⟨⟨Z653,(R Z5522 u93 93),Z653,Z653⟩,⟨Z1922,Z7195,Z1922,Z1922⟩,Z3708,(R Z4884 u112 112)⟩,⟨⟨Z922,(R Z5604 u96 96),Z922,Z922⟩,⟨(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z7737 u28 28) u44 44) u108 108),(R (R (R Z2239 u105 105) u108 108) u123 123),(R (R (R Z2239 u105 105) u108 108) u123 123)⟩,(R Z3923 u96 96),Z5003⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5180 u84 84) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R Z5783 u120 120),(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124),(R (R (R (R Z1445 u84 84) u91 91) u96 96) u124 124)⟩,(R u127 Z2866 127),(R Z4435 u96 96)⟩,⟨⟨(R u90 Z485 90),(R (R Z5434 u91 91) u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1761,(R (R Z6760 u44 44) u108 108),Z1761,Z1761⟩,Z3427,(R (R Z4755 u84 84) u96 96)⟩,⟨⟨(R u7 Z707 7),(R (R Z5539 u93 93) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u7 Z1987 7),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3763,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨Z1044,(R (R Z5625 u96 96) u112 112),Z1044,Z1044⟩,⟨Z2408,(R (R Z7823 u44 44) u108 108),Z2408,Z2408⟩,Z4033,(R Z5037 u112 112)⟩⟩,⟨⟨⟨Z296,(R Z5227 u93 93),Z296,Z296⟩,⟨Z1556,(R Z5832 u120 120),Z1556,Z1556⟩,(R u62 (R u57 Z2971 57) 62),Z4475⟩,⟨⟨Z557,(R (R Z5471 u91 91) u124 124),Z557,Z557⟩,⟨Z1817,(R (R Z6865 u44 44) u108 108),Z1817,Z1817⟩,Z3505,(R Z4801 u91 91)⟩,⟨⟨(R u71 Z749 71),(R Z5560 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2048,Z7494,Z2048,Z2048⟩,Z3824,(R Z4955 u91 91)⟩,⟨⟨(R Z1102 u54 54),Z5655,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2560,(R Z4110 u120 120),(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5095 u84 84) u91 91) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5664,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,(R (R (R Z2607 u113 113) u118 118) u122 122),(R (R Z4138 u84 84) u96 96)⟩,⟨⟨(R u71 Z320 71),(R (R Z5232 u93 93) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1620,(R (R Z5840 u112 112) u120 120),Z1620,Z1620⟩,(R u57 Z3033 57),(R Z4542 u120 120)⟩,⟨⟨Z574,(R Z5482 u91 91),Z574,Z574⟩,⟨Z1831,Z6923,Z1831,Z1831⟩,Z3527,(R Z4808 u91 91)⟩,⟨⟨Z773,(R (R Z5566 u93 93) u112 112),Z773,Z773⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z7520 u52 52),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,Z3830,(R (R Z4966 u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5113 u84 84) u93 93) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1169 71),(R Z5695 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2664 u123 123),(R Z4245 u124 124)⟩,⟨⟨(R u7 Z339 7),Z5268,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1723,Z6305,Z1723,Z1723⟩,Z3317,(R Z4658 u112 112)⟩,⟨⟨Z605,(R (R Z5510 u93 93) u96 96),Z605,Z605⟩,⟨Z1899,Z7075,Z1899,Z1899⟩,Z3618,(R Z4832 u96 96)⟩,⟨⟨Z868,(R Z5592 u96 96),Z868,Z868⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z7628 u44 44) u52 52) u108 108),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3866,(R Z4983 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5159 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1234 u84 84) u96 96) u120 120),(R Z5745 u124 124),(R (R (R Z1234 u84 84) u96 96) u120 120),(R (R (R Z1234 u84 84) u96 96) u120 120)⟩,(R (R (R Z2770 u113 113) u118 118) u125 125),(R Z4421 u96 96)⟩,⟨⟨Z440,(R (R Z5421 u91 91) u93 93),Z440,Z440⟩,⟨Z1750,(R (R Z6615 u44 44) u108 108),Z1750,Z1750⟩,Z3382,(R Z4736 u91 91)⟩,⟨⟨Z663,(R Z5527 u93 93),Z663,Z663⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z7253 u28 28) u44 44) u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3716,(R Z4892 u124 124)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R (R Z5610 u96 96) u112 112),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨(R Z2318 u46 46),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R Z3990 u91 91),Z5012⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5190 u84 84) u120 120) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1470 u25 25),(R (R Z5800 u112 112) u124 124),(R Z1470 u25 25),(R Z1470 u25 25)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4447 u96 96)⟩,⟨⟨Z499,(R (R (R Z5440 u91 91) u96 96) u120 120),Z499,Z499⟩,⟨Z1787,(R (R Z6802 u44 44) u108 108),Z1787,Z1787⟩,Z3446,(R Z4764 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z5545 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u71 Z2016 71),Z7378,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3782,(R Z4922 u91 91)⟩,⟨⟨(R (R Z1075 u81 81) u93 93),(R (R Z5633 u96 96) u112 112),(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨(R Z2449 u112 112),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z2449 u112 112),(R Z2449 u112 112)⟩,(R Z4064 u91 91),Z5043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5100 u84 84) u91 91) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1129,(R Z5669 u120 120),Z1129,Z1129⟩,(R (R Z2612 u118 118) u122 122),(R Z4154 u84 84)⟩,⟨⟨(R u71 Z325 71),(R Z5237 u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5848 u112 112) u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),Z4574⟩,⟨⟨Z580,(R (R Z5490 u91 91) u112 112),Z580,Z580⟩,⟨Z1850,Z6939,Z1850,Z1850⟩,Z3574,(R Z4814 u93 93)⟩,⟨⟨Z779,(R Z5573 u93 93),Z779,Z779⟩,⟨(R u57 Z2093 57),(R (R Z7557 u44 44) u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3835,(R Z4970 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5119 u84 84) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5703 u124 124),Z1182,Z1182⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R Z4340 u91 91)⟩,⟨⟨(R u7 Z344 7),(R Z5290 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1730,(R Z6443 u52 52),Z1730,Z1730⟩,Z3333,(R (R Z4665 u112 112) u124 124)⟩,⟨⟨Z620,(R (R (R Z5514 u93 93) u96 96) u112 112),Z620,Z620⟩,⟨Z1908,(R (R (R Z7133 u28 28) u44 44) u108 108),Z1908,Z1908⟩,Z3644,Z4838⟩,⟨⟨(R Z888 u26 26),(R (R Z5596 u96 96) u124 124),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2204,(R (R Z7695 u28 28) u52 52),Z2204,Z2204⟩,Z3875,(R Z4987 u96 96)⟩⟩,⟨⟨⟨Z161,(R (R Z5170 u84 84) u124 124),Z161,Z161⟩,⟨(R u90 Z1328 90),(R Z5759 u124 124),(R u90 Z1328 90),(R u90 Z1328 90)⟩,Z2828,(R Z4426 u96 96)⟩,⟨⟨Z462,(R (R Z5425 u91 91) u93 93),Z462,Z462⟩,⟨Z1754,(R (R (R Z6693 u44 44) u52 52) u108 108),Z1754,Z1754⟩,Z3388,Z4745⟩,⟨⟨(R Z678 u46 46),(R Z5532 u93 93),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z7289 u44 44) u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3738,(R Z4904 u84 84)⟩,⟨⟨Z976,(R (R Z5614 u96 96) u120 120),Z976,Z976⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z7787 u44 44) u108 108),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,(R Z3999 u96 96),(R Z5018 u120 120)⟩⟩,⟨⟨⟨Z267,(R (R Z5219 u91 91) u120 120),Z267,Z267⟩,⟨(R u62 Z1510 62),(R Z5812 u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u57 Z2940 57),(R Z4455 u96 96)⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z5449 u91 91),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨Z1797,(R Z6816 u52 52),Z1797,Z1797⟩,Z3458,(R Z4771 u96 96)⟩,⟨⟨(R u7 Z725 7),(R (R Z5549 u93 93) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z2036,(R Z7434 u28 28),Z2036,Z2036⟩,Z3789,Z4931⟩,⟨⟨Z1079,(R Z5639 u96 96),Z1079,Z1079⟩,(R (R Z2479 u44 44) u64 64),Z4082,(R Z5052 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5105 u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),Z5682,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2635 u52 52),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z329 71),(R Z5241 u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1689 65),(R Z5858 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u62 (R u57 Z3131 57) 62),Z4602⟩,⟨⟨Z593,(R (R Z5496 u91 91) u120 120),Z593,Z593⟩,⟨(R Z1865 u108 108),(R (R (R Z6997 u28 28) u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,Z3594,(R Z4820 u93 93)⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R (R Z5581 u93 93) u120 120),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u57 Z2102 57),(R (R Z7584 u44 44) u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3854,(R Z4974 u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5123 u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1195,(R Z5715 u124 124),Z1195,Z1195⟩,Z2731,(R (R Z4370 u93 93) u96 96)⟩,⟨⟨(R u71 Z365 71),(R Z5301 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1735,Z6503,Z1735,Z1735⟩,Z3341,(R Z4685 u124 124)⟩,⟨⟨(R (R Z646 u73 73) u93 93),(R (R (R Z5518 u93 93) u96 96) u120 120),(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨Z1919,(R (R Z7163 u44 44) u108 108),Z1919,Z1919⟩,Z3675,(R Z4866 u124 124)⟩,⟨⟨(R u90 Z910 90),(R (R Z5601 u96 96) u112 112),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R Z2212 u44 44),(R (R Z7727 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3879,Z4996⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5175 u84 84) u112 112) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1363 u25 25) u28 28),(R (R Z5772 u112 112) u124 124),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R Z2851 u63 63),(R Z4431 u96 96)⟩,⟨⟨Z479,(R (R Z5431 u91 91) u96 96),Z479,Z479⟩,⟨Z1758,Z6731,Z1758,Z1758⟩,Z3415,(R Z4751 u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5536 u93 93),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u7 Z1981 7),Z7325,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3759,(R Z4910 u84 84)⟩,⟨⟨Z1032,(R Z5619 u96 96),Z1032,Z1032⟩,⟨Z2401,(R Z7810 u52 52),Z2401,Z2401⟩,Z4014,Z5031⟩⟩,⟨⟨⟨Z291,(R Z5224 u93 93),Z291,Z291⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,(R u57 (R Z2948 u25 25) 57),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z547,(R (R Z5462 u91 91) u124 124),Z547,Z547⟩,⟨Z1814,(R (R Z6846 u28 28) u52 52),Z1814,Z1814⟩,Z3472,(R Z4781 u120 120)⟩,⟨⟨(R u71 Z742 71),(R (R Z5556 u93 93) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2044,(R (R Z7451 u28 28) u52 52),Z2044,Z2044⟩,Z3805,(R Z4935 u124 124)⟩,⟨⟨Z1090,(R (R Z5647 u96 96) u120 120),Z1090,Z1090⟩,(R u57 Z2518 57),Z4092,(R (R Z5060 u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5109 u84 84) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1158 71),(R Z5688 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2649,(R Z4203 u96 96)⟩,⟨⟨(R u71 Z333 71),(R (R Z5245 u96 96) u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1712,(R (R Z5869 u120 120) u124 124),Z1712,Z1712⟩,(R u128 (R u127 Z3246 127) 128),(R Z4644 u124 124)⟩,⟨⟨(R Z597 u108 108),(R (R Z5503 u91 91) u120 120),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1870 u108 108),(R (R Z7049 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,Z3614,(R Z4826 u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5588 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7595 u28 28) u52 52),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3861,(R Z4979 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5146 u84 84) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1201,(R (R Z5736 u112 112) u124 124),Z1201,Z1201⟩,(R Z2744 u54 54),(R Z4386 u93 93)⟩,⟨⟨(R u1 Z389 1),(R (R Z5310 u120 120) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1743,(R Z6527 u52 52),Z1743,Z1743⟩,Z3357,(R Z4710 u120 120)⟩,⟨⟨Z654,(R Z5523 u93 93),Z654,Z654⟩,⟨Z1923,(R (R Z7198 u44 44) u108 108),Z1923,Z1923⟩,Z3710,(R Z4885 u112 112)⟩,⟨⟨Z926,(R (R Z5605 u96 96) u120 120),Z926,Z926⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R (R Z7744 u28 28) u44 44) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3939,Z5006⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5181 u84 84) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1449,(R Z5784 u124 124),Z1449,Z1449⟩,(R u127 Z2869 127),(R Z4438 u96 96)⟩,⟨⟨(R u90 Z486 90),(R (R (R Z5436 u91 91) u96 96) u112 112),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1762,Z6761,Z1762,Z1762⟩,Z3428,(R Z4756 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z5540 u93 93) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u7 Z1995 7),(R (R Z7366 u44 44) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3775,(R Z4915 u84 84)⟩,⟨⟨Z1046,(R Z5626 u96 96),Z1046,Z1046⟩,⟨(R Z2427 u63 63),(R (R Z7827 u44 44) u108 108),(R Z2427 u63 63),(R Z2427 u63 63)⟩,(R Z4038 u120 120),(R Z5038 u112 112)⟩⟩,⟨⟨⟨Z298,(R (R Z5228 u93 93) u112 112),Z298,Z298⟩,⟨Z1558,(R Z5833 u124 124),Z1558,Z1558⟩,(R u57 Z3020 57),(R Z4502 u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5475 u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1818,(R (R Z6874 u44 44) u108 108),Z1818,Z1818⟩,Z3512,(R Z4802 u91 91)⟩,⟨⟨Z758,(R Z5561 u93 93),Z758,Z758⟩,⟨Z2050,(R (R Z7497 u44 44) u108 108),Z2050,Z2050⟩,Z3825,(R Z4956 u91 91)⟩,⟨⟨Z1103,Z5658,Z1103,Z1103⟩,(R (R Z2581 u52 52) u54 54),(R Z4114 u124 124),(R Z5069 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5097 u84 84) u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5666,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R (R (R Z2608 u113 113) u118 118) u122 122),(R Z4142 u84 84)⟩,⟨⟨(R u71 Z321 71),(R (R Z5233 u93 93) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5841 u112 112) u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u57 Z3034 57),(R Z4562 u112 112)⟩,⟨⟨Z575,(R (R Z5485 u91 91) u120 120),Z575,Z575⟩,⟨(R (R Z1844 u44 44) u52 52),Z6925,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z3531,(R (R Z4810 u91 91) u120 120)⟩,⟨⟨Z774,(R (R Z5567 u93 93) u112 112),Z774,Z774⟩,⟨(R u57 Z2086 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3831,(R Z4967 u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5116 u84 84) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1171 71),(R Z5696 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2665 u113 113) u123 123),(R Z4322 u91 91)⟩,⟨⟨(R u7 Z340 7),(R Z5275 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1724,Z6405,Z1724,Z1724⟩,Z3319,(R Z4659 u112 112)⟩,⟨⟨Z609,(R (R Z5511 u93 93) u96 96),Z609,Z609⟩,⟨Z1902,(R (R Z7078 u44 44) u108 108),Z1902,Z1902⟩,Z3619,(R Z4834 u96 96)⟩,⟨⟨Z877,(R Z5593 u96 96),Z877,Z877⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R Z7639 u44 44) u108 108),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3868,(R (R Z4984 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5163 u84 84) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u90 (R u89 Z1316 89) 90),(R Z5747 u120 120),(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,(R (R Z2771 u113 113) u125 125),(R Z4422 u96 96)⟩,⟨⟨Z447,(R (R Z5422 u91 91) u93 93),Z447,Z447⟩,⟨Z1751,Z6653,Z1751,Z1751⟩,Z3384,(R Z4737 u93 93)⟩,⟨⟨Z664,(R Z5528 u93 93),Z664,Z664⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z7255 u28 28) u52 52),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3733,(R Z4898 u120 120)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5611 u96 96),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R Z2319 u46 46),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R Z3994 u93 93),(R Z5014 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5208 u91 91) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1472 u25 25),Z5803,(R Z1472 u25 25),(R Z1472 u25 25)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4450 u96 96)⟩,⟨⟨Z503,(R (R (R Z5441 u91 91) u96 96) u124 124),Z503,Z503⟩,⟨Z1791,(R Z6804 u52 52),Z1791,Z1791⟩,Z3451,(R (R Z4766 u84 84) u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5546 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),(R Z7413 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3784,(R Z4923 u93 93)⟩,⟨⟨Z1076,(R (R Z5634 u96 96) u112 112),Z1076,Z1076⟩,⟨Z2463,(R (R Z7845 u44 44) u108 108),Z2463,Z2463⟩,(R Z4068 u93 93),(R Z5044 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5102 u84 84) u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1132 7),(R Z5670 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2613,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u71 Z326 71),(R Z5238 u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5850 u112 112) u120 120) u124 124),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4578 u120 120)⟩,⟨⟨Z584,(R (R (R Z5492 u91 91) u112 112) u124 124),Z584,Z584⟩,⟨Z1854,(R (R Z6942 u44 44) u108 108),Z1854,Z1854⟩,Z3579,(R Z4815 u93 93)⟩,⟨⟨Z780,(R (R Z5574 u93 93) u120 120),Z780,Z780⟩,⟨(R u57 Z2095 57),Z7572,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3837,(R Z4971 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5120 u84 84) u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1189,(R (R Z5705 u120 120) u124 124),Z1189,Z1189⟩,(R (R Z2715 u84 84) u120 120),(R (R Z4361 u91 91) u124 124)⟩,⟨⟨(R u71 Z361 71),(R Z5292 u112 112),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1731,(R Z6493 u28 28),Z1731,Z1731⟩,Z3335,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z621,(R (R Z5515 u93 93) u96 96),Z621,Z621⟩,⟨Z1909,(R (R Z7135 u28 28) u52 52),Z1909,Z1909⟩,Z3651,Z4854⟩,⟨⟨(R u90 Z907 90),(R Z5598 u96 96),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z2207,(R (R Z7701 u44 44) u108 108),Z2207,Z2207⟩,Z3876,(R (R Z4988 u96 96) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R Z5172 u84 84) u112 112),Z162,Z162⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5764,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2829,(R Z4427 u96 96)⟩,⟨⟨(R Z464 u26 26),(R (R Z5426 u91 91) u93 93),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1755,(R (R (R Z6695 u44 44) u52 52) u108 108),Z1755,Z1755⟩,Z3390,Z4746⟩,⟨⟨Z680,(R Z5533 u93 93),Z680,Z680⟩,⟨(R (R Z1974 u110 110) u118 118),Z7298,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3739,(R (R Z4907 u84 84) u93 93)⟩,⟨⟨Z982,(R (R Z5615 u96 96) u124 124),Z982,Z982⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R Z7799 u44 44) u108 108),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z4002,(R Z5019 u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5220 u91 91) u124 124),Z268,Z268⟩,⟨(R u62 Z1515 62),(R (R Z5814 u120 120) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u57 Z2942 57),(R (R Z4458 u96 96) u120 120)⟩,⟨⟨(R (R Z543 u73 73) u91 91),(R (R Z5452 u91 91) u124 124),(R (R Z543 u73 73) u91 91),(R (R Z543 u73 73) u91 91)⟩,⟨Z1799,(R (R Z6835 u44 44) u108 108),Z1799,Z1799⟩,Z3469,Z4774⟩,⟨⟨(R u71 Z733 71),(R (R Z5552 u93 93) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z2038,Z7437,Z2038,Z2038⟩,Z3792,Z4932⟩,⟨⟨Z1081,(R (R Z5640 u96 96) u120 120),Z1081,Z1081⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z4083,(R (R Z5054 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5106 u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1145 7),Z5683,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2637 u52 52),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u71 Z330 71),(R Z5242 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1692 65),(R (R Z5860 u120 120) u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u62 Z3183 62),(R Z4610 u120 120)⟩,⟨⟨(R Z594 u108 108),(R (R Z5497 u91 91) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1866 u108 108),(R (R Z7005 u44 44) u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,Z3595,(R Z4822 u93 93)⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R (R Z5582 u93 93) u124 124),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z2136,(R Z7586 u52 52),Z2136,Z2136⟩,Z3858,(R Z4975 u93 93)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5125 u84 84) u96 96) u124 124),Z87,Z87⟩,⟨Z1197,(R Z5723 u124 124),Z1197,Z1197⟩,Z2735,(R (R Z4372 u93 93) u96 96)⟩,⟨⟨(R u71 Z367 71),(R Z5305 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1739,Z6513,Z1739,Z1739⟩,Z3351,(R Z4687 u124 124)⟩,⟨⟨(R (R Z651 u73 73) u93 93),(R (R (R Z5519 u93 93) u96 96) u124 124),(R (R Z651 u73 73) u93 93),(R (R Z651 u73 73) u93 93)⟩,⟨Z1920,Z7181,Z1920,Z1920⟩,Z3677,(R Z4874 u124 124)⟩,⟨⟨(R (R Z913 u81 81) u84 84),(R Z5602 u96 96),(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z7728 u44 44) u52 52) u108 108),(R (R (R Z2236 u105 105) u108 108) u123 123),(R (R (R Z2236 u105 105) u108 108) u123 123)⟩,Z3881,(R Z5000 u124 124)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5176 u84 84) u112 112) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1364 u25 25) u28 28),(R Z5777 u124 124),(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u127 Z2862 127),(R Z4432 u96 96)⟩,⟨⟨(R u90 Z482 90),(R (R Z5432 u91 91) u96 96),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1759,(R (R Z6744 u44 44) u108 108),Z1759,Z1759⟩,Z3422,(R (R Z4753 u84 84) u91 91)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5537 u93 93),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1984 7),Z7346,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3760,(R Z4911 u84 84)⟩,⟨⟨Z1038,(R (R Z5622 u96 96) u120 120),Z1038,Z1038⟩,⟨Z2402,(R (R (R Z7813 u44 44) u52 52) u108 108),Z2402,Z2402⟩,Z4018,(R Z5034 u124 124)⟩⟩,⟨⟨⟨Z293,(R Z5225 u93 93),Z293,Z293⟩,⟨Z1554,(R Z5826 u124 124),Z1554,Z1554⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨Z548,(R (R Z5466 u91 91) u112 112),Z548,Z548⟩,⟨Z1815,(R (R Z6852 u44 44) u108 108),Z1815,Z1815⟩,Z3489,(R Z4782 u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5557 u93 93) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2046,(R (R Z7470 u44 44) u108 108),Z2046,Z2046⟩,Z3806,(R (R Z4952 u91 91) u93 93)⟩,⟨⟨(R Z1098 u54 54),(R (R Z5648 u96 96) u124 124),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u57 Z2521 57),Z4099,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z5110 u84 84) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1161 71),(R (R Z5691 u112 112) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2660 u113 113) u123 123),(R Z4204 u96 96)⟩,⟨⟨(R u7 Z335 7),Z5252,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1717,(R (R Z6015 u44 44) u108 108),Z1717,Z1717⟩,(R u128 (R u127 Z3247 127) 128),(R Z4650 u112 112)⟩,⟨⟨(R Z598 u108 108),(R (R Z5504 u91 91) u124 124),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1871,Z7059,Z1871,Z1871⟩,Z3615,(R Z4827 u96 96)⟩,⟨⟨(R u1 Z817 1),(R Z5589 u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z7603 u52 52),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3862,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5153 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1202,Z5739,Z1202,Z1202⟩,Z2761,(R (R Z4396 u93 93) u112 112)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1744,(R (R (R Z6555 u28 28) u44 44) u108 108),Z1744,Z1744⟩,Z3372,(R (R Z4722 u120 120) u124 124)⟩,⟨⟨Z655,(R Z5524 u93 93),Z655,Z655⟩,⟨Z1924,Z7208,Z1924,Z1924⟩,Z3712,(R (R Z4886 u112 112) u120 120)⟩,⟨⟨Z938,(R (R Z5606 u96 96) u124 124),Z938,Z938⟩,⟨(R (R Z2241 u105 105) u123 123),(R (R (R Z7750 u28 28) u44 44) u108 108),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,(R Z3947 u112 112),Z5007⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5185 u84 84) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1450,(R (R Z5786 u120 120) u124 124),Z1450,Z1450⟩,(R Z2874 u120 120),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R Z488 u73 73),(R (R Z5437 u91 91) u96 96),(R Z488 u73 73),(R Z488 u73 73)⟩,⟨Z1764,(R (R Z6775 u44 44) u108 108),Z1764,Z1764⟩,Z3430,(R Z4757 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5542 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u7 Z1997 7),Z7370,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3776,(R Z4917 u84 84)⟩,⟨⟨Z1053,(R (R Z5629 u96 96) u120 120),Z1053,Z1053⟩,⟨Z2438,(R (R (R Z7828 u44 44) u52 52) u108 108),Z2438,Z2438⟩,(R Z4042 u124 124),(R (R Z5039 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5229 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1559,(R (R Z5835 u120 120) u124 124),Z1559,Z1559⟩,(R u57 Z3021 57),(R Z4506 u124 124)⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5476 u91 91),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1819,(R (R Z6878 u44 44) u108 108),Z1819,Z1819⟩,Z3519,(R Z4803 u91 91)⟩,⟨⟨Z762,(R Z5562 u93 93),Z762,Z762⟩,⟨(R (R Z2077 u112 112) u120 120),(R Z7499 u52 52),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,Z3827,(R Z4958 u91 91)⟩,⟨⟨Z1105,Z5659,Z1105,Z1105⟩,(R (R Z2582 u52 52) u54 54),(R Z4116 u124 124),(R (R Z5071 u84 84) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5098 u84 84) u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5667,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2610 u113 113) u122 122),(R Z4146 u84 84)⟩,⟨⟨(R u71 Z322 71),(R Z5235 u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5845 u112 112) u124 124),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4566⟩,⟨⟨Z577,(R (R Z5486 u91 91) u124 124),Z577,Z577⟩,⟨Z1847,(R (R Z6928 u44 44) u108 108),Z1847,Z1847⟩,Z3534,(R (R Z4811 u91 91) u124 124)⟩,⟨⟨Z776,(R (R Z5568 u93 93) u112 112),Z776,Z776⟩,⟨(R u57 Z2089 57),Z7532,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3832,(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5117 u84 84) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1172 71),(R Z5699 u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2695,(R Z4330 u91 91)⟩,⟨⟨(R u7 Z342 7),(R Z5283 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1726,Z6407,Z1726,Z1726⟩,Z3321,(R Z4660 u112 112)⟩,⟨⟨Z615,(R (R Z5512 u93 93) u96 96),Z615,Z615⟩,⟨Z1903,(R (R Z7114 u44 44) u108 108),Z1903,Z1903⟩,Z3620,(R (R Z4835 u96 96) u120 120)⟩,⟨⟨Z880,(R Z5594 u96 96),Z880,Z880⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z7648 u28 28) u44 44) u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3873,(R Z4985 u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5165 u84 84) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u90 (R u89 Z1317 89) 90),(R Z5748 u124 124),(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,Z2825,(R Z4423 u96 96)⟩,⟨⟨Z458,(R (R Z5423 u91 91) u93 93),Z458,Z458⟩,⟨Z1752,(R (R Z6673 u44 44) u108 108),Z1752,Z1752⟩,Z3385,(R Z4738 u96 96)⟩,⟨⟨(R Z675 u46 46),(R (R Z5529 u93 93) u120 120),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1954,(R (R Z7274 u44 44) u108 108),Z1954,Z1954⟩,Z3735,(R Z4899 u124 124)⟩,⟨⟨Z971,(R Z5612 u96 96),Z971,Z971⟩,⟨(R Z2320 u46 46),(R Z7774 u52 52),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3997 u96 96),Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5209 u91 91) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1504 62),(R Z5805 u124 124),(R u62 Z1504 62),(R u62 Z1504 62)⟩,(R u57 Z2938 57),(R Z4453 u96 96)⟩,⟨⟨Z514,(R Z5446 u91 91),Z514,Z514⟩,⟨Z1793,Z6811,Z1793,Z1793⟩,Z3452,(R Z4769 u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z5547 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z2030,Z7416,Z2030,Z2030⟩,Z3786,(R Z4924 u96 96)⟩,⟨⟨Z1077,(R (R (R Z5636 u96 96) u112 112) u124 124),Z1077,Z1077⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4070 u96 96),(R Z5045 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R (R Z5103 u84 84) u93 93),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u7 Z1135 7),(R Z5678 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2629,(R Z4166 u84 84)⟩,⟨⟨(R u71 Z327 71),(R Z5239 u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1663 1),(R Z5855 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4582 u124 124)⟩,⟨⟨Z586,(R Z5494 u91 91),Z586,Z586⟩,⟨Z1860,Z6960,Z1860,Z1860⟩,Z3589,(R Z4817 u93 93)⟩,⟨⟨Z785,(R (R Z5575 u93 93) u124 124),Z785,Z785⟩,⟨(R u57 Z2099 57),(R Z7576 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3840,(R (R Z4972 u93 93) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5121 u84 84) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z5713,Z1191,Z1191⟩,(R (R (R Z2717 u84 84) u120 120) u124 124),(R (R Z4362 u91 91) u124 124)⟩,⟨⟨(R u71 Z362 71),(R (R Z5296 u112 112) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1732,(R Z6495 u28 28),Z1732,Z1732⟩,Z3337,(R (R Z4667 u112 112) u124 124)⟩,⟨⟨Z625,(R (R Z5516 u93 93) u96 96),Z625,Z625⟩,⟨Z1911,(R (R Z7141 u44 44) u108 108),Z1911,Z1911⟩,Z3656,Z4855⟩,⟨⟨(R u90 Z908 90),(R Z5599 u96 96),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2209,(R (R Z7714 u44 44) u108 108),Z2209,Z2209⟩,Z3877,(R (R Z4989 u96 96) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R Z5173 u84 84) u112 112),Z163,Z163⟩,⟨Z1358,(R Z5766 u124 124),Z1358,Z1358⟩,Z2832,(R Z4429 u96 96)⟩,⟨⟨(R Z465 u26 26),(R (R Z5427 u91 91) u93 93),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨Z1756,(R (R Z6699 u44 44) u108 108),Z1756,Z1756⟩,Z3412,Z4747⟩,⟨⟨(R Z699 u94 94),(R Z5534 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R (R Z1975 u110 110) u118 118),Z7300,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3754,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5617 u96 96),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7806 u52 52),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z4004,Z5023⟩⟩,⟨⟨⟨Z270,(R (R Z5222 u93 93) u96 96),Z270,Z270⟩,⟨(R u62 Z1516 62),(R Z5818 u112 112),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u57 Z2943 57),(R (R Z4461 u96 96) u124 124)⟩,⟨⟨(R (R Z545 u73 73) u91 91),(R Z5454 u91 91),(R (R Z545 u73 73) u91 91),(R (R Z545 u73 73) u91 91)⟩,⟨Z1805,(R Z6837 u52 52),Z1805,Z1805⟩,Z3470,Z4778⟩,⟨⟨(R u71 Z736 71),(R Z5553 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z2041,(R Z7446 u28 28),Z2041,Z2041⟩,Z3801,Z4933⟩,⟨⟨Z1087,(R (R Z5641 u96 96) u124 124),Z1087,Z1087⟩,(R u57 Z2509 57),Z4086,(R (R Z5058 u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5107 u84 84) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1146 7),(R Z5685 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2645,(R Z4197 u93 93)⟩,⟨⟨(R u71 Z331 71),(R Z5243 u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1698 65),(R Z5864 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z4614 u124 124)⟩,⟨⟨(R Z595 u108 108),(R (R Z5500 u91 91) u120 120),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1868 u108 108),(R (R Z7018 u44 44) u108 108),(R Z1868 u108 108),(R Z1868 u108 108)⟩,Z3596,(R (R Z4823 u93 93) u120 120)⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z5584 u93 93) u120 120) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z2145,(R Z7591 u28 28),Z2145,Z2145⟩,Z3859,(R (R Z4976 u93 93) u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5136 u84 84) u124 124),Z88,Z88⟩,⟨Z1199,(R Z5730 u124 124),Z1199,Z1199⟩,(R Z2740 u54 54),(R Z4374 u93 93)⟩,⟨⟨(R u71 Z368 71),(R Z5307 u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1740,(R (R Z6519 u44 44) u108 108),Z1740,Z1740⟩,Z3352,(R Z4698 u120 120)⟩,⟨⟨Z652,(R Z5521 u93 93),Z652,Z652⟩,⟨Z1921,(R Z7192 u28 28),Z1921,Z1921⟩,Z3707,(R Z4883 u112 112)⟩,⟨⟨Z919,(R Z5603 u96 96),Z919,Z919⟩,⟨(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R Z7729 u44 44) u108 108),(R (R (R Z2238 u105 105) u108 108) u123 123),(R (R (R Z2238 u105 105) u108 108) u123 123)⟩,Z3895,Z5002⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5179 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z1365 u25 25) u28 28),(R Z5781 u124 124),(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,(R u127 Z2865 127),(R Z4434 u96 96)⟩,⟨⟨(R u90 Z483 90),(R (R Z5433 u91 91) u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1760,Z6751,Z1760,Z1760⟩,Z3425,(R (R Z4754 u84 84) u93 93)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5538 u93 93),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1986 7),(R Z7353 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3762,(R Z4913 u84 84)⟩,⟨⟨Z1041,(R (R Z5623 u96 96) u124 124),Z1041,Z1041⟩,⟨Z2406,(R Z7815 u52 52),Z2406,Z2406⟩,(R Z4022 u112 112),(R Z5036 u112 112)⟩⟩,⟨⟨⟨Z295,(R Z5226 u93 93),Z295,Z295⟩,⟨Z1555,(R Z5830 u124 124),Z1555,Z1555⟩,(R u62 (R u57 Z2970 57) 62),Z4473⟩,⟨⟨Z551,(R Z5469 u91 91),Z551,Z551⟩,⟨Z1816,(R (R Z6859 u44 44) u108 108),Z1816,Z1816⟩,Z3498,(R (R Z4800 u91 91) u96 96)⟩,⟨⟨(R u71 Z746 71),(R (R Z5559 u93 93) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2047,(R (R Z7479 u44 44) u108 108),Z2047,Z2047⟩,Z3823,(R (R Z4953 u91 91) u96 96)⟩,⟨⟨(R Z1100 u54 54),(R (R (R Z5650 u96 96) u120 120) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u57 Z2522 57),Z4102,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5111 u84 84) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1165 71),Z5693,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2661 u113 113) u123 123),Z4214⟩,⟨⟨(R u7 Z336 7),(R Z5256 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1718,Z6041,Z1718,Z1718⟩,(R u127 Z3257 127),(R Z4654 u112 112)⟩,⟨⟨Z599,(R (R (R Z5506 u91 91) u120 120) u124 124),Z599,Z599⟩,⟨Z1873,(R (R Z7064 u44 44) u108 108),Z1873,Z1873⟩,Z3616,(R Z4828 u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5590 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R Z7614 u44 44) u108 108),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,Z3863,(R Z4981 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5155 u84 84) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1230 u84 84) u96 96) u120 120),(R Z5741 u124 124),(R (R (R Z1230 u84 84) u96 96) u120 120),(R (R (R Z1230 u84 84) u96 96) u120 120)⟩,(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z4405 u93 93)⟩,⟨⟨(R u1 Z398 1),(R (R Z5419 u91 91) u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,(R (R Z6561 u28 28) u52 52),Z1746,Z1746⟩,Z3373,(R Z4733 u84 84)⟩,⟨⟨Z657,(R (R Z5525 u93 93) u112 112),Z657,Z657⟩,⟨Z1937,(R Z7225 u52 52),Z1937,Z1937⟩,Z3713,(R (R Z4887 u112 112) u124 124)⟩,⟨⟨Z940,(R Z5608 u96 96),Z940,Z940⟩,⟨Z2310,(R (R (R Z7759 u28 28) u44 44) u108 108),Z2310,Z2310⟩,Z3974,Z5008⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5187 u84 84) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1461,(R Z5794 u124 124),Z1461,Z1461⟩,Z2888,(R Z4445 u96 96)⟩,⟨⟨Z493,(R (R Z5438 u91 91) u96 96),Z493,Z493⟩,⟨Z1765,(R Z6783 u28 28),Z1765,Z1765⟩,Z3437,(R (R Z4761 u84 84) u112 112)⟩,⟨⟨(R u7 Z714 7),(R Z5543 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u71 Z2007 71),(R Z7375 u52 52),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3778,(R (R Z4918 u84 84) u120 120)⟩,⟨⟨(R (R Z1070 u81 81) u93 93),(R (R Z5630 u96 96) u124 124),(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R u127 Z2439 127),(R (R Z7829 u44 44) u108 108),(R u127 Z2439 127),(R u127 Z2439 127)⟩,(R Z4050 u84 84),(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5230 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1564,(R Z5838 u112 112),Z1564,Z1564⟩,(R u57 Z3022 57),(R Z4526 u112 112)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z5478 u91 91) u120 120),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1822,(R (R (R Z6879 u44 44) u52 52) u108 108),Z1822,Z1822⟩,Z3521,(R (R Z4806 u91 91) u112 112)⟩,⟨⟨Z770,(R (R Z5563 u93 93) u120 120),Z770,Z770⟩,⟨(R (R Z2080 u112 112) u120 120),Z7505,(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,Z3828,(R Z4960 u91 91)⟩,⟨⟨Z1108,(R Z5660 u120 120),Z1108,Z1108⟩,(R (R Z2586 u52 52) u54 54),(R Z4122 u84 84),(R (R (R Z5089 u84 84) u91 91) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20018 ok20018)
