import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s35597 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375437) (lf 6272613645666841002010) (lf 57349)) (node (lf 87046201075363972785569808) (lf 1144014369366392856) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 140200551833775) (lf 981883680853688372) (lf 140200551833775) (lf 140200551833775)) (node (lf 1603336999258325028) (lf 9372063010803357253738) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3359103) (lf 7305793455477668479024) (lf 1155211)) (node (lf 12416508069) (lf 8633850931400998748188) (lf 12416508069) (lf 12416508069)) (node (lf 1663051) (lf 8486457137089800208438) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 6051252706886319079432) (lf 1957999) (lf 1957999))) (node (node (lf 7674638256168252833928) (lf 864791188308672523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468971) (lf 8634058096983858167836) (lf 7449468971) (lf 7449468971)) (node (lf 6107586579) (lf 8486529200181396406336) (lf 6107586579) (lf 6107586579)) (node (lf 2007221) (lf 7231790286609372577804) (lf 2007221) (lf 2007221))) (node (node (lf 10537361555) (lf 1117015861950873696) (lf 10537361555) (lf 10537361555)) (node (lf 11437512784544503578662) (lf 954857684774584364) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101305051) (lf 9372062998708729348180) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 7674539170375017906196) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3473755) (lf 891813891624452122) (lf 1597573)) (node (lf 2885984291) (lf 126450682920984) (lf 2885984291) (lf 2885984291)) (node (lf 106115221553312) (lf 9371900851529957670964) (lf 106115221553312) (lf 106115221553312)) (node (lf 16040911075) (lf 1103475377529241626) (lf 16040911075) (lf 16040911075))) (node (node (lf 774704907479523466) (lf 136348502523928) (lf 999913478834339920) (lf 774704907479523466)) (node (lf 1515657) (lf 9371756723147742019612) (lf 1515657) (lf 1515657)) (node (lf 44535388921869) (lf 9150611981338590085174) (lf 44535388921869) (lf 44535388921869)) (node (lf 140203773485287) (lf 8781388844198808289288) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801122323) (lf 1008911876090232843) (lf 46732801122323) (lf 46732801122323)) (node (lf 62126769446957) (lf 9150666010240467468316) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098995421161226388) (lf 1053958868151468108) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 7453178237092054122508) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946329101) (lf 810733698323546136) (lf 1946329101) (lf 1946329101)) (node (lf 12416639157) (lf 8265123224305089069100) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862875) (lf 1053968763756265558) (lf 140202833862875) (lf 140202833862875)) (node (lf 3473693) (lf 7674728321559367811092) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483134469) (lf 3424615) (lf 7305793446681575456800) (lf 2483134469)) (node (lf 10773348923200854310916) (lf 131948912230424) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5704818755) (lf 8412724202890844700724) (lf 5704818755) (lf 5704818755)) (node (lf 2040039) (lf 7305541231908302716936) (lf 2040039) (lf 2040039))) (node (node (lf 1695889) (lf 1144000075715018763) (lf 8781587036667273412678) (lf 1695889)) (node (lf 1417261) (lf 8043645193033766928412) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 1080969471202000960) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 855785093397463048) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 954848892909928580) (lf 116557292945492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953460881) (lf 7084369473998944649260) (lf 12953460881) (lf 12953460881)) (node (lf 6510272537) (lf 1144037459110920268) (lf 6510272537) (lf 6510272537)) (node (lf 1720444884026638398) (lf 8191120057635816423436) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990879889489035404) (lf 94563100622872) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12752076954) (lf 9371972904725949218860) (lf 12752076954) (lf 12752076954)) (node (lf 6510223393) (lf 8855464095949909688410) (lf 6510223393) (lf 6510223393)) (node (lf 3309867) (lf 8781370837496880168982) (lf 3309867) (lf 3309867)))) (node (node (node (lf 73735) (lf 3391859) (lf 936849888703545382) (lf 73735)) (node (lf 125905692565637) (lf 1117018059967332376) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 9150666023434607001652) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130307900137643) (lf 6051207670890045292552) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 864790093561856052) (lf 2214731785) (lf 2214731785)) (node (lf 130303739125901) (lf 8265096193911231774748) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1053947873035206720) (lf 62128917192781) (lf 62128917192781)) (node (lf 679987) (lf 7453376393276635529224) (lf 679987) (lf 679987))) (node (node (lf 18143619768341) (lf 128649974693899) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482805) (lf 8265006130714777223212) (lf 1482805) (lf 1482805)) (node (lf 50033349713947) (lf 8265123246295321624660) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 8781541968785162420236) (lf 3482023) (lf 3482023))) (node (node (lf 10671579287) (lf 981883680853491736) (lf 10671579287) (lf 10671579287)) (node (lf 11732696719620923834398) (lf 8855256909476329340980) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 7181492323) (lf 9150639026026098540640) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 891813891356016662) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3490125) (lf 7453205266386399789082) (lf 548869)) (node (lf 106113677893777) (lf 981890277923356696) (lf 106113677893777) (lf 106113677893777)) (node (lf 4362592305) (lf 1053941275965358132) (lf 4362592305) (lf 4362592305)) (node (lf 125909316706469) (lf 1103489669972656136) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155085) (lf 3473791) (lf 891817192172601406) (lf 1155085)) (node (lf 12416508041) (lf 6715425576528734748700) (lf 12416508041) (lf 12416508041)) (node (lf 99740291179273090748661770) (lf 1008906378532274230) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324327) (lf 7010483398720960593928) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812127763) (lf 1026920777309929483) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8634085118581622439964) (lf 11879702699) (lf 11879702699)) (node (lf 14698569923) (lf 8634112159970596012096) (lf 14698569923) (lf 14698569923)) (node (lf 8121147479) (lf 8191020978444014092300) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698143899) (lf 1080989262411497483) (lf 14698143899) (lf 14698143899)) (node (lf 101717107957911) (lf 8634031084182186917932) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101304989) (lf 1117012562409111638) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 7674566191972782178324) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335435) (lf 3342687) (lf 7674737332057157451802) (lf 1335435)) (node (lf 15235063971) (lf 1008922871206674456) (lf 15235063971) (lf 15235063971)) (node (lf 97322144410151951708749891) (lf 1035926877187522612) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 16040911015) (lf 1103490773510832196) (lf 16040911015) (lf 16040911015))) (node (node (lf 385041) (lf 810733703893778460) (lf 8191237178713918963774) (lf 385041)) (node (lf 10994466657705893576714) (lf 819740899860201500) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12248998395249496195084) (lf 9371981917422762115126) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 140203773485231) (lf 7305658325498614562824) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801187861) (lf 1116998268757737479) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 7084360466799689891884) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376054855) (lf 123151745466444) (lf 6376054855) (lf 6376054855)) (node (lf 25233924214) (lf 7231844329804901122060) (lf 25233924214) (lf 25233924214))) (node (node (lf 121506840682651) (lf 954848888546885656) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711622839) (lf 8855419034664868462636) (lf 16711622839) (lf 16711622839)) (node (lf 140202699612367) (lf 1080992560946430038) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277089) (lf 7674755343157132083220) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 3441003) (lf 936849888569327652) (lf 4630814725)) (node (lf 15369281699) (lf 1026940568519524376) (lf 15369281699) (lf 15369281699)) (node (lf 6778691653) (lf 9150593965840568942644) (lf 6778691653) (lf 6778691653)) (node (lf 2040049) (lf 5534689829625983565832) (lf 2040049) (lf 2040049))) (node (node (lf 1302663) (lf 94563100622859) (lf 1302663) (lf 1302663)) (node (lf 3020251173) (lf 8633941003393546321948) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 8043735284817523802176) (lf 14027448519) (lf 14027448519)) (node (lf 16175194321) (lf 936849886690279432) (lf 16175194321) (lf 16175194321))) (node (node (lf 954862087519248516) (lf 1008922874092453972) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827497320592) (lf 8043600165833586163756) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 794709) (lf 1117019159478976588) (lf 794709) (lf 794709)) (node (lf 140203773386943) (lf 7453277316283856453644) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 1008900880973791256) (lf 4228128799) (lf 4228128799)) (node (lf 532509) (lf 8855491092258906521644) (lf 532509) (lf 532509)) (node (lf 123710025113761) (lf 9150639022727563657306) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244337) (lf 8191093041535610290198) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122439) (lf 3539315) (lf 7453376409769309945894) (lf 1122439)) (node (lf 56628540203047) (lf 1117024657037197336) (lf 56628540203047) (lf 56628540203047)) (node (lf 126457663250566) (lf 7822284278442500816950) (lf 126457663250566) (lf 126457663250566)) (node (lf 1071986469458690250) (lf 7231799291609604079624) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436088337) (lf 98961818288139) (lf 5436088337) (lf 5436088337)) (node (lf 792728653582860428) (lf 8855392004271011168284) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132506252353681) (lf 8265123235300205346880) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007251) (lf 7674755336560062316552) (lf 2007251) (lf 2007251))) (node (node (lf 2214797335) (lf 1008926169741606923) (lf 2214797335) (lf 2214797335)) (node (lf 101716973740181) (lf 8855301941074556616748) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558295504352788506) (lf 8486511196778003169364) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 8781650055176219508748) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 1053941275965161496) (lf 14966579351) (lf 14966579351)) (node (lf 12953575599) (lf 7822284277342989189172) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 9372063005305799114848) (lf 15369789635) (lf 15369789635)) (node (lf 3547567) (lf 1071957876451164182) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 828753601236353050) (lf 548875)) (node (lf 864779649745649808) (lf 1053947873035026456) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 106115691389105) (lf 954862082821095476) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497435301) (lf 1103463281961631756) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 85770966892568) (lf 936856486981271620) (lf 81000834017446539126980612)) (node (lf 11879620745) (lf 810733700605444124) (lf 11879620745) (lf 11879620745)) (node (lf 129207314800843) (lf 1144014369366655030) (lf 129207314800843) (lf 129207314800843)) (node (lf 110620845065368920025317422) (lf 8781370829800298774536) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 105558217064459) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 8634103132980131954716) (lf 11745452199) (lf 11745452199)) (node (lf 5704933397) (lf 8855491103254022799424) (lf 5704933397) (lf 5704933397)) (node (lf 8523800631) (lf 6493929530858903093260) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 1080992560946429963) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841239) (lf 981879282807259180) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825498701915) (lf 1053965465221333078) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227927) (lf 7674638249566820237332) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3375461) (lf 7305658338692754096160) (lf 1597603)) (node (lf 15235113123) (lf 1080980466318344216) (lf 15235113123) (lf 15235113123)) (node (lf 15235326147) (lf 1144013269855027252) (lf 15235326147) (lf 15235326147)) (node (lf 135805726941383) (lf 5460866824533992112136) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 385055) (lf 864776894657298443) (lf 8781587032269226901566) (lf 385055)) (node (lf 11745468587) (lf 8486322014807327686684) (lf 11745468587) (lf 11745468587)) (node (lf 1695823) (lf 9372026953419035902006) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017710) (lf 6494019600652427411464) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 99516339626131) (lf 5771984907) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460911) (lf 8043591158634331406380) (lf 12953460911) (lf 12953460911)) (node (lf 52232641372183) (lf 136347495612492) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 7231862344203410636812) (lf 2007261) (lf 2007261))) (node (node (lf 88521223348365) (lf 1035913683047514136) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 8486511174787770613804) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621479582) (lf 1144050653250650198) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3211559) (lf 8191048005539336503318) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221568645) (lf 3309935) (lf 7674737337554715590692) (lf 13221568645)) (node (lf 12148121765) (lf 1026943867054456856) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182341) (lf 9150611980239078457396) (lf 125908377182341) (lf 125908377182341)) (node (lf 1630363545429098570) (lf 7010429355525432049672) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 1008900880973791243) (lf 1695903) (lf 1695903)) (node (lf 26941055082509) (lf 954848888547278876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8634031095177303195712) (lf 14966972619) (lf 14966972619)) (node (lf 132507057660081) (lf 7305766411889671651336) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84022336846697872777953286) (lf 1053958870366240852) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1482931) (lf 8633895976193365557292) (lf 1482931) (lf 1482931)) (node (lf 696345) (lf 981901273039814740) (lf 696345) (lf 696345)) (node (lf 140203706269886) (lf 909828289194442764) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375596059) (lf 1080958476085461016) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 9372062976718496792620) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 8634103170363527299168) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375413) (lf 8191102048734865047574) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1122313) (lf 3424633) (lf 7305703380186586021930) (lf 1122313)) (node (lf 88859811120685952352403462) (lf 6715389547731715719196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294601) (lf 8486367065097252634678) (lf 4765294601) (lf 4765294601)) (node (lf 1071985919098699946) (lf 8781325793804024987656) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 1026919677798285323) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 1026906483659030556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898670224) (lf 8855419045659984740416) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023603) (lf 5682263784414951669772) (lf 2023603) (lf 2023603))) (node (node (lf 1677893641) (lf 1053962166686400523) (lf 1677893641) (lf 1677893641)) (node (lf 1098979476296319124) (lf 94563771973676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122610245066955) (lf 9371954912317672259668) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 7231799298206673846292) (lf 3195149) (lf 3195149))) (node (node (lf 35736342732825) (lf 864791188308672536) (lf 35736342732825) (lf 35736342732825)) (node (lf 140200686117047) (lf 8412580087702768582708) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007331) (lf 9150666049822886068324) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 7674728322658879438870) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1106053) (lf 3424599) (lf 7010555466210603302938) (lf 1106053)) (node (lf 1008911880453079184) (lf 116553870311448) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869299194036617376) (lf 8486457135990288580660) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029808136231) (lf 1103475377126588436) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 123154362794008) (lf 936857586492899398) (lf 95118293049477)) (node (lf 1351817) (lf 8486313007608072929308) (lf 1351817) (lf 1351817)) (node (lf 1053962173398212746) (lf 8486511180285328752694) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507192090799) (lf 7305649318299359805448) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12013756563) (lf 105558888153099) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8855473069064303984668) (lf 16040452263) (lf 16040452263)) (node (lf 117112149942421) (lf 9372062987713613070400) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 6272586616372495335436) (lf 17114800375) (lf 17114800375))) (node (node (lf 1946378253) (lf 1144046255204073483) (lf 1946378253) (lf 1946378253)) (node (lf 9076626847213796245654) (lf 1053936877918928940) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938719) (lf 1035953265466703958) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195163) (lf 1071957876316946452) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1409359877) (lf 3506533) (lf 882806692772347936) (lf 1409359877)) (node (lf 55528894275619) (lf 123151745466392) (lf 55528894275619) (lf 55528894275619)) (node (lf 14161633475) (lf 8634058110177997701172) (lf 14161633475) (lf 14161633475)) (node (lf 16711999717) (lf 6051162634893771505672) (lf 16711999717) (lf 16711999717))) (node (node (lf 1187979) (lf 1053928081825431563) (lf 8191291225207982391364) (lf 1187979)) (node (lf 15772000427) (lf 9371765730346996776988) (lf 15772000427) (lf 15772000427)) (node (lf 7449747535) (lf 981890277923455040) (lf 7449747535) (lf 7449747535)) (node (lf 9372022478413690945710) (lf 7305703361494888349704) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117108525670533) (lf 128649974611979) (lf 117108525670533) (lf 117108525670533)) (node (lf 16174686381) (lf 8633886968994110799916) (lf 16174686381) (lf 16174686381)) (node (lf 8120885333) (lf 1026943867054456908) (lf 8120885333) (lf 8120885333)) (node (lf 69826438225983) (lf 7010528436916257636364) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 720662262378037388) (lf 1144000075715018776) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819194011) (lf 9371954890327439704108) (lf 12819194011) (lf 12819194011)) (node (lf 1843297) (lf 8855446081551400173658) (lf 1843297) (lf 1843297)) (node (lf 3326247) (lf 828750302432985110) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3457393) (lf 855785095410728998) (lf 11074183301)) (node (lf 15369412773) (lf 1117015860944044056) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276495052932) (lf 9150620987438333214772) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13355938164155175485482) (lf 7674512142180183867400) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 1080958476085461003) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292621) (lf 1053928081825824796) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 981890277923536960) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931))) (node (node (lf 86871553228934) (lf 123154362794070) (lf 86871553228934) (lf 86871553228934)) (node (lf 12282388643) (lf 864785691555921964) (lf 12282388643) (lf 12282388643)) (node (lf 8120967193) (lf 1053958868151484500) (lf 8120967193) (lf 8120967193)) (node (lf 3227907) (lf 7305793435686459179020) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 864790088797028376) (lf 10805829787) (lf 10805829787)) (node (lf 69823350956063) (lf 8043600170231632674868) (lf 69823350956063) (lf 69823350956063)) (node (lf 6913040483) (lf 8855473106447699329120) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 8191147084731138834454) (lf 3522869) (lf 3522869)))) (node (node (node (lf 106507) (lf 3539321) (lf 936849889374634032) (lf 106507)) (node (lf 12282355879) (lf 774704903586414620) (lf 12282355879) (lf 12282355879)) (node (lf 663621) (lf 1008906378532192310) (lf 663621) (lf 663621)) (node (lf 16175177957) (lf 828747002958528520) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940553) (lf 1116991671687872519) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 1116978477548617756) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 8634085138372831739968) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 6272559594774731063308) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 85232590831888008332066826) (lf 1026943867054456843) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638307680279) (lf 1053936877918847020) (lf 34638307680279) (lf 34638307680279)) (node (lf 999920078253867210) (lf 9150639019429028773972) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 8191029990041315360788) (lf 3162383) (lf 3162383))) (node (node (lf 87045020344130017658339344) (lf 1008906378532012056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12819292319) (lf 9150449850652492824628) (lf 12819292319) (lf 12819292319)) (node (lf 1876069) (lf 9150666050922397696102) (lf 1876069) (lf 1876069)) (node (lf 3342663) (lf 7674755344256643710998) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 828750302701420570) (lf 90117)) (node (lf 106113677910173) (lf 105558217064472) (lf 106113677910173) (lf 106113677910173)) (node (lf 140200551833759) (lf 1008905279020564532) (lf 140200551833759) (lf 140200551833759)) (node (lf 1603336999258325028) (lf 9372063014101892137072) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1269899) (lf 3383707) (lf 7674737344151785357360) (lf 1269899)) (node (lf 1368229) (lf 8855211860285916020764) (lf 1368229) (lf 1368229)) (node (lf 58829979623499) (lf 9150539923744552026166) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856929895) (lf 6125039683181291503624) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1204243) (lf 100060658843659) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 8855419025868775440412) (lf 4228243495) (lf 4228243495)) (node (lf 14698586323) (lf 8634103152771341254720) (lf 14698586323) (lf 14698586323)) (node (lf 2023543) (lf 7305577262904345001996) (lf 2023543) (lf 2023543))) (node (node (lf 120407060603027) (lf 1117015860944044043) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578646) (lf 8043735273822407524396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853205) (lf 1026940568519524438) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 828750302298767380) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204359) (lf 3490139) (lf 936849887898239002) (lf 1204359)) (node (lf 3422855203) (lf 131948912148504) (lf 3422855203) (lf 3422855203)) (node (lf 4765294659) (lf 981883680853770292) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 1103492969715548186) (lf 15504007367) (lf 15504007367))) (node (node (lf 774704907278172292) (lf 136347495104523) (lf 1071971072872398928) (lf 774704907278172292)) (node (lf 828759099600830600) (lf 7084369465202851627036) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 42336231399437) (lf 9371972910223507357750) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411994831) (lf 6494001586253917896712) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 29139004497941) (lf 1026926274868150283) (lf 29139004497941) (lf 29139004497941)) (node (lf 62125695672337) (lf 9372026939125384740892) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002017000365523092) (lf 1080980466318344268) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 7674539165976971395084) (lf 16577781943) (lf 16577781943))) (node (node (lf 10477894764999764770828) (lf 819740897712504856) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136901614297269) (lf 8412697176895033917484) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195679) (lf 1080990361923141718) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522845) (lf 8191237155624174780436) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630618117) (lf 3457383) (lf 7674728328156437577760) (lf 4630618117)) (node (lf 10773348927599370608644) (lf 136347495612440) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 55530505150531) (lf 8486511179185817124916) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081637) (lf 7453115184498247565320) (lf 16712081637) (lf 16712081637))) (node (node (lf 1302667) (lf 810742494416699403) (lf 8191291228506517274698) (lf 1302667)) (node (lf 26941055131685) (lf 8265006121918684200988) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 1116998268757835840) (lf 7449731143) (lf 7449731143)) (node (lf 1657386792661942320) (lf 882806691161735176) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954862087519248530) (lf 981901273039798283) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 16174817457) (lf 819749695282135084) (lf 16174817457) (lf 16174817457)) (node (lf 991319) (lf 1035953265466703948) (lf 991319) (lf 991319)) (node (lf 140204310388959) (lf 8781415867995595816972) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302559) (lf 954857684640038936) (lf 1302559) (lf 1302559)) (node (lf 11946770586) (lf 8634112148975479734316) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401457250336) (lf 9150612001129799385178) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391789) (lf 6272631657866327261206) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3424627) (lf 999900283486847014) (lf 188423)) (node (lf 125906229436549) (lf 1144039658134208536) (lf 125906229436549) (lf 125906229436549)) (node (lf 113263053914246) (lf 9372026952319524274228) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411962059) (lf 6493929528659879837704) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 864790088797028363) (lf 3288473609) (lf 3288473609)) (node (lf 97318390243469) (lf 8412670146501176623132) (lf 97318390243469) (lf 97318390243469)) (node (lf 7584096337) (lf 1080969471202082880) (lf 7584096337) (lf 7584096337)) (node (lf 1666396739890462770) (lf 7674737322161552801800) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 13745439023113) (lf 131948912230411) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187621) (lf 8412580083304722071596) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224275530) (lf 8412697198885266473044) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3547567) (lf 7674755338759085572108) (lf 3547567) (lf 3547567))) (node (node (lf 12819095707) (lf 1008905279020367896) (lf 12819095707) (lf 12819095707)) (node (lf 96114251527134608588390430) (lf 9150404814656219037748) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181459523) (lf 9371999954911015813216) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 909828289865531414) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 155655) (lf 3539277) (lf 7674566195271317061658) (lf 155655)) (node (lf 123705863938193) (lf 1008911876090232856) (lf 123705863938193) (lf 123705863938193)) (node (lf 4362592289) (lf 1080962874132234292) (lf 4362592289) (lf 4362592289)) (node (lf 15906676933) (lf 1103490769484300296) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3506559) (lf 999903583229689918) (lf 42334217805837)) (node (lf 1515687) (lf 7084360458003596869660) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 1026920777310191670) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 7231844327605877866504) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10134659219) (lf 1053942375476805643) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 9150593952646429409308) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 8855473088855513284672) (lf 14698569875) (lf 14698569875)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698111123) (lf 1117018059967332363) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091751) (lf 8855392013067104190508) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 1144034160575987798) (lf 14832803997) (lf 14832803997)) (node (lf 3293461) (lf 828753600833699860) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3473761) (lf 7674755346455666966554) (lf 1597579)) (node (lf 11476983971) (lf 1026937269984591896) (lf 11476983971) (lf 11476983971)) (node (lf 13356277955) (lf 1053941275965440052) (lf 13356277955) (lf 13356277955)) (node (lf 16577781959) (lf 1103496271203270726) (lf 16577781959) (lf 16577781959))) (node (node (lf 647185) (lf 810733698323546123) (lf 7453376422963449479230) (lf 647185)) (node (lf 90068884478223274941366282) (lf 8043600157037493141532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495239061920104460) (lf 8855491097756464660534) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 140203773452495) (lf 7453232278088559411208) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 1116998268757737483) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702701) (lf 810742496027377708) (lf 11879702701) (lf 11879702701)) (node (lf 6376054807) (lf 125351037157452) (lf 6376054807) (lf 6376054807)) (node (lf 16712130745) (lf 7305631306099873546252) (lf 16712130745) (lf 16712130745))) (node (node (lf 86322065875085) (lf 85767678558232) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 9150566939844758159404) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612319) (lf 1117021358502264918) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195173) (lf 8191291198819703324692) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3457387) (lf 7305793448880598712356) (lf 9463472261)) (node (lf 99517413499043) (lf 1080983764853276696) (lf 99517413499043) (lf 99517413499043)) (node (lf 55531042086981) (lf 9371954894725486215220) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 5682263782215928414216) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433735) (lf 954857684640038923) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 8855301932278463594524) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 8265096213702441074752) (lf 14966989007) (lf 14966989007)) (node (lf 16175194289) (lf 999900281473581064) (lf 16175194289) (lf 16175194289))) (node (node (lf 1237015) (lf 1026937269984591883) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 8264961094718503436332) (lf 1466419) (lf 1466419)) (node (lf 8120967253) (lf 1117024657037197388) (lf 8120967253) (lf 8120967253)) (node (lf 140204243271902) (lf 855785093665898508) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 6375612447) (lf 1026915279751708696) (lf 6375612447) (lf 6375612447)) (node (lf 434221) (lf 9150638997438796218412) (lf 434221) (lf 434221)) (node (lf 123709890896033) (lf 9150666044325327929434) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260721) (lf 828753600967917590) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1237127) (lf 3252619) (lf 7674737338654227218470) (lf 1237127)) (node (lf 10846928735012479320070) (lf 1144046255204073496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 864791189785149494) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458690218) (lf 7305586267904576503816) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436219409) (lf 981883680853491723) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 9150539909450900865052) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 131956429430990) (lf 8412697187890150195264) (lf 131956429430990) (lf 131956429430990)) (node (lf 2007219) (lf 8191291192222633558024) (lf 2007219) (lf 2007219))) (node (node (lf 1677910025) (lf 1026940568519524359) (lf 1677910025) (lf 1677910025)) (node (lf 99517816152213) (lf 9150449846254446313516) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350219) (lf 8634085149367948017748) (lf 122610379350219) (lf 122610379350219)) (node (lf 3260681) (lf 5903633724897170210836) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 1080962874132037656) (lf 14966841503) (lf 14966841503)) (node (lf 12953575583) (lf 864790090273521716) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 9150621013826612281444) (lf 15369789603) (lf 15369789603)) (node (lf 3457347) (lf 7305766419586253045782) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 7453250302382673575962) (lf 286739)) (node (lf 1008894837821505680) (lf 1080969471201902616) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 106115691389089) (lf 8043735278220454035508) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003074083391570215076) (lf 1103466580496564236) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000834017453136196747268) (lf 85763786211339) (lf 999906881764573252) (lf 81000834017453136196747268)) (node (lf 1450149) (lf 8043591149838238384156) (lf 1450149) (lf 1450149)) (node (lf 129207314768067) (lf 8412697182392592056374) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090855) (lf 6272631650169745866760) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10403111059) (lf 954868679756480519) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 9150611967044938924060) (lf 12819226795) (lf 12819226795)) (node (lf 5704818709) (lf 9150639008433912496192) (lf 5704818709) (lf 5704818709)) (node (lf 7986798679) (lf 7305586270103599759372) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 1117021358502264843) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 1008900880974135340) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701911) (lf 1080987063388209238) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 882806691967041556) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7305676353091263610912) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1117009263874179096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624729795) (lf 8265123228703135580212) (lf 13624729795) (lf 13624729795)) (node (lf 131407143297191) (lf 5534653800828964536328) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647199) (lf 85767007469579) (lf 7674737355146901635140) (lf 647199)) (node (lf 129204361732267) (lf 8633895967397272535068) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436465227) (lf 9372062982216054931510) (lf 5436465227) (lf 5436465227)) (node (lf 8855513644349823500462) (lf 7674611221371986198536) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 117108525670547) (lf 119852807847947) (lf 117108525670547) (lf 117108525670547)) (node (lf 132504104607919) (lf 8264952087519248678956) (lf 132504104607919) (lf 132504104607919)) (node (lf 103367511432038389123694614) (lf 139646433149004) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1941725) (lf 828753600296828940) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682645) (lf 1053928081825431576) (lf 121506840682645) (lf 121506840682645)) (node (lf 1116998273120780468) (lf 8634085127377715462188) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9371954918371161129118) (lf 8412724223781565628506) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3227943) (lf 6051252714582900473878) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000375941) (lf 3375473) (lf 8191246171619522560036) (lf 10000375941)) (node (lf 11611185285) (lf 1035951066443415576) (lf 11611185285) (lf 11611185285)) (node (lf 125358554259650) (lf 9371972909123995729972) (lf 125358554259650) (lf 125358554259650)) (node (lf 1630363545429098538) (lf 7231790284410349322248) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 1008900883859898412) (lf 1695919) (lf 1695919)) (node (lf 3020201997) (lf 85767678951452) (lf 3020201997) (lf 3020201997)) (node (lf 16040714443) (lf 8855392024062220468288) (lf 16040714443) (lf 16040714443)) (node (lf 16174948529) (lf 7453340364479616499720) (lf 16174948529) (lf 16174948529))) (node (node (lf 84023517438318590189256710) (lf 1117009263874179083) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170915) (lf 8855256905078282829868) (lf 12148170915) (lf 12148170915)) (node (lf 8120868889) (lf 1008922871206690900) (lf 8120868889) (lf 8120868889)) (node (lf 1148553160883421374) (lf 936849886958714892) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 4228112407) (lf 1116987273641295896) (lf 4228112407) (lf 4228112407)) (node (lf 35738356211743) (lf 819754093328646196) (lf 35738356211743) (lf 35738356211743)) (node (lf 123709957996704) (lf 9150612004428334268512) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391797) (lf 6494019608349008805910) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3449251) (lf 7674737340853250474026) (lf 9739988966106397196292)) (node (lf 11745419427) (lf 7084324429206577840156) (lf 11745419427) (lf 11745419427)) (node (lf 663623) (lf 8855301946572114755638) (lf 663623) (lf 663623)) (node (lf 16175177963) (lf 5903651732698609958920) (lf 16175177963) (lf 16175177963))) (node (node (lf 14026940557) (lf 1053941275965161483) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1035913683047989276) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670224) (lf 9150566950839874437184) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1859795) (lf 5903624713299868942348) (lf 1859795) (lf 1859795))) (node (node (lf 2214797321) (lf 1080983764853276683) (lf 2214797321) (lf 2214797321)) (node (lf 1098977826827436180) (lf 981879282807177260) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122610245066907) (lf 8855464092651374805076) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 7305586274501646270484) (lf 3244301) (lf 3244301))) (node (node (lf 53328528777241) (lf 100060658843672) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200686117039) (lf 8486367063997741006900) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442819) (lf 9372063007504822370404) (lf 15772442819) (lf 15772442819)) (node (lf 3227975) (lf 7453376400973216923670) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 7305703371390492999706) (lf 1138821)) (node (lf 1008911880453062800) (lf 5771984920) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115624272048) (lf 8634031088580233429044) (lf 106115624272048) (lf 106115624272048)) (node (lf 13208400242012121219142) (lf 134702523645972) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6346382602072256233604) (lf 123151744958475) (lf 999907981276201030) (lf 6346382602072256233604)) (node (lf 12416589961) (lf 8633886960198017777692) (lf 12416589961) (lf 12416589961)) (node (lf 1053962173196812426) (lf 8855446061760190873654) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 140203907735783) (lf 7453223270889304653832) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14161240211) (lf 105562445103168) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 9150620974244193681436) (lf 16040583343) (lf 16040583343)) (node (lf 121510330671253) (lf 981901273039798348) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130791) (lf 828747003226963980) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888187405) (lf 1144050653250650123) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651826838) (lf 1080958476085805100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105784551419033653416149022) (lf 1080989262411497558) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 7674701299961603538964) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483101701) (lf 3539301) (lf 891813892027105312) (lf 2483101701)) (node (lf 55528894341157) (lf 125351037157400) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235375299) (lf 8855419039062914973748) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 6272523563778688778248) (lf 1892581) (lf 1892581))) (node (node (lf 1187975) (lf 1080949679992307723) (lf 8781587035567761784900) (lf 1187975)) (node (lf 15772016811) (lf 864776895462899740) (lf 15772016811) (lf 15772016811)) (node (lf 5302214727) (lf 1008911876090331200) (lf 5302214727) (lf 5302214727)) (node (lf 1974385) (lf 7453277314084833198088) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 131948912148491) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751766673) (lf 8855247897879028072492) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167513) (lf 1035951066443415628) (lf 5839167513) (lf 5839167513)) (node (lf 1720444884563640414) (lf 7305676342096147333132) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 990879889489084564) (lf 810742494416699416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12013887643) (lf 8486529189186280128556) (lf 12013887643) (lf 12013887643)) (node (lf 6510338129) (lf 9150593986731289870426) (lf 6510338129) (lf 6510338129)) (node (lf 3162411) (lf 7010483406417541988374) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3482023) (lf 882806693175001126) (lf 13221666949)) (node (lf 15369281669) (lf 1144037459110920216) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 9371981916323250487348) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407546245347) (lf 8191020976244990836744) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 1116987273641295883) (lf 2214731789) (lf 2214731789)) (node (lf 130304007577771) (lf 1080949679992700956) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 1008911876090413120) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7674728314962298044424) (lf 974899) (lf 974899))) (node (node (lf 100065692762246) (lf 123151745466379) (lf 100065692762246) (lf 100065692762246)) (node (lf 12282388627) (lf 7822284272944942678060) (lf 12282388627) (lf 12282388627)) (node (lf 991257) (lf 1080980466318360660) (lf 991257) (lf 991257)) (node (lf 3293443) (lf 7453376395475658784780) (lf 3293443) (lf 3293443))) (node (node (lf 10805829783) (lf 98961147199512) (lf 10805829783) (lf 10805829783)) (node (lf 69823216672815) (lf 8264961099116549947444) (lf 69823216672815) (lf 69823216672815)) (node (lf 7181475939) (lf 9150621011627589025888) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 8781442895090918227990) (lf 3359031) (lf 3359031)))) (node (node (node (lf 221195) (lf 3187075) (lf 7305766433879904206896) (lf 221195)) (node (lf 15503646887) (lf 8043555121041219354652) (lf 15503646887) (lf 15503646887)) (node (lf 5436383241) (lf 1116992771199696950) (lf 5436383241) (lf 5436383241)) (node (lf 16175177901) (lf 7305604282303086018568) (lf 16175177901) (lf 16175177901))) (node (node (lf 11879587985) (lf 1116991671687872523) (lf 11879587985) (lf 11879587985)) (node (lf 7449485359) (lf 1144000075715493916) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 8855446067257749012544) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 6493920523659648335884) (lf 2040053) (lf 2040053))) (node (node (lf 10404368998033136959498) (lf 1035951068926492768) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 30239992635415) (lf 1080958476085723180) (lf 30239992635415) (lf 30239992635415)) (node (lf 999920078253867162) (lf 9371999948313946046548) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 828747003763834900) (lf 3211535) (lf 3211535))) (node (node (lf 87046200935750735069642768) (lf 1026920777309929496) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 17114325175) (lf 9371810779537410097204) (lf 17114325175) (lf 17114325175)) (node (lf 55531981545509) (lf 9372026979807314968678) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195211) (lf 8191264178321450680342) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 7231844337501482516506) (lf 155653)) (node (lf 123705863954589) (lf 954868679756480536) (lf 123705863954589) (lf 123705863954589)) (node (lf 9371810785588483047582) (lf 1026919677798481972) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 195719848296484) (lf 1103463281693196296) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1400971) (lf 3408255) (lf 8191246178216592326704) (lf 1400971)) (node (lf 12416589991) (lf 9150359765465805717532) (lf 12416589991) (lf 12416589991)) (node (lf 58829174300739) (lf 9371900852629469298742) (lf 58829174300739) (lf 58829174300739)) (node (lf 69826572574827) (lf 6493974564656153624584) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1543675923) (lf 954863182198259723) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 9150566931048665137180) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 9150611986836148224064) (lf 14295916739) (lf 14295916739)) (node (lf 8523817079) (lf 7453151215494289850380) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698127515) (lf 1144037459110920203) (lf 14698127515) (lf 14698127515)) (node (lf 11437512780695877238806) (lf 8265096202707324796972) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853149) (lf 1053962166686400598) (lf 14832853149) (lf 14832853149)) (node (lf 3178773) (lf 7231844334202947633172) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597575) (lf 3277151) (lf 7674701303260138422298) (lf 1597575)) (node (lf 2886000675) (lf 136347495530520) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1008905279020646452) (lf 5033730115) (lf 5033730115)) (node (lf 16577847527) (lf 1103489671583268896) (lf 16577847527) (lf 16577847527))) (node (node (lf 139275) (lf 136348770959384) (lf 1071978769453793374) (lf 139275)) (node (lf 1400875) (lf 819740899189112860) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 8855473083357955145782) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994799) (lf 828753600028393480) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 46731190542357) (lf 1053947873035026443) (lf 46731190542357) (lf 46731190542357)) (node (lf 11215908654132681342992) (lf 9372062967922403770396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653250196) (lf 1117009263874179148) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1144050661371723958) (lf 6272613637970259607564) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 88521223397525) (lf 864776894657298456) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526455) (lf 8486484153190006341676) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862863) (lf 1117019159478976598) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178785) (lf 7674737328758622568468) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483200005) (lf 3359083) (lf 7674737335355692335136) (lf 2483200005)) (node (lf 11611185315) (lf 139646433148952) (lf 11611185315) (lf 11611185315)) (node (lf 5704884293) (lf 8634085131775761973300) (lf 5704884293) (lf 5704884293)) (node (lf 1974501) (lf 7674476113383164837896) (lf 1974501) (lf 1974501))) (node (node (lf 1433739) (lf 819749693805658123) (lf 8781650092559614853200) (lf 1433739)) (node (lf 3288703019) (lf 8412580074508629049372) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 1144019866924712000) (lf 7449862223) (lf 7449862223)) (node (lf 202317723467824) (lf 891813890416492552) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 954862087049461892) (lf 1008922871206674439) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16174686353) (lf 7822239236948668891180) (lf 16174686353) (lf 16174686353)) (node (lf 712729) (lf 1117018059967332428) (lf 712729) (lf 712729)) (node (lf 140204310388927) (lf 828759097855049740) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846491) (lf 94563771711512) (lf 2214846491) (lf 2214846491)) (node (lf 532533) (lf 9150620983040286703660) (lf 532533) (lf 532533)) (node (lf 123710025212113) (lf 9371972930014716657754) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 6493992586751244533782) (lf 3178801) (lf 3178801)))) (node (node (node (lf 319495) (lf 3473779) (lf 1071957877524906022) (lf 319495)) (node (lf 8412526040113556504708) (lf 1117019159478976536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035941177349128326) (lf 9372062981116543303732) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407411962027) (lf 828744803935240200) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 98961147199499) (lf 5435957257) (lf 5435957257)) (node (lf 130304007577741) (lf 8486457122796149047324) (lf 130304007577741) (lf 130304007577741)) (node (lf 101553901350691461298487312) (lf 1116998268757917760) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023669) (lf 8191246156226359771144) (lf 2023669) (lf 2023669))) (node (node (lf 1677910037) (lf 136347495612427) (lf 1677910037) (lf 1677910037)) (node (lf 3557072917) (lf 8486367059599694495788) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275482) (lf 9150566961834990714964) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 8191264172823892541452) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1026919677798285336) (lf 14966579355) (lf 14966579355)) (node (lf 11732696719070564040734) (lf 9371765743541136310324) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15504023779) (lf 9150666047623862812768) (lf 15504023779) (lf 15504023779)) (node (lf 3309887) (lf 936849887629803542) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 155659) (lf 3342673) (lf 7305649328194964455450) (lf 155659)) (node (lf 123708011454621) (lf 1026926274868150296) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356162593) (lf 1116991671688069172) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 1103496267042521096) (lf 15906676901) (lf 15906676901))) (node (node (lf 80999653353768227677749252) (lf 85771235328007) (lf 891820490707484740) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 810733699934355484) (lf 1368201) (lf 1368201)) (node (lf 120410416439491) (lf 1080963973643943990) (lf 120410416439491) (lf 120410416439491)) (node (lf 61030076833839) (lf 7305631303900850290696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10403094675) (lf 1080963973643681803) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 9371954881531346681884) (lf 12819243183) (lf 12819243183)) (node (lf 981901281160872082) (lf 9150620994035402981440) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800679) (lf 6051207673089068548108) (lf 8523800679) (lf 8523800679))) (node (node (lf 8043492070650799079562) (lf 1144039658134208523) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 9150539918246993887276) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1026943867054456918) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 7674593213570546450452) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3490145) (lf 7305649331493499338784) (lf 1335443)) (node (lf 12013854883) (lf 1035944469373550616) (lf 12013854883) (lf 12013854883)) (node (lf 13624713411) (lf 1080962874132316212) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 1103503967784779846) (lf 15503777959) (lf 15503777959))) (node (node (lf 385035) (lf 810733704162213916) (lf 7674737351848366751806) (lf 385035)) (node (lf 10994736874783114616842) (lf 8264961085922410414108) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1495237412451287052) (lf 9150639002936354357302) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203773452463) (lf 7674593206973476683784) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 1116998270033264704) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 106114751783085) (lf 7822230229749414133804) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 128649974693964) (lf 5839052823) (lf 5839052823)) (node (lf 136905708437688) (lf 7453205258689818394636) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506572230805) (lf 1008892084880637976) (lf 121506572230805) (lf 121506572230805)) (node (lf 136902151184565) (lf 9371927868729675431980) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144037465621479630) (lf 1117024657037197398) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3227941) (lf 7010456384819777716246) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3506539) (lf 8191237164420267802660) (lf 10000343173)) (node (lf 125905692565667) (lf 1117012562409111576) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681115943859833552900) (lf 8486529193584326639668) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925227) (lf 5903624711100845686792) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 94563771711499) (lf 1695879) (lf 1695879)) (node (lf 3020251149) (lf 9150449837458353291292) (lf 3020251149) (lf 3020251149)) (node (lf 16040730831) (lf 8412670166292385923136) (lf 16040730831) (lf 16040730831)) (node (lf 16175177937) (lf 1071957875511640072) (lf 16175177937) (lf 16175177937))) (node (node (lf 30238650343447) (lf 1035944471856726100) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 8412535047308448284716) (lf 3691421747) (lf 3691421747)) (node (lf 6510256153) (lf 1144046255204073548) (lf 6510256153) (lf 6510256153)) (node (lf 140204243271870) (lf 882806691430170636) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 2080595991) (lf 1035922479140667416) (lf 2080595991) (lf 2080595991)) (node (lf 434205) (lf 9371999926323713490988) (lf 434205) (lf 434205)) (node (lf 123709958095056) (lf 9372026973210245202010) (lf 123709958095056) (lf 123709958095056)) (node (lf 3309873) (lf 7305658333195195957270) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1368199) (lf 3375481) (lf 8191246172719034187814) (lf 1368199)) (node (lf 10847144907794593103878) (lf 1144050653250650136) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436399685) (lf 8265006136212335362102) (lf 5436399685) (lf 5436399685)) (node (lf 1071986469458493610) (lf 7453160220494521352200) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 9731940489) (lf 981883684142137396) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 9371900838335818137628) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123159329751184) (lf 8486484164185122619456) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023651) (lf 8781587002582412951560) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 1026940568519524363) (lf 18143619751945) (lf 18143619751945)) (node (lf 101716973625493) (lf 9371810775139363586092) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610379350171) (lf 8855446078252865290324) (lf 122610379350171) (lf 122610379350171)) (node (lf 3293449) (lf 828744804740546580) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1116991671687872536) (lf 1318945) (lf 1318945)) (node (lf 17114341567) (lf 8043645206227906461748) (lf 17114341567) (lf 17114341567)) (node (lf 15772475619) (lf 9150639028225121796196) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 8191210135125922136086) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 7674611231267590848538) (lf 548899)) (node (lf 1008911880453079196) (lf 1116998268757737496) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115691323553) (lf 8265096207105371308084) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 1103475376589717516) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743109) (lf 116557292929048) (lf 1071964475802632260) (lf 95117487743109)) (node (lf 12416491657) (lf 8264952078723155656732) (lf 12416491657) (lf 12416491657)) (node (lf 981897982089117834) (lf 8634058111277509328950) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203907735787) (lf 6493992579054663139336) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12013723795) (lf 954868679756480523) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 9371972895929856196636) (lf 16040452267) (lf 16040452267)) (node (lf 1531270608053633044) (lf 9371999937318829768768) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 7986798647) (lf 7453160222693544607756) (lf 7986798647) (lf 7986798647))) (node (node (lf 15944730714125) (lf 1144042956669141003) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 1026915279752052780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701855) (lf 1117015860944044118) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293463) (lf 891813891221798932) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3424613) (lf 7305703374689027883040) (lf 1089541)) (node (lf 1351717) (lf 1144030862041055256) (lf 1351717) (lf 1351717)) (node (lf 14161600707) (lf 8412697181293080428596) (lf 14161600707) (lf 14161600707)) (node (lf 9076870067985174806694) (lf 5682227753418909384712) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 981870486713761799) (lf 8191246189211708604484) (lf 647215)) (node (lf 11611234467) (lf 8855256896282189807644) (lf 11611234467) (lf 11611234467)) (node (lf 5436465223) (lf 954868679756578880) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762365821102) (lf 7010555456314998652936) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 117110136283283) (lf 123151745384459) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953460909) (lf 8412526040109193527340) (lf 12953460909) (lf 12953460909)) (node (lf 6510272597) (lf 1026940568519524428) (lf 6510272597) (lf 6510272597)) (node (lf 16376496348) (lf 7305658327697637818380) (lf 16376496348) (lf 16376496348))) (node (node (lf 121506840682637) (lf 1080949679992307736) (lf 121506840682637) (lf 121506840682637)) (node (lf 12819259563) (lf 8855446056262632734764) (lf 12819259563) (lf 12819259563)) (node (lf 1144037465621381278) (lf 8486511200076538052698) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3260711) (lf 6125039690877872898070) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074117765) (lf 3408241) (lf 828755801064947750) (lf 11074117765)) (node (lf 15369347237) (lf 1053965465221333016) (lf 15369347237) (lf 15369347237)) (node (lf 116561454579844) (lf 8634112153373526245428) (lf 116561454579844) (lf 116561454579844)) (node (lf 1630363545428901930) (lf 7305577260705321746440) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7600842271574581133446) (lf 1026915279751708683) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068262641749675245580) (lf 1008892084881031196) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 9150539929242110165056) (lf 14966972615) (lf 14966972615)) (node (lf 1085498367919390896) (lf 7674701293364533772296) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 84023517546408279781031942) (lf 1144030862041055239) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170899) (lf 9150404810258172526636) (lf 12148170899) (lf 12148170899)) (node (lf 991329) (lf 1026937269984608340) (lf 991329) (lf 991329)) (node (lf 3162371) (lf 7305766414088694906892) (lf 3162371) (lf 3162371))) (node (node (lf 6375596055) (lf 1144008871808172056) (lf 6375596055) (lf 6375596055)) (node (lf 69823350956087) (lf 7822239241346715402292) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709823778976) (lf 9371972933313251541088) (lf 123709823778976) (lf 123709823778976)) (node (lf 3473717) (lf 828759098526138390) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79174032212100) (lf 3473785) (lf 882806693846089776) (lf 79174032212100)) (node (lf 12282290339) (lf 774704902915325980) (lf 12282290339) (lf 12282290339)) (node (lf 5436399625) (lf 9150449851752004452406) (lf 5436399625) (lf 5436399625)) (node (lf 15906726117) (lf 6125012661583527231496) (lf 15906726117) (lf 15906726117))) (node (node (lf 10805715081) (lf 1080962874132037643) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 1053928081825906716) (lf 3288719403) (lf 3288719403)) (node (lf 131956429430928) (lf 8412724209487914467392) (lf 131956429430928) (lf 131956429430928)) (node (lf 1859763) (lf 6051198665889813790732) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 1098979476296204436) (lf 1008900880974053420) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245001371) (lf 9150611997831264501844) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 7453160227091591118868) (lf 3260685) (lf 3260685))) (node (node (lf 53330676293661) (lf 954863182198259736) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117023) (lf 8633941016587685855284) (lf 140200686117023) (lf 140200686117023)) (node (lf 15772442787) (lf 9150639029324633423974) (lf 15772442787) (lf 15772442787)) (node (lf 3260743) (lf 7674737329858134196246) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7453277323980437848090) (lf 1204357)) (node (lf 1335331) (lf 123151745384472) (lf 1335331) (lf 1335331)) (node (lf 106115624272032) (lf 8855392017465150701620) (lf 106115624272032) (lf 106115624272032)) (node (lf 13208400242012121219110) (lf 1103490770289606676) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 702640716170477700) (lf 126450682494987) (lf 1071965575314260038) (lf 702640716170477700)) (node (lf 1515697) (lf 8855247889082935050268) (lf 1515697) (lf 1515697)) (node (lf 8634058124478159274122) (lf 9150593966940080570422) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203907735759) (lf 7674584199774221926408) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7748434236364146507923) (lf 981890277923356683) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 9371981903129110954012) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1098999269653364932) (lf 1008922871206674508) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130743) (lf 7231817308207136849932) (lf 16712130743) (lf 16712130743))) (node (node (lf 2214830101) (lf 1144050654123114616) (lf 2214830101) (lf 2214830101)) (node (lf 9076653868811560468630) (lf 1116987273641639980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105785658223678075989245982) (lf 1117018059967332438) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 7305793440084505690132) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630585349) (lf 3359079) (lf 909828290536620064) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 126450683002904) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8338874188302428700867) (lf 9150566944242804670516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16712081639) (lf 6493884492663606050824) (lf 16712081639) (lf 16712081639))) (node (node (lf 1302673) (lf 1116978477548142603) (lf 7674755370644922777670) (lf 1302673)) (node (lf 15771984035) (lf 7822284264148849655836) (lf 15771984035) (lf 15771984035)) (node (lf 6375989323) (lf 1035933474257207360) (lf 6375989323) (lf 6375989323)) (node (lf 62129856716849) (lf 7674638242969750470664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117110136283269) (lf 136347495530507) (lf 117110136283269) (lf 117110136283269)) (node (lf 132504104607917) (lf 9150395803058917769260) (lf 132504104607917) (lf 132504104607917)) (node (lf 794711) (lf 1080987063388209228) (lf 794711) (lf 794711)) (node (lf 1720444884563640382) (lf 7453250294686092181516) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990879889489084556) (lf 819749693805658136) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12752142506) (lf 8634103141776224976940) (lf 12752142506) (lf 12752142506)) (node (lf 6510338081) (lf 8486529214475047567450) (lf 6510338081) (lf 6510338081)) (node (lf 3195179) (lf 7231844335302459260950) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3506545) (lf 891813892429758502) (lf 13221798021)) (node (lf 99517413499013) (lf 1035953265466703896) (lf 99517413499013) (lf 99517413499013)) (node (lf 125358554259588) (lf 9150639001836842729524) (lf 125358554259588) (lf 125358554259588)) (node (lf 131407546245323) (lf 5682272789415183171592) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 1144008871808172043) (lf 3288473613) (lf 3288473613)) (node (lf 95119232770189) (lf 1116978477548535836) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 1026926274868330560) (lf 6510223437) (lf 6510223437)) (node (lf 811091) (lf 8191237149027105013768) (lf 811091) (lf 811091))) (node (node (lf 100066162565254) (lf 125351037157387) (lf 100066162565254) (lf 100066162565254)) (node (lf 1466531) (lf 864785692227010604) (lf 1466531) (lf 1466531)) (node (lf 1794139) (lf 1117009263874195540) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7674737324360576057356) (lf 3318163) (lf 3318163))) (node (node (lf 12819112095) (lf 954862082686615576) (lf 12819112095) (lf 12819112095)) (node (lf 69823216672799) (lf 8412535051706494795828) (lf 69823216672799) (lf 69823216672799)) (node (lf 6778806339) (lf 9371981940512506298464) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 855785094336987158) (lf 3408183) (lf 3408183)))) (node (node (node (lf 352267) (lf 3219847) (lf 7453340386469849055280) (lf 352267)) (node (lf 8486322024707295297670) (lf 8412490002516081475612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 565257) (lf 954863182332723254) (lf 565257) (lf 565257)) (node (lf 15906676909) (lf 7453178234893030866952) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 1116991672963498036) (lf 14027071633) (lf 14027071633)) (node (lf 3154468903) (lf 8412697168098940895260) (lf 3154468903) (lf 3154468903)) (node (lf 6107619411) (lf 9150593972437638709312) (lf 6107619411) (lf 6107619411)) (node (lf 2007269) (lf 828743704692031500) (lf 2007269) (lf 2007269))) (node (node (lf 10671595675) (lf 1053965465221333003) (lf 10671595675) (lf 10671595675)) (node (lf 34638307581975) (lf 1116987273641558060) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 9150666041026793046100) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 7231817312605183361044) (lf 3244303) (lf 3244303))) (node (node (lf 87046201075363972919820304) (lf 1035927976698888216) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 17114325167) (lf 954862082686812212) (lf 17114325167) (lf 17114325167)) (node (lf 195719848542276) (lf 9372063008604333998182) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244363) (lf 8191291199919214952470) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 7305631313796454940698) (lf 286725)) (node (lf 123708011454623) (lf 105558888153112) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 1035926877187440692) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 1103464381204840456) (lf 15369789637) (lf 15369789637))) (node (node (lf 1663115) (lf 3441023) (lf 882809992917844030) (lf 1663115)) (node (lf 1450151) (lf 9371720694350722990108) (lf 1450151) (lf 1450151)) (node (lf 99739700883462732043010058) (lf 981884780365398070) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826572574823) (lf 828750301493461000) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1812111379) (lf 1008906378532012043) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 8486511165991677591580) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 9371972915721065496640) (lf 14295916691) (lf 14295916691)) (node (lf 8121147495) (lf 7674512144379207122956) (lf 8121147495) (lf 8121147495))) (node (node (lf 10671579283) (lf 1053967664244621323) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091763) (lf 8486457131592242069548) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101305045) (lf 1080983764853276758) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 7305631310497920057364) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204363) (lf 3318163) (lf 8191210137324945391642) (lf 1204363)) (node (lf 11476967587) (lf 116554004594712) (lf 11476967587) (lf 11476967587)) (node (lf 5033746499) (lf 1026919677798563892) (lf 5033746499) (lf 5033746499)) (node (lf 16040911047) (lf 134702523793446) (lf 16040911047) (lf 16040911047))) (node (node (lf 253969) (lf 774704900767711243) (lf 7305793463174249873470) (lf 253969)) (node (lf 58826892337187) (lf 7822239228152575868956) (lf 58826892337187) (lf 58826892337187)) (node (lf 1495239061920104516) (lf 9150620988537844842550) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 140203773485263) (lf 7231871349203642138632) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801155093) (lf 1080969471201902603) (lf 46732801155093) (lf 46732801155093)) (node (lf 11216124826914795126800) (lf 6715425585324827770924) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376054867) (lf 1144030862041055308) (lf 6376054867) (lf 6376054867)) (node (lf 2039929) (lf 828750301761896460) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397517) (lf 85767007469592) (lf 88521223397517) (lf 88521223397517)) (node (lf 136902151184567) (lf 8634058105779951190060) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202833862815) (lf 1144040757645852758) (lf 140202833862815) (lf 140202833862815)) (node (lf 3244321) (lf 8191246162823429537812) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 3391851) (lf 828753601907441700) (lf 4630683653)) (node (lf 12148056227) (lf 1008926169741606936) (lf 12148056227) (lf 12148056227)) (node (lf 6778626117) (lf 8855446060660679245876) (lf 6778626117) (lf 6778626117)) (node (lf 2040037) (lf 8190984947447971807240) (lf 2040037) (lf 2040037))) (node (node (lf 1695883) (lf 864785690750451723) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 8486367050803601473564) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448523) (lf 954868679890862144) (lf 14027448523) (lf 14027448523)) (node (lf 16175194349) (lf 909828288926007304) (lf 16175194349) (lf 16175194349))) (node (node (lf 7822230220957683957892) (lf 1008922871206674443) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607889) (lf 819749695953223724) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120885273) (lf 1144039658134208588) (lf 8120885273) (lf 8120885273)) (node (lf 140204310257855) (lf 7305703363693911605260) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846487) (lf 981879282806915096) (lf 2214846487) (lf 2214846487)) (node (lf 532525) (lf 9371981911925203976236) (lf 532525) (lf 532525)) (node (lf 123710025212065) (lf 9150621008329054142554) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211569) (lf 7305649325995941199894) (lf 3211569) (lf 3211569)))) (node (node (node (lf 581639) (lf 3506547) (lf 7305793449980110340134) (lf 581639)) (node (lf 1368103) (lf 1117021358502264856) (lf 1368103) (lf 1368103)) (node (lf 126457193447558) (lf 864791189114060854) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407411765419) (lf 7010438362724686807048) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 954862082686615563) (lf 3288604689) (lf 3288604689)) (node (lf 130303739076749) (lf 8634031075386093895708) (lf 130303739076749) (lf 130303739076749)) (node (lf 132506252353743) (lf 1144019866924793920) (lf 132506252353743) (lf 132506252353743)) (node (lf 2007267) (lf 8781541966586139164680) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768329) (lf 139646433148939) (lf 18143619768329) (lf 18143619768329)) (node (lf 1387137825643986964) (lf 8633941012189639344172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224209946) (lf 8412724220483030745172) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 1035926877187244056) (lf 12819095703) (lf 12819095703)) (node (lf 12953575607) (lf 864790089602433076) (lf 12953575607) (lf 12953575607)) (node (lf 15772459235) (lf 9372026976508780085344) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 7453223280784909303834) (lf 286731)) (node (lf 123708011454609) (lf 1035933474257109016) (lf 123708011454609) (lf 123708011454609)) (node (lf 4362477601) (lf 1144013269854945332) (lf 4362477601) (lf 4362477601)) (node (lf 15369543845) (lf 1103503963624030216) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000833945388945089052676) (lf 9060319243) (lf 909834889216999492) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 7822230220953321111580) (lf 12416589989) (lf 12416589989)) (node (lf 129206509461699) (lf 1116992771199778870) (lf 129206509461699) (lf 129206509461699)) (node (lf 110621361578709332567834670) (lf 7674566185375712411656) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 12013707411) (lf 1116992771199516683) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 8486529180390187106332) (lf 16040468655) (lf 16040468655)) (node (lf 1744981) (lf 9371981922920320254016) (lf 1744981) (lf 1744981)) (node (lf 8523800663) (lf 6272568601973985820684) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 1117019160754192486) (lf 1286173) (lf 1286173)) (node (lf 101717107859607) (lf 9371900847131911159852) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 1035951066443415638) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211543) (lf 828759098391920660) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3514795) (lf 828753601639006240) (lf 1597587)) (node (lf 12013887651) (lf 1053958868151468056) (lf 12013887651) (lf 12013887651)) (node (lf 14161584323) (lf 1116991671688151092) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 1103503968455868496) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 864776899422322716) (lf 8191246185913173721150) (lf 385031)) (node (lf 10994736874783047434250) (lf 8412535038512355262492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1495239061920055308) (lf 9150666024534118629430) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9372026984762366017742) (lf 8191102041038283653128) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980840614172431630340) (lf 1144019866924613643) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 132503030849709) (lf 810742496698466348) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232641470487) (lf 131948912230476) (lf 52232641470487) (lf 52232641470487)) (node (lf 2007277) (lf 7674566187574735667212) (lf 2007277) (lf 2007277))) (node (node (lf 121506572230797) (lf 1026906483658555416) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622837) (lf 8412724198492798189612) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708908190) (lf 1144046255204073558) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162407) (lf 7305604289999667413014) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 7453376408669798318116) (lf 11074084997)) (node (lf 125906229436579) (lf 1144034160575987736) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 8634103146174271488052) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 828743704423596040) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 981879282806915083) (lf 1433759) (lf 1433759)) (node (lf 3288703013) (lf 9371810766343270563868) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 8486457142587358347328) (lf 13893198023) (lf 13893198023)) (node (lf 16175177905) (lf 7231979435594699227144) (lf 16175177905) (lf 16175177905))) (node (node (lf 47832447000599) (lf 1053958868151468043) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 8486322023603420708908) (lf 12282405043) (lf 12282405043)) (node (lf 991317) (lf 1144050653250650188) (lf 991317) (lf 991317)) (node (lf 140204243140798) (lf 891813890684928012) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228112411) (lf 1053936877918584856) (lf 4228112411) (lf 4228112411)) (node (lf 368669) (lf 9150666019036560490540) (lf 368669) (lf 368669)) (node (lf 123709958095008) (lf 8486529217773582450784) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326257) (lf 7674593214670058078230) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1630343) (lf 3408249) (lf 8781587019075087368230) (lf 1630343)) (node (lf 10847144912193109417990) (lf 6641602571436743295004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 581701) (lf 8412580088802280210486) (lf 581701) (lf 581701)) (node (lf 1062978719843958954) (lf 7674521149379438624776) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715085) (lf 1008905279020367883) (lf 10805715085) (lf 10805715085)) (node (lf 1062944631225090188) (lf 981870486714236956) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 131955422773392) (lf 8634058116775067467840) (lf 131955422773392) (lf 131955422773392)) (node (lf 2023635) (lf 5534689831825006821388) (lf 2023635) (lf 2023635))) (node (node (lf 2214797333) (lf 1026940571136852058) (lf 2214797333) (lf 2214797333)) (node (lf 1098979476296319140) (lf 954857684640301100) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510733373595) (lf 9150593983432754987092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 7010438369321756573716) (lf 3178765) (lf 3178765))) (node (node (lf 18144022470681) (lf 1144013269854748696) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691372703) (lf 8265006135112823734324) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 9371999957110039068772) (lf 15504007363) (lf 15504007363)) (node (lf 3293509) (lf 7305793441184017317910) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 8191120065332397817882) (lf 77978150488493595035746308)) (node (lf 8265006124671624773776) (lf 1144019866924613656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115288670369) (lf 8412670159695316156468) (lf 106115288670369) (lf 106115288670369)) (node (lf 65428391780423) (lf 1103490769752735756) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 95118293082253) (lf 9060401176) (lf 909835988728627270) (lf 95118293082253)) (node (lf 1515685) (lf 8412526031313100505116) (lf 1515685) (lf 1515685)) (node (lf 1053955576127045770) (lf 8412724203990356328502) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192090831) (lf 7231862342004387381256) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14161207443) (lf 954868683447631936) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 8634112140179386712092) (lf 12819226791) (lf 12819226791)) (node (lf 121510330785989) (lf 9150666030031676768320) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986667575) (lf 8191029985643268849676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378261) (lf 1117024657037197323) (lf 1946378261) (lf 1946378261)) (node (lf 9076653869361651925158) (lf 1035922479141011500) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451415) (lf 1144037459110920278) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 936849887495585812) (lf 3162395) (lf 3162395)))) (node (node (node (lf 872488965) (lf 3457381) (lf 855785095008075808) (lf 872488965)) (node (lf 29140078338083) (lf 119852807929880) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235342531) (lf 8486484157588052852788) (lf 15235342531) (lf 15235342531)) (node (lf 16175128805) (lf 5903588682303826657288) (lf 16175128805) (lf 16175128805))) (node (node (lf 81605370723245044590002182) (lf 1026906483658555403) (lf 8781541999571487998020) (lf 81605370723245044590002182)) (node (lf 129204227498147) (lf 9150404801462079504412) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 105558888251456) (lf 6376005711) (lf 6376005711)) (node (lf 9372026984762097385646) (lf 7231916385199915925512) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339626117) (lf 125351037075467) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879686289) (lf 8486313016404165951532) (lf 11879686289) (lf 11879686289)) (node (lf 712789) (lf 1117012562409111628) (lf 712789) (lf 712789)) (node (lf 2089087) (lf 8191102043237306908684) (lf 2089087) (lf 2089087))) (node (node (lf 121506572181645) (lf 1116978477548142616) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819259547) (lf 9150593961442522431532) (lf 12819259547) (lf 12819259547)) (node (lf 1144036915530023070) (lf 8634085152666482901082) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3309863) (lf 6493974572352735019030) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221601413) (lf 3441009) (lf 828759099599880230) (lf 13221601413)) (node (lf 12148056197) (lf 1080987063388209176) (lf 12148056197) (lf 12148056197)) (node (lf 125357547602052) (lf 8855473082258443518004) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630361895557480490) (lf 7453151213295266594824) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 1053936877918584843) (lf 1187857) (lf 1187857)) (node (lf 97318390292645) (lf 1035913683047907356) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 9371900858127027437632) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 8781505937789120135176) (lf 974947) (lf 974947))) (node (node (lf 819742003734659206) (lf 1144030862041055243) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499315) (lf 9371765739143089799212) (lf 1499315) (lf 1499315)) (node (lf 794649) (lf 1035944469373567060) (lf 794649) (lf 794649)) (node (lf 3195139) (lf 7453340366678639755276) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 819754091852234776) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956079) (lf 819754093999734836) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 8634112177562782056544) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 7305703369191469744150) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1138699) (lf 3506553) (lf 891813893100847152) (lf 1138699)) (node (lf 15503515811) (lf 7822194192156302082076) (lf 15503515811) (lf 15503515811)) (node (lf 581641) (lf 100061330112566) (lf 581641) (lf 581641)) (node (lf 15906726061) (lf 6493947543058389352456) (lf 15906726061) (lf 15906726061))) (node (node (lf 11879456905) (lf 1080962875944468532) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1080949679992782876) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 8486511185782886891584) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 6124985642184786214924) (lf 1728691) (lf 1728691))) (node (node (lf 10404098780955983101962) (lf 1144034160575987723) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1499191) (lf 1035922479140929580) (lf 1499191) (lf 1499191)) (node (lf 120410684874907) (lf 9150621005030519259220) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 7674521155976508391444) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 100061329932312) (lf 53330676293657) (lf 53330676293657)) (node (lf 12819292335) (lf 8855301945472603127860) (lf 12819292335) (lf 12819292335)) (node (lf 8634112179769926238370) (lf 9371999958209550696550) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3293511) (lf 8191246163922941165590) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 882806692369694746) (lf 1335429)) (node (lf 2617548835) (lf 125351037075480) (lf 2617548835) (lf 2617548835)) (node (lf 106115624206496) (lf 9150539922645040398388) (lf 106115624206496) (lf 106115624206496)) (node (lf 13208400242012120989734) (lf 1103490770423824406) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 774698310208405636) (lf 136347495104519) (lf 936859785516154954) (lf 774698310208405636)) (node (lf 1450121) (lf 9150395794262824747036) (lf 1450121) (lf 1450121)) (node (lf 44535388921925) (lf 9371954895824997842998) (lf 44535388921925) (lf 44535388921925)) (node (lf 140203907735727) (lf 8191093033839028895752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1220629) (lf 981890281211904064) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 9150638988642703196188) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 1035944469373550668) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783975) (lf 7305604284502109274124) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830093) (lf 774704900767711256) (lf 2214830093) (lf 2214830093)) (node (lf 106115288719541) (lf 1144008871808516140) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195727) (lf 1144039658134208598) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326235) (lf 7453367392674450538516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3408231) (lf 7305766425083811184672) (lf 1409392645)) (node (lf 10773348927599370608674) (lf 128649974693912) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1613893) (lf 9371927873127721943092) (lf 1613893) (lf 1613893)) (node (lf 1974503) (lf 7231754255613330292744) (lf 1974503) (lf 1974503))) (node (node (lf 1433745) (lf 1116978478823964700) (lf 8191291226307494019142) (lf 1433745)) (node (lf 8633859947400709554314) (lf 864776896133988380) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 1053947873035124800) (lf 7449731147) (lf 7449731147)) (node (lf 202317723713616) (lf 8781442887394336833544) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 810733704834072708) (lf 139646433067019) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030833297) (lf 9371756731943835041836) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967255) (lf 1117015860944044108) (lf 8120967255) (lf 8120967255)) (node (lf 1720444884563509310) (lf 7674611223571009454092) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990878240020267148) (lf 864785690750451736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12752142490) (lf 9150611975841031946284) (lf 12752142490) (lf 12752142490)) (node (lf 53332689952801) (lf 8634103167064992415834) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244331) (lf 7305631311597431685142) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3359091) (lf 909828290939273254) (lf 1105927)) (node (lf 125906229502117) (lf 1080989262411497496) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 9371999930721760002100) (lf 6912925767) (lf 6912925767)) (node (lf 131407546245291) (lf 5903633718300100444168) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 819754091852234763) (lf 5435957261) (lf 5435957261)) (node (lf 130303739125925) (lf 1144000075715411996) (lf 130303739125925) (lf 130303739125925)) (node (lf 7583965261) (lf 1035933474257289280) (lf 7583965261) (lf 7583965261)) (node (lf 811059) (lf 8781532959386884407304) (lf 811059) (lf 811059))) (node (node (lf 819742003734659206) (lf 126450683002891) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1466515) (lf 8043645201829859950636) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 1144030862041071700) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 8191246158425383026700) (lf 3449251) (lf 3449251))) (node (node (lf 14966595743) (lf 98961818288152) (lf 14966595743) (lf 14966595743)) (node (lf 11732417495893667069982) (lf 8486322028001467220020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778806307) (lf 8855491120846208843872) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 882806692101259286) (lf 3424567) (lf 3424567)))) (node (node (node (lf 614411) (lf 3416479) (lf 8191210149419573297200) (lf 614411)) (node (lf 11879637157) (lf 8486276978811053899804) (lf 11879637157) (lf 11879637157)) (node (lf 663561) (lf 8265096208204882935862) (lf 663561) (lf 663561)) (node (lf 1080994218402152620) (lf 7674539163777948139528) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 14027202705) (lf 1144013269854748683) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 8486484144393913319452) (lf 4228243499) (lf 4228243499)) (node (lf 5839151171) (lf 9371954901322555981888) (lf 5839151171) (lf 5839151171)) (node (lf 2007253) (lf 7010429357724455305228) (lf 2007253) (lf 2007253))) (node (node (lf 120407194837147) (lf 1080987063388209163) (lf 120407194837147) (lf 120407194837147)) (node (lf 65424633159703) (lf 1144008871808434220) (lf 65424633159703) (lf 65424633159703)) (node (lf 990912328639266970) (lf 9372026969911710318676) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 7305604288900155785236) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919787536) (lf 1116992771199516696) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 17114325151) (lf 98961818484788) (lf 17114325151) (lf 17114325151)) (node (lf 195719848542244) (lf 9150666053121420951658) (lf 195719848542244) (lf 195719848542244)) (node (lf 3342667) (lf 8781587010278994346006) (lf 3342667) (lf 3342667)))))))
set_option maxRecDepth 524288 in
private def p35597 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc87450f981fa43e224ac0870929028e04080a2813f020404f43738e020dca24bc087092d126e043849a84fb01b413e42bf810a0afa28fc6ff0a3d057e035815e8137020404d40a1810202820acc06b02b1184e37e86128a4b1bfc29245218dfe148228ec6ff0a39148e37f852286e31c041b843758e020dd21b7c70106dd1cb637d872ca1b7020c86d418d81060632233c06f08cd11a60378468a21f1c04887510b8866442a905c05121fd434603690d09caf395c0ca8e42a41301ec083819102ed481e2f98032a40b042c0adc06b02b50c76354831ca333038c8cc520383b60576035815ca40303bc04ec0810139055e03581db02ad45e617c80e7081a0c923ded1790f79445e03581db02ae00740359116a20717248814075809601a403a446b80de11aa8ffc0fd09e547f63c887e2a3f7077c2da51f9a23216d28fbc67705d947d634a87508fcb03f427747b3904e1f921f2c3e50f6621ac3f151f38dde1d3a8f8c59317211ffe3f387fe8f2f21ec3cb51ef80f203741688041011947b604181e523c547ae0868032a3d300c422d50ed80a243b28f3c3150d711dfe26a863484db019413640b78efe02da8f2c0ff099203528f1c0ff23c3132c06a518ba31602428efc33101a907e620681f8a3bb01f48ce51db8f321fc28ecc06d0c5a11a28ebc61b107f218441f51c7884e471a8b8d171016d47563f887fb90fa1fea24cc08709310cfe19f80d4a2e702dc8b98152893b021c24e51d380da0c2c06a423d847a0f1419251d1899616da3dbc37d0f6d473e1be919ca39b1da43df47838f0602da8e5c73907c94726030816702a5471e327848a8ef31de405b5157a2ae09b2430c87f10c21b8a8e1c061238547163b487c8a38700ec03951c182ce038417b87b6a2fb01848a85163881a0ca23dbc06122fa209c3db826b0026001c8b1517d80c21db43ca917ca2e345c413751bf8f221e6a8dec06b03d205628ddc10b23491fe63f387f8a317462c05b477b8ef602da8b3c0b722ce05da8dcc7690ee546de27e858f0ac9464e2c78dd4855301f415447c18f82209c3bb42e3810203c41719192a36b46d4091812715cd46d65178129136546ce3828728a363221440ec87f103921c643988708f031e0405b481190fe20428d7c3a5083509fe13f8396a35b083420f51ab8e1e164c39f485981de2162440c8831102452a8d4c4cd01a9469e26c85b2a34b01ac0f3838d02ad468e20980f504211eee43d87baa34321ac3d9519f8f4e1da64358768a33301948cc519d80c602dc8b98154a3371ef48bc8326a33300e4039477190fa1dc28a9d153064d465e86e8830a32b17fc8aec6e322ba20c28c9c0550135464643e87bca2e345c43d9518f841a10828c1c065230546360e28193016e023c8c5c77910f61dba8c4c0dd05a20c9a8c3c04b009a06fa3bec77d016d1fce43587f2a30b1edc41387f6a30708941365181884e14c4230517f809a43fa8bec073000a05428bdc08d064a1dc48bcc87d0f8d45de0439175898e03523e6c7cd016d1e464358790a2e71e448b8c86b0ef91f363bf911302a11d763ae87cca2df1a2459b4859810206c442c478d90f61e328a8c073016e45443b2479d909e1e728afd11d06491ebe8af87aea2db07340a8516b90f61eba3ccc87d0f3145a626885b6a2cf1e6443e877aa2cb1e940fd47938f26213c3da516382a201cc8b0c78d22bf21ec3b2478790fa1e1a8aec88310bd456e3ae87b6a2b32214423c87f108d455e3db80b70eba1e028aac32522a702dc3e2915190f61de242cc05301351d863b0885880eb03b403a514f8a8627128a6c259223d437e38290de8fc31a6c3a647638ec61f828a5c7050e7d452643787d390fe1f4a8a3c701069e0dc28a2c71d0df60e9c39651438e221cfa3edc8830fb545061e68a7ca27f053c1c1513d8df60ec4396486390c61b8a409c873102544ee38c874ca273203c40dc883103544de40d888310d944d610685d48ebf1d7c3ef8382a2671b8c40f887310c544c61df83c106ba0afa896d12d0df10cce1a3833301a944be3638734a25b00b401785f6a2570c4415f51298e761afc27ac8811106214a275c4eb018213d2893c01d005e1152892c3bf078602141138313057d448e1f683bea1e710cc8795121810e133c219849ca23f1c041d5836ea23b1ebc43d87c4a23702f406085aea2330304068821288c701bc231511781ea01d288ac7f52227213c3c9446588ca4446311862b0df1443e1a8836ea21b031c0668032a21701bc2678462a21301a407e8074a20f03d40ed8210a20b136406a5103899644027bccf790a5a3e9a880c1df0b5d43fe07a90fd80d201d210dc10b0281085610d80bd042943ee37d87190e5943e62e484cb09e543de38c871f0c9543d618786b6a1e7021c2678494a1e3172c39a50ef8b8a1cd2875c087085a43aa2d8c06f085611922d6c5b101a216b2876c06901f201d2875c4c7092943a62648462849f098c1278032a1cf120c32a50e58e5217fc871c86f106721fc41950e1890615a208dc111023606ea86fc7290e7a21b486ec8831101436e08d818ca1b343646b685391b25436629f854b1ab5435e1e483cf16d12b2e56583c71505435628285070065434e19086c4a1a308ac188827ca19f163c866c4fd0ac5432e2a1855519b54326672853d19f9431e26f84e31a7d) (ReplayFast.packedGroup 6 0x193c8c55333806e1284047533180b20512924c1cd24914cbe8b88772a37346e4046520d808e4832996c08506260352995c10502123bc2994c09f0cf613c28b9c06322e546fe0e68177237e054a8e6d1cd05514c9e1639325844a0aa2991c5ef26431c8c37c531f818202fc3a486b48f7b0bd419287bd05514c7635e8328a6370784089815ea5df133c97753198ca64c5e1e882a507794c56411888b1042211434286510dae1cea989c3b7248d4c461f3835707794c2e9858420a61f13bc2e9530d89c244a2985d2430ba94c262ec85fea60f1874982c829106146562ec9194a6070cd42105301875e0dc297fc25106dd4bf62c387348293161c28e4143829200740a152fb8d0a1cf297cc3d108394bde1898404a54f213440492a6a5eb167c24b52f38a061472978c6730e694bbe219846aa5db19f439a52eb8bfa257e401884888bb03f410c445388a6008422e489d92be151444e52e99042201c25652e78b06140c28f52e586a20f0a971c44b09594b862818522a5bf1bf439a52dd84be0dca96dc35106e54b1e96392d0a5b3211432b52d78e021cd296ac35125a70ae41e152d18d0a1952967c5e70cd14b363758734a597083420e52c98b0a4b12963c83d10014b160c2857aa58716442b352c18cee1cd295fc34308414af62f585e900654aee2818578a57301fc03e8654867f0cbc19f52b78dca1cd295ac69f0d3a035495884e90ba14ace34f80d4a563082c10280d4a55f04ec1b952a5909a202495252ad9f621742955c6750e694aa612c836ea54f01fc03c92a589be12aa951c2b90cd54a8615c83bca53f1374255529d900e208294dc2b925330d441de5297867a1b5294ac227057d4a4e03f807925114a461d5910ea51f01fc03e9026a51b21c4424528b866a106a944c4e109554a1e3a383bea50b0fb43a65283899613a406a50278bb6195a3fbc4fb0ad11e8603d807f00f2068c25588070f411fce03287f70fe6456c3be800f04d93ec604080ef01a920fe41f861c9f5b015c04e4ed79f5a073476b4fad9f623eb40ea90269f63074c0e781d71f61085e07e82169daf07440e78fec9d6b3b5c75a83071d7d4a060ef80fd23c14456031853110ca44540aa527f8336023293ec7810f660f7a76bc2fb05f23b5a93dc5890381420623b847d210149e6025809ca4ef15cc86d527583a60df40a8522f8cea48ba8c5c2c30442462a939c0d309dd49c60ee8218a4df079c0ac52078bea481a936c55d0b5d18c626585b48c5f18bc31886f8a4d7014c04e52698dfe1cd27bac17102d63dd2933c58b0e6910de21b84350df149960da809ca31b06d439a5107a31a441a931c83524c3207c2b1525f8d3a1d2a92ec4fb0ac5496e1b2812a8f5f087c8e187af04d549661a7836ea4af10ac87452558b920862929c67324a31a54336524f8da21cd2926c0d9006e01ca925c0d309d9085e2e48216a49304240bb5247880a0d5c1e1524587d60352921c30d03d6478a920c1eb220948fe0a08149021e0dba91ec6b70d6a48ee2f6866ea4731a5c06a523782b248d60178462a467435c22c522389b2488a1c8c39307221be2214c4290fd5441618d9104a4631354234522f8bce19ba916c7890ee548ae339866ea453042c0ac519fa33e07ea913c42b244b135423152238e92483a3e0c0e7033600fc3e05221894a023a3e0c2c70f81487690d921ca43f1324276521d81de13ba90dc6cd0e69486607981b701390abe17a82af2331485e2158462a42b00c422b42af855e1d92909c6fb0e6948462988154a2cb1de48b2520f86361ada906c51302590abe11282aea3cb0e348e4c1e702b9471e1738734855f1eec157404f809e43f28e0c1e72337042c0af518d843216240df518b85ea466c15551818e920c6c202517b9036158a8b8c76900e5458e079809e8f8302343e082aaa2af03f410950d7886210bc37c50cb828a162c0de50c981ba01041688882959703f427641b180a606c4900439b8f6246441574395872a1bc41cd488380f245ea43fc079231521f6032915690f701948b8487381b64632232c06f08c921ae02690fc90d30be48b1486780fe471a432c4bd2301218e86590c890b701bc8f24851838e4722427c1c7238101ce030807282ef01ec0bb426b80ca09aa048c0790121024e03c8092855701f4155417980f605e20bdc07b02f5023603c808c891301fc244446180ce1182138c06504e109be032826e82ab018c0aa415380c6054a0a8c06302a1121e03f8486811f01e4047484b89c2129a157c07d055d122e03f848a855b01f41564841a1ae2b2a41ac87310c520be4398840903321cc40c47df90e61f7a401c87310691fa643f88028f8721fc3e1475990d61d623d6c86b0f591e2643587888ef321ec3bc475590f61d523ecc7e90fb11e8e3f487a2905b20bc4164823905e208a40bc82f102d202641788088853216c214484590b6212a421c85b1085201e42d8806906f216c41b475b91061d6a41ec883108920a6441883c8fcf1f9c414480d8fce2032413c82710a1209642788248f53213c3d4475790fa1d5a3d5c87d0f551b8e43486e290bf219c37147eb90ca1b8a3adc85f0dc510a63f58428802f1d6c00b47598eb2005a3abc757002d1d563aa801685ff073c17f83dea2db0424031916ca413071490451d9899247628d1c1dd234544ae042912aa1d3)) (q (ReplayFast.packedGroup 6 0x173444c4e05a6e211dc7025371819a02ec037806b26e2387ca3153719c0a05ac7168e089f4f038c17b877922e61d9400280729c5b14ac44b4e059c0a38b4a37921a9c0b01bc0348e551c0a11bca258e529c5701bc71584771f4d38ae037806928c23952714c47708fe4262706c47d1c5125662c6806f00d601a474693711cd614ac4ac4e099c1211dc7064e1d844a21f2706ce1d1c1201bc01280191c1a11f423f90b31c5651128c1c2fd23055156a2a84eea8971cd4a23c0cd0176512c2774e0d9c1211f444c8e1d1c1a38b4a3d85c500de38a490d4e2d817603342774e0d819a02ec0378e2d08fa11fc85a90bf28ce518a704ce1d00de01a47048e0d1dc611e476c806900de519c7059446a88b519ca224e0d80d211cc2378e0d1db5220644091b29c1b519c0348e0d288d5116a2287349c1f3b142398ec89c13226470e8e0f017603342778e0928e202ec06684ef289643baa3ec0bb019a13bca3dc019004a5152704c5c51c12486aa3cc46f1d7151de00c916328eb19ec39a4e0980de01a4705846f1c1151ce350874ca8e3009400c86ff0dfa1162707c06f00d23b942378edd1c1e519e01280190a361152707c06900de3b942398eeb1c1e519aa37c02300321c0437f8144a8db0614a0c546b8d9a13ba821d04108ea410aa34c02500321152a19c06f00da50cc8354e5b88fe414270ece5b00de01a472a8e1d1f4f11fc7d24e1d80de396c70e8fa7019a02eca1585c528c5396e23b8e5aa8cf033405d9463a43613ba72dc0691cb62264034806b1c92518c726816928cb14b444b54638b9251862398e58a8bf16e444c487380f621caa2ec3030f6d516e06480bb04313f7e7ef81672071516605d8019013948b60cd922ca8af515c80381951e55515e0cd81911e3d51563228456a8a7182c39a545180de01ac7df81631f0d513e382873aa89b140c2d7541d843e5072a25c025003219e422b5443819a0094a215449884e121a9bac1cd26e9392e2c187349c6f38dc7268e310326392a71bd4491c6e065473954498336064471a54478e6a009400c94458c16115a916c08f245a04b2a21c673092d5106a1a8ec4a87f17642fe543d867a1082a1dce5508da394aa1cc13b286f0d441b8543588ea11ec8464269a3861d941348778a86701bc036806908e611fc75454318a9214dc4ac4899913215142ab89589133226429e88969fa314b47e8542f82d239927c1cf8302ce05b47b64f839f06058c7dc542d84e21e4c0aa542b817603342765429a136186485254278b0a06140dd542587da107aa11c483095550862c28734a83f11c4848541d85ee21f2a0dc6f30dee08caa0cc357077d505e0f08158a82b087ca09c30504d950460a2813f281f162c28e540d80420094015803121aa1482a05d10d08d5502626b846aa80f030405f87490d7150162168494a8071c843a654018abe05ea8e5c1d7060e472a9ffc1cd021205529fec43b0df14fee05d80b9085a016c01953f98aea43ca9fbc2fd04e14fd602d8456a7e7045c0af53f189a6198c21d8496a7df4ac49ea53ed908a20829f5c3a508394fa60ac839ca7cf4f9c9f489af024e2b8a9f4c123025228aa9f3c9e5152e049460b53e590de20cc2fe53e38d364f8638f874aa7bf147c292850508ad4f7638e83a90e594f6e36f8366a7b311249ebc5db0bf94f562c485d0a7a71c841f8874ea293111c2fe46db8db620dc2ff86d70dbe1ca48a483668db71f5443a83670db61ca29e8c1dd26594f362c893cd0dba1b649e7c65122b21cea9e6c591262a4ef29e5c733279306f40dd8053013d4f1e2ec85fd094e4f164048838a787176c9e0d2eb0ca14efe1aa813506e54ef62c88562a7771a0c2f08650a773015c051523b810e021491d53b788364ed618f86c0a7673a9482d847120b94ec682a905f0c9e41929d7c80310ad4eb608f8366a7570204042867d04be0bba9d4c58f27451f8638f87e0a74f137c35f53a5810e020c2c2857ca747053c7f353a1a1ba1cf2928c67324a14e7e340873c9ef73e0c7bd81931df94e562c09394a73b1a043a6539b8102021419e9382a72702040419392a733160410953978bb617fa9cac087010616842be53938b1208340de5391890619429c7c4830ac54e3604380830b064e2289fc717227d4e2e2418656a1970204013801b0106432c0dc53898a0615fa9c3c7330379188631086f8a70b1d8435f53838cf60bb243cc085010221e23b1c7630e514946043808524a121e619a82ec8ebf1d7c44347638ec621e29c0c5910ac93c8e0cd81911e454dfe41a8886a6fb0c7c36151618d2a1b520a8d16102a108c602b809e845f08bc11886f8a6f71be411883c2a3ab12ec213846123aa122a9bcc0ff09e11d56032821f0ea94dde25f84270c3211829bac10922e54dce18181d70ef94dc62de85c11dd54dbe029936d81e20b6404f536b8e1a1cf29b4c0fb26cf077406a536581f64d8e0ef80d4a6c33e5c23d8f92a6bf135c234535d9a1a4d6e1e38bc4a6b3345c9abc3c7179d2206440886ca6ab176c872535389f615929a8c60521c7438c394534f97a20f1c68c534d971a4d2e1e38cd4a693176c3015347a65a035404183c2a68b128424f8f00a68733441e38b88a51b4a3432953418d824cfe3b08874a67b0f144eb533b82d63bba99cd1b10ac94cde07e80ef1e0d4cd616182a8a317) (q (ReplayFast.packedGroup 6 0x2362498c3cb119123ce1ab839691df0f2c4778677119123be1e588c912724a3c424884510e222241e683c51166244419a88f3127a46cc2aa88ef235a24d2479c3b10842106c498820d07a223bc8d5893491df0fb449f42cf91ca4414461912b11ea23bc47988f1088e0b3a479c07f00f244ac47a84df0956200441e867511e64eec31d889c859f01fc03c84df0956201440182cf0c09441603f80790cfa19dc882512b80fe01e489548ef80fe01e447788f5225719cc33c910591e623944789071a51e21344048447095923be88288f320e22274477928f0c7623c2477d071113a4414479807b00fe2134423882310aa1b04340868511fe4f842c6856711d61684477912b11c941c688288f300fe1a0c83893baa20b239433a88f1088e4412895c4e125261b14404885ca20b19dc4618079079e22ac1e388e311ca1ccc03f84ad1012217436284db09c244d4477507b8e3e4a12839c3f1280541c642388550d8141ae1a883bea08303cc050503f89a60c5433386b2a06b13640f587490b6540ce11293f6a06301640a3502d88964d227e6c3cd079e2cf27e3c9a90a9e26da7c1c5870a3d3d5638987090e1e37f27a3cf831e8e39927a7ca5f1446112c5184f479f0605a47434f3b87860b5c892488f806e223a79ac06901da4412795c21f060609aa72dc0ed24f138b653a8a7d089629da70fc5030af538362f880329c0f41dc92b90789133189ca044895845644aa447c0d9237201ca428c1a521b51ede26885750b651d5608991a48d6306a49cc818c8d5f1624a3a460b8c16332c29c8cfc8c1714d429f8cd48bc71abc06986b089ff0ae417544858bb24c24343930688831eac3d842e38a7615042a38d6e8137014487e406d8e0e17649f2872880d71864a0940198136006423b806b00d2381c239846f1cde39a4a23806d11310abe2368eea836715d40c6412d838e039c8b9409b836600640b2946480db48b439a405f83aa14c40a940198c1606cc035806f00323f840b1805f1c5250ac2e48e2d2135006630580cd017601bc0128019053a026c036847f28aa420a036c09b00be06cc305803900da058c08282e3025a50cc8cc87670f0e02ec0128019013a11540c782ae885343ac1bfd2e708a90b8e0368163007201bca3e943323321d9c3d582971cb60b8c1bdc47f1eb90b8e10f802500320b4412085f908ad01b6071803900de01ac23f81711fea01cc3b6875d025a3c4c035806f00da3f3417b80cd0176009400c84ef08ae1aec307832705a23f1a096d471019a02ec00c92652439026e02f860b00de026c06680bb28d650ac2e5806f1c1a1cd204dc47f08fa42ca02fc06f00be40ec04d829d206903260e9945c813706cc037806b00be3efc082806d206240ec08f860b28a2466417b87650f761e3493a903f0192026c795945707724c9c819409b8366182c02f806f207603240c7811f28a201b481891990eda1d7417b80e30176006404d82c107920c92064c06f00d63efc082811f28a201b481891990eca1d9c3c38039025a143ca349041088a110414b902d111e1d5202fc60b00de01ac064805f05c6071c23f8ff485c7182c0d9816d01c200e4a2f919e855f143c096405f8192182c0d9816d01c202ec037806d00d600640c7819b0322017c8358ff51eba40a40e3809b05820abc17182d920a241cc8e1821f05fa4732157c06b00de3fd4036906b2106387c8cc87b70eca42b43dd83b9264a41ca02fc1b30336063c03780bb00d6006402f809d1e25017e0c781b3033601bc05d806d0032017c04e8f3480bf071c0d98105031e182c23d8895033605b4070803900de017ca2c8f4f053a3d1c70f9199109e1edc3b2876706fe0dec7aa878d0772214479d807d055e4f7c3bc84ff090a178c2144e1f80de0bdc18182fd20f60ee48384895831e01bc05d8019013a515a448c1c701c25112064c895038e01ac03781cb1fee387c30581b302da047ca1585c5019251bc0e08890912b033405d84ed0c1606cc0b680e10072225470bd1710f4d22562dc860b036605b407081fb019303240c7802300de06cc305889528ae06342c0819b1c2e511c23e8f589c2f01bc70b8734912b063ca2c460b8366182c44a48978336225a9efc07d044a1d5a44bc0db011d2256034806f00d639ac0b288968c1706cc034806f1132225477184790c163b62705c7890f35182e916806f00d2382c08f80190e6a51a430593dea45b009400c858708a9225606680bb112a13ba450c03f01b648b244ac1b300d201bc0358e6b113251fc7468161023e01a4037806b1cd6006429585430a6e3b9445088950b8a190c9ef547f80d201bc0358e6b0b9214ac772547b8de6148a745ce8b1d1e11b4746547780f20bdc06e8782a8df033405d947709dd519e2368e6ea8c34cfc35f544b86fa213aa22c167233f467c039543185a202429b8cf7102ce3e1272ac4df1cb138ae10f826a9c13069c04e4e058d0e186a4acc68707aa4daa4a0c9411d8a11f4846494188ee11bc76141b39c0a009400c81b30b12161c22a80230032050403780691282395423e8f9c928311dc2378e52836750ac7028e091c564dc40d9944512b201bc035943108fa11fc8598ff50a3614ac4a05445a6e201a4a18847708e614a423789410a363b6a0d9c0c9017606cc1095371804600642c48587028138167048e050b1a) (ReplayFast.packedGroup 6 0x533640b883895df164c57754cb95320f245f954a5a94a2a4aa64d4a7286350c444354c783c2044c0c654c5a19e0d342f09132a78f0fb49e354c3879a0f1456654c1953e0f245fc54bf87ce5062a5ec4d30d6952ee29c8af4a9730f3458f54b78a7230aaa5acc3d254e319296cd2d9292d52ce21f8514a9435284a2254b187a24df60ba83be915f4df445754af82ea0f4441a834b077d52b642394ab90aa1afaa54c4e30d7d4f9619a93e4a94f1c34343873aa94b0f245f654a39f321af47cb5361a6c2393aa50c3cd078a2b3aa4fc3cd15cd35462c885931aa1527609481271371526e342868918ad526667c8d1319a2345489b8ceea92f13ec9de513789f64ef43829136a92b152429b8c24a9271c6492f495f8bb6257c9ec54918bb6257c2fe548fa56e497aa46c68921bd522e1e88880a9131644440548787f65062a42c6f1077d520e86e9264a9034b649615137a26e1ca296cc5db25b22082a3fc297083551f626986d4a8ef0cec1785471819e08624afc95f0cad50aea158658a8df117c30d46598bc21a2432c546b906a212432b5469844e184aa32c33505e1517e86e9416a8b315ec3748734a8ab2a741e48bf6a8a34b443429447908a222439e544595420f245fd543384c2184aa18c871236550ae41a8848a82f1a1c9b55413a56e1d3aa04cf470a6e28e2a00ca0708be283a9fbc2550c254f9612a82f0a7bf2fc41e48a96a79b4f341e683c515794f3654783c917d122be54d83c917e922a645788a8a78f1d443a7871f207d4e7638c874ea73314fc51348af879a0f14457537d878a0f345645373862a1ad29b4c7050e162f92994c01901a9238631f86b8915322a41e488e0910703744414e058e1a3812993c447278d4c76075931ca64b01949b9511583aa44523e0c2f50f814c1e07c886a9e6b020479a46b183b21ac227fc67709fd4b3e0209430a58b0194a3b52a78d0a4f32952c1d12801488606f9220a4ff0c349b451bf821246fa93cc03f24fd21a6073886890cf12ec433486580ce219242ec58510b9467e2c1919e8f6f07943db41b383ca06ca44bc03f112d49de0ed8158a4eb044ca0b526587aa450a8c0c1eb2301085e0ef8216a45b03bc93252198cea4b3a8e6c1e524ed46d60299218a0e319ec339865520e20304050809f10b2008424d50718cf619cc32a8499092e216401080a28cab20ac462809e83470b3c0d186550ce619dc88249958c7e11aa477c499092e140c46cc42d0a45235e24c849708724b12462c01f004222e615f80d3092d229e399874b0ea21bbc1dc857a90ef1b742b4485d830a15f242cc73310a306142bd86f7078520ae05f80c1057e00c424b46558346195416747a189b20c5406a465587961954477807f00f21e8446c867920e223523d0c8ef00fe01e433e867b20e2262232ac9910cf6235a0d1c2cf11de1ccc03d807f00fa19540d1858d10ba2144453856712e22164400880721ba20ac1e587a111ae061445c887709c2170c0f681bd05c2025c04c9013202a134499448b98b1a1ccc2d0820d132a25840de870f05ca1cfc1e891ac90b3195403f885d11de1ccc03c8858914f1954477873300fe01e4410880710b34a4c255887709b6175410687a090a3068c167867710ba163432a873300f601fc1e587a110a2200486e881b0ace233c0c288591196140c2bf866126220f0446283d107da450c46e48598caa216443b853511992166399820d0baa06f407993ca90a31954498867711de01fc03c84ad10a2112c465485180fe01e447784ab09b612b421f8655252621dc33b873300f601f42ea85250292077c42c850310a23c843308f1883470b3c0d1885d90ba19dc449c3c50796231a42ec655078a24923d1c07f12c2433c4b841a3859e195447781a310ee4a4c402880110e2437440d88930f46217445c88a707da1d3c1e5922c91731ccc0c2857b0afa1bdc89183bf07860f4433089612356265242ec677129e14d44b047a38caa23bc949889310122174400881b09c21ccc03d807f0f46467c4538677132a4b0c4b848a7879601ec03f88dd2586233a3d1c73307da1e8c3a786ef0de2448c0d2851e912719543d0480b8de20ef23d1c3ed0ea2107c340937c8f430f341e588b90cee229a0d1c2cf0caa23bc39985cd0b9e136c0f680fd040e08343d091cd03460f3445c41a380fe01e447784db0956202c3d1873300f619dc0508893023e068c1e588a6912701ec03f80790a3e149497390db21d63c823d0c2cf0a1e050c3d08677014246d40938129112546d603f807900fa3be43308f048f4322e48da87a0926324c446a867511ad47364a786770796232a498c67d0cee261a43bc97d0cee0f2c468465591de19541e588770cfa24c403f807d251e4b444c64931a54e23ba43bc07f00f201f446e92a525a119561e288ef079601fc03e89310cfa231c1f691cd24ea21dc426922d273a195293ac58d00f601fc40488232526159c46885a1119d48b638187190e52236a8e6c07f00fa1d443a786810e061c6432a88db23732124438872892630f14477807f00f201f449892a50cad469610693d4a33f061470f51998e9a45c63789122a2570cd48d6493180f601fc03e86dd0bc2176c44e89230e3e0fb43a6874f0d021954426880910464a4c2b4912b12f123be477867d126123be4778936a25716844b651058796)))) (q (q (ReplayFast.packedGroup 6 0x2cd42ed916f278147ce0c483ff23e615eaabbc82910d955d611d95738bb21c1c8725571869a1c543ad556f8e0e2f7aab6c847204d55ae2f0868928dd55a61a1841aaacf15dc37c5565819e0842ab1cbcb07963172aafc3c5152d556e1e58b6297eb0f1c5fa5557878e2cd2a9bc3430da9504e18a83bca2df45bc59f419f8e321d2a012c025033e555caaf94132ab654daab0c3cb14e5557eaad94132abb29bc1e38a8aaab71614a4788d6aab312b49e28602aaaf00940cf83cd2826257aaaacc091672313c62a844b01161764aa884acaa3b4f149eb5491980e38b6383872898372cd45959529166d067ea488851004a067c716954f151d2e265c483cb183538b60cf80251c59523634086d49c5b0f34aa2419fa9222144012819f2a3a2a04012949110a2067ca8e8e2d0c6e190ca46954787962a12a46c6fd0e6a15bc1e083d107962a1ca468a7eaa6f0f2c1e28a729c5b0094a488851033e5474aa3951d079629f45428a871c5a0f149098a730ade4c44a9b83c114e222141e887110e7a1a2431e8a7eaa8f0f2c428853914f154de41993d6aa3b29bc322848115362a3454b844b0bb654742fe82cd2a6d21462c28850833f00940cf951f879a547a9fec43927f92ca61a1942a833f0f34012819f1652190c7e64b29879e4b7c2c08b289c4b17843448650833f52440128481033e38942b783c107860f441ab8b27aa8e176c1e78fcd167e2c9c38895550d1218f459b4e25833e00949098fcc833f00940cf8581079e2ca62a58b32833f5244012848112be1cd437583bd2a8e176c1e88b2908960f3c59f87052aa212b4253819f09b63894aaac73d22b21942712c6810daa10542298e24aaa32014aa4c8030bf9551e1e78b3496530f3c595495f8792257a45cc8b9118a19545945491804a5244aa395512a91554e1e58b88aaa35164aa7c3cb14ed55361e2954b87962d6aaa4c645054a12045fe8c1b182e176c81394b71091551e1e68025292255161e78b2ca923009432282a509025244a2c954128b25514a9f902710920f2c4018e2d27ad55165468a6f152e112c81382d3909221344018809205a0b4c256554195362a061e58a80aa7f0f2c53e5491804a19141528481079a5242a99c72311e55246a48951f879e2ce2a48c3cf166a52445954b6787962d9a594c185028a06fa4afc3cf165122e6016802f1171238602a809c804b1924012945911c2504c9e648e1804a51644af88e127994ab613d8634804b257ca2c95412a3e202c1ff8025282655149568acd0a962b0a956c95f28b25504a8f880b07fe0094aa293e32a7e0f14a998a9e804b021c2c0948f092e009406a833f09d24ab41765545aa3e504c1e483cd2a432fe42a58beeaa3f51644af88e12a42547c56695438a722afaa8fc3c52a3e2a7aa90d45912be23841e483cd2a422fe2aa0c0bf01a60cbc24b82ed00420272470c33d28560bac1768055013a02fc07988e0aa7f0ce4a8a553d878a2a52a9dc0f3013954e68169537a78a12b2a9ad02d067208d41755533952e2a34a948a9892bf19144af552f983e54b61e68aeaa9830f3457254bb878a2b1aa4fca8d07922f9aa3ec5810e6950ae263947c962b142c0c5857a92bf5164a158b152982504c4af949f054a516424085db204e0f344248ad1296f200c8a4542b8c9250aa993c4dd264d50ae58a94c12826257c19e82a528b21204a1594b729762c7aa5bd4c128260f344af542ba04e0f34424884d10062024a978add0aa6269a58ad4c12826257ca2c8b15079a2c4258ad4c12826257ca2c8b15079a2b8a58ad4c12826257c1529459090252dc909856f297e18f41e68b15155e2c3c1a6942b09f22bc2a5bd4c12826257ca2c83cd0a9e2c4aa09c3ed28261d3c2b7917092bf54b44af8481054a306c81388491006176c8a48bfc92bf257ca5b8c5d242616046228535185554c62638496aa5f112c81684ad046a0224178495f854a12044af552d8902305c629854f18a2484c2c08c412a5a18f4626552d989e0a9434486590e1a2114444873b0b26309aa95c06d1a1154a6225806caa4f0feca92c7210e9d5306a2c93cd29820a94a2c8481115e0f141e68ac51576409c2258849109a200c404902d095a08d404494d8aa47374c29a8d9ca98351649e694c124261604a4a54c1a8b24f34a60951f0792548629c8beaaa3f14e4548551d951a2a5ca48c44b2921546e1ab9322aa3310cc2678496aa2f1bdc1df54598b0a0614a2c551584aa0baa9fbc42d27ed544e0c692469017202c3a7551186ae0fe41de5133a266525a470c8e1252d543e45583c911c554361e288b0aa17131c2e65509810e435428e851f085a04cc01955078b2e158aa82d4c32981540e3858ab891b3021c019813f11b154062aa94ff8ab62942a7ec0d1080953ee0fa89b2a3d7021c28e851f085a47aaa7cc5931b0553de1d28394a9eb2124a79c80327ad53c6086813ea9df15542a18d90a98b33cc6868cfd19ca31d427d94c4a9db00bc0108144a9d71a246de54e9878a334aa73c3c519d533c61e28cf0a9cb0f1468254e3869a0d9aa70c3c51421033601280cca9bf0f1468a54dd878a3462a6dc3c519e5536619c82f0a96b3184a5a8c48a9af1c441ea873ca9ab1c2c39454d38b2e309296ccc5118ca4b6462440cd819a1272a68c0fd0379533e411888b0e7550ae2f0870d2855) (ReplayFast.packedGroup 6 0x17320cbc025032e1ccc0cc950b093106660cb867b0cf21204166863d05a6066432c88a707962ecc462d3271785229e1e58b788cb30f2c5de42d3804a065c24d849909a60b3431e867b01a600c415f8679085a131c24082d3114e23142ed8b11074e2a6c1e58b7709f619645a78bb1069a1c448994b7797424c9c5d24b11aaaa19641e583c516c92a6e1e58b7695030f145af48c5980a313432c83cb177514465f983c7166d0b4e31e867b0cf21204ac9863d090254e41e58bc6859b00940cb867b09022f342408025032e19ec83886790932126c21680210062099406982bf15020b3416988c526222c443828a9b09f656141e58510901f0d3463c45118bb62dd45a5844b069a1d6c288880f0a292a6e2a5958a918b18fc46242d3ab125632166ca9b059a31246068b3d187a4b642c8844b05924132166cbe72b065614601844b05a6409c16482cd1e612f9e599958516612a6eac08c5095032f9cab6854b2afd065e32481968333313c6228c09264e31520cbc197033234e401294972ac6565454d85531a8646945404d43ab2a538454dca9b167246945fa4d398332009469c8d42a26f17aca344d4389022f365e68c39226e350c61c5137a26e317e1e58bb298732e9c1e58c38979b317c1e58bcca26f44dc85dc3cb179534e601281990932131c2699297090234e485d83c5293142ee61c8d4398ba44dc6224d39a9be317a0ccc64903312dde5b9865916ed2f1e5dc8bc7264e2dfa32cc4fb0bc21a243868e250cb22124442883529ba1cf2626cdb3217636f2602cd351a72350c2c8870d0cb222148b748a7ab263014453883127b1229e40d883d114d30166208c05186a31342c884dd0d124312ac9cc4b18a6303c9938c5a833300940cc9595292e564aacac4c70931564e24c849b01a60344a158031005e0afcac9557d878a55f2ac9c3430b9a1624397558f8b121732a4bc025093233a619c942a918b1204a4b88c529b6563ca5248c58902525c2a58ce907961c145d8865910de46ca32cc5e109f6207442388610fee231432c5497aa26547ca4b8591226e208c62c9591911645baa8fd51f17dd563ea4b85911046222c8b783c51a1945be344870d0e7542ee344844509ba42ea0ccc645004a06648b74b11ab1e13ecac883cb162156462ed88211046211481383cb054a4c445aa834d0e22217aac7c3cb175556361e58bbeab170f2c5d05589ab0e44dc1e58baeab0f0f2c5d1553384f654caac2c4fb0bb61c14a4b8591103e20844118835108a222c1a59027262e452aac1c54b1865560661a9137188155fe1e58bd0aadb0f2c5dc553987962f028b7d16f004a1204975956d2a7155f61e58b6aaa73544ca9c8bf9226e2fbaab6d555078a0f2c5b0913716d555561e2954187962d7aa9cd51f226e54d61e38b3caa3f0f1c599551397da52461e38b30a5d74bac1e283cb16d94bae59f83c717f545be012916f067a50ac24c516f804a45bca4892eaa9bb0f441a583bca92312042a79491294b0f1467e5491a9ca536ca4b881f1042200c4229027078a0a94a9a8cc2a8870f1467a4ce9878a33a2975c54f0a9231228b7cbe729ba152c1e28cfe97cf31942a58c4a832f2f9c0cb951ea28300c415f4be7804a063c24c84c709a64a5c0cb88ae918b0a944624197879a065a5acc17507812c9e15f83bc96232eaca4b8bb694e704944f74197804a153c0c780870902126424d80d301a2131c269802f004206340a38197252e52fc898864507a22c9a0cbc18f0932030424d8021013a10b401780d101a612040cb86450c923142462c17511730d2c1e14199965212620cbc197054a1cba0cbc18f204e2134a5283c910461fdc5f381970332112c780472f831a1cba453ce25186e525c621472faa260f02012c8a7004a19ec45c872f118a19ecaa748c5879a229e012867b11721cbc42ccb2d079e2a3a397c0250cf219ec399872f090223149f1914110b2229c53983cd16222b6458f9529162d29ceaaa8a9a914f0094462873323e645bc1f6872f228229cc97583cb16b12166399885911ae134c4534b598cf62d641e28b6a96b34f8c33d9443078a2d64a948b64a88719e433d83c516c54bae39991f322de0fb4397914127c619e433d848118364bac1e38bf8a5d74baca2183c705a62a2c81382a510b1510e546949110b221bc152956ca5d70f1c5f84c1b98362cf28b7d4430cf6021c3a8880b09a61a7c41580d4a2831c649ce94930e96125c9f884390af60edc37c4a73804a23141e683cf14e52c561f6880a94e719ec5398b3d273a0fb44af4a738cf619e49f18c1a918b009433d88b9118a550433d951e918b45bc1e5916f004a19ec45c92eb228254e454380250cf61cbca218733162a0f1453988c514e21c441a685db27b220c43ad84f914f114462ed8365205a14448ae5539879a45ba8a0c0250cf622e48b7867922814bae33d84812a72176cabe844b079a29fc54392eb1c490e9e1ab931107ce1c741d38895072d55f633d83cd14e954e633c867b228145be012867b117219e4240916f278255f422582d3204e0b34164953885a7112c169557d879e2a32a8dc3c717cd23163918087297e4c442bb88c5045e546c019516fa2de0092abdc5930e7522e639988b910b155e61e78a98a7830f3c54b516f8cf219ec2408b351656112c8b7863d0a9e2cf28b7c67b0cf2)) (q (ReplayFast.packedGroup 6 0xe72a49c6f70dde0efc0f2948f8b5e51a626c874ca8c3034c2d75445879650264e4854717254f1e1f6874e9383162c4e093198a064e348cf81850afe134489985b4a18710b424b50a98d0a513a4e0c5ad1381317e37e835d0bd61be25e4c483254d2f0e1e58bb69383270462f8b73879614f45cf4b498bc21a2498c936a9383502462f858b13820f141e58ba716be2eac1d393c716922e445d4871116e6164c342930c96f30a4c30949c1a812317c854859122820f2c5bc90c3254e120c5b8854113812de61e58bc917962de427086390bc62f0c34384eb21892d661528b58a813155462f50c396f6120c5bd859109d6137486153e98412107a9f1c3cb17514f7e3439128a7b3164c66c4c5f98be55b29e3c6792425317e62f958aa1c70f9c1ab93e898bf317c8a083cb176a2dd424190e2a68305d487052d989ee147294bc597289d46e69a091b2a2971a1c35f51418b1644de33c92dea153021c85484d10f6e16cc899c0cf03d644c2890c4e328c246ca854d19f2151438e5c990b989fa165c98a85629c5f165c39d4b6187960f145b04dd189fa541a627c71d06ae0ef41df889502fa06049f44bbd854a2c561ab83fb0779257e22f8e0491b3053c1d88fe68d3f10b424d42d387962e9a066d3c71629009604380250dfe313c06688d912be313c24c84d3098e0b4c604849b004200c406680251c5e22ba169c2d312be313c24d8499085a10e426984c7004a2ce4a9b87330a390b4e627849905a61a7a462d0b9217e11c4775469f989e126c01080312242257c240864504ca438c5b3869f1ba242ec31e83cb177a23145bc4dd19b6e37845d98dd11bc618f411d8d911bae165c22f9052a1c7257c62f83cb0ab2273a798cb1f0792344a5b3c3c516cd33a62c894f892bf19244af4bf587aa46aa4afc0250dfe021c62780cd12be23662c395950ba2126424d80d301a200c40178021087210b479888d90a46069439a867b057e2ca489892470de2497a4afc95f090233a49f18bf5181a312462c8645264e3142674cc4f12be12045fa8c3d189231942c881990c7e31625facc4f0936008401880cd004a38bc627849909a6131c6748c0917e933a6627802519d242a624d858b00620334010950899d3257c6745071aa6a2fe25fac95f29852e9668283c916252b0e2cb85911b29257e62780251586126424d84c709a600c421c842d17ea4f8c92f87510de20fb44af85870ba22e9429181a5165219eca47495f893600840178031093203344af8e2f01a212040c683c3054a409ca65884910e238b24afc6ff12be162c39a8679188214fc613495f885a10ec01780d1031a257c33d83c328560b5c30993de97eb313c24d802100622b0c066802517ea38bc24c80d30936134c2638c09005e03440438481031a44c431f83d120e22ddc59bd579166d41c659f83cf15412fd65618c4f0936008401880cd004a38bc240944517ea18fca65504d912a0ef2594c3c3077e0c4c15f4ac3989e00945948ac29e63161c8d288d89653126c0188021019a38bc24c849b006210e4010802f019a23643998b289587313c0668025079a126424d80d3098e00c40108439085a3cc492f86f11586161c2e88ba50a4606941e1948f0cf60afa561ce2f078a2b0c29f8abe9e63313c24d802100620f340668025090238bc1e28acf17ea18fc5634e2f8b165422712c3cb16c92e9606885871749350e2cb8d8c9a731bd41de4d039f9a2a7a674c3cd2a8d313e01285830dfe1cd433c8c4e98ab111c5e64c4f8b06140c28e92e7189b10b49fa4a75879629d25d2c0c1098e08442e84b898dfe19ec7254b878b06140c02e80590a45065ea58914a804b065c0128ba517110096324802496ef1a24712915926d52a3e37d83570e3a1be232cd137057d00965bb8659032e009424c84c709a62a3c5c38c0907962e325c3c4c709a62a3c26384d3090218fc60483cb171e2fd45c34a8f9812307caa28a8f234a305460dc53f1821302633d929696ef00940cb8b77181212641e582d316b530261e28b76980b10141de4bf58e0a46e47124be786be0ef25e6d0e327ad2dde0cb802516ee5654ac793cc96ef065c60f80251826120460a8b7727c63064716886f103a433c6084b77804a065c6098c15184216445bb84810c6e066460c4b77832e30540128c13184216442408c1703322ddc60c4bc7878e2cb25bbc025032e304c61085910932126c5fe80d301a2131c21c842d16ee0d5c99184dd1c5d2dde6108be917aa10141ea844721510666712915922dd065e3228197004a2ddc0cc4b3997ea2ce20ccc199032e4f8c32c8bc71a26340c65f844b2a552f1e0cb93e303320f146278c5d181254a462a4199832e19640cc4b77a926126232cc02507da2ddc3a84199804a1964aca819709322e940cc4bbb89f236220cccbc703322eec5884bc78332257c5ddc589291d2e9601282d309311966322865896ef134c24c4b4f92be2c461e283cd2ac12a6e1e6953e8d3f0fb43a8880b09a61a7c8a0849c92bf257caae4659832e549c9f1802509021264269925f29261d4438183ed0cb22a6c33d8b110a9614e41e58b9296230f14a624a9b804a065c24c84d30ea20fb424d802f004250aca9380d102be030414e829f028a08642a49408914f0f144df46598932548416983c718350b4e33d8ce8859b0f3453f41998e66) (q (ReplayFast.packedGroup 6 0x2ca2b07c585030a4b242bf913304c558361e58b68a60304ec980560ba75e1b12b04c3152275581e89d84d92739581626885aeac0733ac1e38ba2ac031fdcaffd3ed0ca1556eaab89c1030a5312aabd5ed2aae0f1429e945aaaaf555caad53898b1606149c4555b8a7a2faaaabc3cb0aae26fa5b3cb67078a555a5b3d55b17e12ce65b38b38aa8355045f655ed849e0d4437d83af0c920dbc1b8867f224a06b439a55e9878a544aaa5d54b17d1579e40d8830abbf533430255d186a244941d7910e9ff7312c5ed8c2513c6053c2cb8ffaab9f007c01695deab730d441d695eca26f137c2535131837606f4415c05302891836618854113dd093e12795d10c1a44c489b8c15105644c489b824f0c1a06145c289c12bcd44de898824f2a5144c62a495e290570d440c29125221e0f0c83585850dfa44dc39a882b2266573c46bd5cd043120ae2c2857d11ae195441580d122615676131857ea9671bbc39653cb8a6a339289bc585030a0fac20987352796030441585b510b918de27d83730c26047ca59460d8c1a18dc32195b8978f034427646378c1a44dc12783510c6e06b4ace465987da4a649a582be8c6f19e432c460d849e18dcae8860d2b722f1ca62951e978f53142a48bc6a1cf1a042c6819e8c1b0d448a690e7049e57a430690e72bfe0f1c2a989c8abff154c50550e786a24534873534b81a60c54afe50e78c1a439c1278a0525530f1c2ac89c2940b156450250e78a96183631b824f26964aa44e083ed0c1a05d494c8de51bc236ec69f95b5054a120c410884521ce4eec34095f91bb54aa69a5835125522dbaafec5af0ea157ee08b815aa6970d448a6934aabf31c7c3a6534b86a2093c2a4934b25522e32afbc0d109e14d2e2a48351049e4aa49a555f587a257ce1529298abe3163c52055ef86a24aa2af5c4d109314aa61d792a88c6f191cadc8351229a18daaf0c68523714d0e24087f68c6f093c31b95e90c6e191c2a78b6f976e0f1c67e4637849e191c2a495eb2bc24d0c31b848316dd18de2c892a7033215546bb86371af957b6892836eabd72e3c1e38cd6974f33bc1e38ba68c1b0d441d6836f06e2449430681ad25ad2dbe5b783c7196957a65c295e7878e332aaf2ccf9078e2ecaaf1c5370aa228e2a94c53d0aae289a065c3512b5200cca9480cb080a4a62af0ccc9078e2e0aae8c3612ba1577e0a295c2abbb0ec495f55dbab86576602b81beabaf1a14a6b52f787864bdc1df559190465642aeac3210d81574e4148852aba3191cadc55cfa2664f2cae6c0c10b69572e29a8b9cab931a14388873a93830fb44e055c589a2125a32cc3c3077e0c4c32c47bf854a194a154c2210eb21efc15448b9854a22e2adcd5b92b89571e4038814ab73093cadc8549049e56e41e5854f176d56e6adc83cb0aaa2e32ae2c24f2b65566e1d2959aab6b34fcada8dbb21c23782ae1c1bb037e03bc04f559ba6222254a5f81812b35570627d90e0ab7f1a1435f46598cb20afc00f803108a94c8637e85e526414e0627d9380a51b4a3439455bdaafa41c2addccd5078a307aaa6d54d178f2f1c5f455b987962e12adbc555199556d66dd84fb1add56cead98c490a92307aad9c5552b63153c60a4c7f8a9e31faad7d1ab2286323a899c0c3226556b6a6183bcab07560c2a485552b4f28cc1718d5cab0756b42a795a6aa53560ca9455ad9aa6150c6b755ab8796537aad4c08300522ca2ad3c5371b2932a6382870b0e0e32a2ad0d4bf2b370f9c0be953782b20e52127d537049d234e26890c2849f162cacd824f0b164bcc469531988e23fd2469d3190b16566ca4b913711a65694ac695a0a98b1c641f693c7227613642d780c329895686275858b186630946018c45188e2f6c4f18483029e137c7fc95a102b604cc29155a58932568e26884d3033d568628285070936056c7fc559bab36567e1a8813b2b3b09641b9559b91a6565aacccc2b0a8227a2a8dd51b1655565eab68c492b2730bc2a089ecaa8b17843418652a96b1c2c3848bd6a8b72cbc1e38beaa633162c98c94b484c713442da424f86a204ec1b8852329260dcc1d685050a0e098c12780bb28b65512ac6c5570a7a277aa5ac64729695626ac28c3f0b1e30c2ac2c5930b22308aa5ac8d32aba04ec8a0956d296942e624190b8ab07032c15f556daada56064f18547184955e659d83c717ed55b62ac95618a7e277aaaec58b0a4952c6a5883bf2aab07740dd54b598ba30f460684832969551604f81c0aa7f0efc1e08085298554e64e985411739234e46995378b16514e37e9452aa6b020c04283c0aa5713648805529a98600cca90c1811651525ea438181292d54262ad85431471525ea43949702fa0562a6fcbab236e2e72a61c35d06be00caa49c083010206fa469c58b25e6234a898c2190379234e32388d3281d27061e083bf010a1bc489848d3a9be2704469949307da0f14a61957ca9bf162ca6f851ca9f345c49e354e187da1072a6fc64713821bbc9e3957d13821bbc9e388d3078a530e29f8559140d52c60dd81bf01de0862469c58b138252c4a2288d32985537618482be91a727041e58b6111a62edc1f6913b09b216bca62c1e52265530ea2289c107962d845db8719278d52c6281938d233e06142d4857f092e00c459486f116c244c61f691310782526618a874ca92f0d5c1fd8721209a) (ReplayFast.packedGroup 6 0x312450282c9145604ec1b9858b130256a48264a058aaa28122b2c3c516b9065e437886d103a43740cb856496df0e94ab44a059a5215741648b6f17b641c45029497262252fc44a817502fa438c39190bb0b2231746b388232b55359e44583cb179645bc5e24c5d8b2231746178c592b2246da502cd2905922dbc8bd91ab02ea28146178c39236e0f4441083bd108a0a946b351ab8b220efc1e183d1054a56bc4428887108e359c1e58bcb16aa2e742ed84fd1b05359e62e85db1ace195a8bdd0711a520b245b7917b2b2605d4502cb450aba13f4502517ba24642eeabf8c64a0e30b245b7957d059241c2694ca2b05922dbc85d8bab9a522eaa8acd4db187942ee0c283bf0dfe140c8cf960f0e8e4dea5b7d0a51456152c5b740cb848e095c1d080caa14b04ec1b9829706e1413612b824721aa147a622c24704ae00ca5dcd125034a0dc25b7cbb91457093c1648a2b2a4635d2515c2c914562edc5b78c449b070d3438888349acf120c6064a2b8a9228aa5b7c35114560b246c18de116de359c9488235224a05d469f95b52bce40b25b7c2c916de360e51582c91b0615345334d838592182c5158d83209a0d448529291046a44940ba9381103e200c816854d144942961648a2b1b06359c2a68a4ca09b15345364d6786a2359a6f1c3a1221d360e51582c92b960b246c18a2a9b6f16449c091b12285360e1e393ca94570b245c6860d14560b246b7860b1b020d445ed8d831aca36dc6419311073e2254ad04db79af2378c0ba8db707a24a641528d25090652027fdc6852b9245643294db782ea16448a18885103a36dc9614de38b220d446bc906b07860f441529143110a211c8138db7890634926c1c3511456359e0c29125223d28ae164934c8c17093c3058d831456359c127855314a128ae6c1854b049e182c6c18559145536461e28bdc9b07182c164824f1b0635d26c2c3cb18a1360e12782c92a45350607587bc9a530f2c61e4c1ba9ea584232cc0eb0d7a0bec8a9460d8796307a305c60b0cb218343058c1b0cb214e41648ca3976e31161e58c489837182c5c2865917330f2c60a4b83854a1a04329460b8a92182a5a2c3cb1739281650285db217528161e594df187e2d52305c60b292e27040c281750cb22e6460d8a052aa6176c1e58b83168a13f48db8c3f8e82207a32cc60b138205f40c283ed06a24a6432c8227223d2e6616495a6940b0f2c5c0460b940a0b245cc860b19b528161648a051767152c2a68535148528161648a0525522eca5dcc55927312ece1e38b8c940b281466a4b8b878e2d525b9ccb5199e2d36223806c969719fc39a49c7a7d2035246cd4cd2059129e94e84a68b8745ec41842c991b20b242e1824f175e271c16485c3049e36cc5c58351075a56e46c694c506e205d46ea81a525f230e24e3c3cb188120969d088528593170c1648bb3104a0f2c62248258592170c1a88825075a56e46c8837102ea06140d28db7298a10746f183d11871209616485c32bc9166e05b88250b350e9e1ab904d11e50b2646c85c3171653142d695ed177230fc1648025074e18365c983cb18490e9e1d385db0b2e1834601848316e63fea306c4fd07962dd45a584830e824982164c3a70bb630fc3068b33184a311c65185970d0a0b244e38b4c8c1b0f2c5c98b4b0c1a2ed2651cc250b2e2d3444288330c824c246214c3fab1630ca5dccbb90796312a61cc70f09fa165c99c873e9717170c5c58b6097b700b4a90460d8e1e13f42cb860c97170d449808b8a978334a42cb8d409717170c5c58b99878e2e645c24bad8b2e34a25c5cb8b19952e665c9853b13912e2e66d853b141516be9ce96070b5d2d865b0951e969b2f6c62595c9188d23660c288d91382361246cc8d90b862d824e3d1592c2123660c285c32ba2547a3a0c34d0e2e20d2306c34d1715170eaab955b049e170c30689c70e8216b467483a716e62e641e58b95169a23644e54b99984e15044f249cfab0e30d23a0d5570c1a556cb0786ef0dee140c0c285850e821cb24e3cbc10796314a306d557074e556c1278351075a56e45b9837102ea061409d81a50b5a10741e8860d138e33a4b0a873f110a20749a991b71aa9271e6cf8ca32752298a306cdc5192629246c18ce92745170eaab955b049e46ac2d685c32af218344e38591074e2dcc4e79598938f183432486fb0cfe499c4e34b73a636056c016835f165118365b9860c939f0f2c5cc8b5111b2273a5c5d37f2b91271e2c889c707962e2c34283b10c82178c8524b8b973614d45c549c78b220ec432085e329364292416d197272d1d061df8b29082600b489845c3aab646acaab9579175a30fc61c874123e2170c1e589c68b872cc4600863d186e45bc0cc8689110a222c4198847105a584416495dd269207b424f85c28e832eb461f86850e8222243b094a88e8357243a051f1a7c630ea61fd1f1079656125d6cbad079630faabcd5570df6093c1a883ad2b720dc40d681a50e6a577433f51abaaae556c0c28d858b0a583cadc86f70a063256ae78b28990f0a0c1cc4c4f878a55e23a0cc951b0a321c3428c4f07a21d0264ac70f23561cec1e88685189e32525c8d60d17ed271e4e385411721585e2c885931b0d585638787111915584e1e28c52a3e316448f84a378b22164c51b53d98b224f62a23d4472c23176c329537ba6f6))))) (q (q (q (ReplayFast.packedGroup 6 0x49f60eb84b724f950aea1586970cd15a764218888ad371d842fe8e0508da1afab4bd697282d5a6619a84fead2f1b04b35c3d12cd55a562498578ad27455436056918d82075c1ed9154ad1f0eacb2c53b7a6125a3441983d110aa4edab46d4172d17465c9845259873e49628aac0eb096e4552b44c6852262107c18f91b8a95b0cf420f5167a95a1942002c05d2c59000603d8001000a459a8bac833102218141b285148ebf1c443af9142901b076404180fd22e91f3e40687cead0f0754295962aa3c303e403481eb23c15a1608381c502f15a0e08981b2ad03131c820809d0042015427f8496a4230754908567f8cce4dcab3ec5e70cd559ee34a866a9c3f160c70f56798bda4a8aa8bc1852a2d4a1e37886ef030a4a1c9645677890219a2b3ac667092d59ce11a9308ace31b04b37d33f0e5159b641988472612584411a82a505d559ae18f841aa8f719f4a3d8612acd34a8c15c8d38a54719dc95144858e1a121298ec2fb263959960b09664ac6b19ccb1a53cb8b0a4f2a79ac1eb1e694b3e06e92cea4f3036c93c41838b0a060a979c58325e5599e085927684d3019413447cd80c61f328c2c61926ee46141375665838e58aa3dac7b50ed601cc003826ca6eb01ec9ba566386760cb406a566180b6449c0a0565f8e321d2c18d939cacbb1c7c356874cacb708d415282e886ab0d541b8565984a2443ab2bc2b1078159563a6831505920f0408c818ca5671a749595653861e4d921fac3f507e60352b28c54f0aaa35aab27c5912285593698883e705ae107aa3bc09728ed592e06780d10d6919e633c96498dfa556ab23c0ed013d24b610692be8bd723f41e2892c86b317ac124827506b208cab22c7990ecd590e06185b4a4f7083493d564189f61452b0dd4c30b16586c019563f817e51c2b1ec05b028958ee0ee81b8ab2300cc0c0953e9eab3d54ac8563983ba4bdaa9cd539176d58de22785050a4558d6349866aac67020c04283c2a12b421c8498739212958b6043962cac6307ac1df5593830204c40df41838306564ab17c5b50af94886184830f0cd52f1e05e8bc6a2630f4486f4043808648826c4cd89226236aab16c42d006558ae0828152ac530cf4178562788721252b12c39924de0e5a63fc55518fd4d3637b86f52699359e05e8d66ac470c6c35c56218a624dd2ad0c5850a16060cad0961fab8a15faad0c5852b4215ec24b818322192eee4c08bbb1ac958760bf857aac3704cc0c094b0ac331c8caf286f8aa131554a8456158732045c37c560f826200cab06c35306aa00caaf2c3592bc957b602b9162abcf02fc06086b8abcb0d6c0194fa7899613b26a8c0651f4d291e6a88a46abbb5264a7f55d18b16435401981330a3d573eadb8cd50a9233f2adbc54f2b6d35864f0859713bd291e6a985971ac128de51b8a470b2e28e2a94c5492a51572e52795b98b1e29126a6c4dd1a9956d63ef8886ab5f162490955ab821e044437c50718e0a41c2ad4c0c101a20862ad3c35b072d56862c28578ab33025c0de55938a1615eaac8c7071b4d562e26e8c0aab0f0f546db5431a862513aac2c7bb0f494fde33b93f72aff1bf4a1053f78572179c33b866f0cd6134c9fb8494a48b0fa4922557d82fa0f02abcc6772ab7162439a5557812e0cec1764bb997720dbaaa9d5530aa214dc52255539abe151451a54ffa9fe3352a4cd4990a7252642a98a06aa471a1489455218a8630b2627cc4f25f5547e2a38a30a90352042a8946ea9ff339429d8a14a9bf0f5486f54db8ab62772517c54f145d53362a7855b144d53162a1855b138946ae01391aa945f35642a38a2ea957153c2a18b80a933150c66350a5a14a16daa4bc55114d952066ae8545146551be29b8a429fe34a5494c4b8d971a2e7429d89d29fdf3fc473484751fdd4fae2ed9148a7c71c143858cb0a79706142bf52f58196140c0c28b2900624bd29d4c205034a4bda9d1c5890cfe484a97ac589233e4bd42bf53a1817e02f42025399862e0a8a9bdc01925054d4e2e685d50b4a4ac29a6c43d29854ce62158466a62f139c2749346a603176c3285131890634c264ac0cb192a0d7c89852f987962f8296cc20d07ce4faa954c3ab257d4a461868404989f4c5cb084b91989e2e425a5c70116954986622836ea26308342c48185226146c690d85d4a357006c0a29492a2f71a0ca375133878a3082871c2a5183518363068b8ca17720cca554c95819616240c28c94a14b05f489950718e1e1c446474e0d8e1e165c27e93390e75359e06085b699470ffc0be83be987f176c61f498189f613f46ae42c987fa52641de424f8b16147a065c0cb049e260416494ff1ba52f6e9f690e09303093c4c080cb0a7e156451d4a2b87aa30e24c0c24f01960b245df8d8501960b241278351145604ec1b88bbf078e0eac68240cb93022f6ca2280cb17b626041a8958097b70b244c080cb06a2328a5e1c55714cd26062aa8980940b19449f6856693030b24a9c82c901960d441e59592819726045029445019526060658a0505922f0a305c5ef1c19032e4c08a052b02359c09d83710756182c6b3813b06e20dcc892817d0b161cdc5ed851f0a0a032a826c185077d359e4c08a050a9e354c2a38a28832f165c0cb4d29887e4b62305c981140a182c852958098bb150c6cb460b930228143058d710aa6296a4c0ca050592) (ReplayFast.packedGroup 6 0x1af407582f3062e0c4c77b8ef92ec63bd48c1911d2ed51e4e179830b061a3bdc77f822506fa09c43c993fea66b4cd40ff578188ea3c1abbfc41123014cd60b3976e85eb0bd499a564383d61d2433396430b6d5df635e8326aec35d8477a406980d203dc06a577b83920be43bc5779896a12cc25c8f032eef3c14785862725dd5d76bae8f02aeeb10dc8745773886643a2161c2c31df15dc6bb69336aedf057c77751e189824784784576d88ea11b4718920b1e0140fe18a84d30cce40fc24b8499006215bca3a82beaed70b0c193438f871e3bf2347c38b1df90b5e1da873701820c4c16b8f3b0692193435386bb0d1e3c2a70ec07d1c395d8e23a9762aed31b2427751e1897612d47828f07010e4782bb3c07d00f63be4bb2c3b91de11a4617b806510fa1e048a9821d044a209c1608ef90d220ee432683b516515d8e7189761852a3bf2bafd10b1e055d768858f04a2f30a0477e4fc585163bf27dcc1c302b93dee1508efc8847186421184c308c107f68bc840d039207f2310c6250c413dae04b81c09e23153c2ad855514511eae3d58f7a9d0f3a1c0b58fb89e1b05ac0b881731ed50b2e78682cb05863c42786cf0d058e3f1253bca73146929bebae975f14ee049c537575f82460494596575d9386267c09489baac3b1614b0e575b89fa55c27efcfdf1d854d169a28fa0aeb35d647d484a31e0d5d66252849f1e095d5e2d2925eaeab13143bc575380a6051aaffd5ff05dd5d461e181e307795d3e2e58acaa93b26c45728127153129cea4e8a7315415d360798fa6ae971bd433283c2ae9308d427f54578b66515c06a5747ac6216d2a49c56b2db147a600f91e892a304ec2c59492929b021c042922a8f6302144a887b112994f9633e93e4abff006c01495fe8f7b03ac3de5745882654d2a55d4ab078e5262b17c081010a47daaffc33904c955c624195ff0ac5515e06380c3010e020cb17523b8cee48ea91ec081010a4e0a793d23d0cd93a5606280c3010a020c7238405078138f627e95709c77515c7934e399c763a5471c82c31c793a5616382cb1d295d0e2508e58ac8716d42c0857e9c8f0d5cb194e359c6a157c72352e58056006c22b51db818e590a758c10910c93a4e042808325c9219643291db254938ee71d8e9305a23ac2ba0c67b24255cfe27e84830e822124328573dae7a0ad4ad6573d8066062ca9f52df8cfa4b7ab9dc5e7005e0ae41af92a3245e0f0c269818b09295ce60428087245d50ce33e845128655cde15c84ff05de5cd6078809cae67112c9eb573189a6483ab97c0f5009d5cb631a864aae5720cc3025729895e4f143025727830a52fab92cc090195271eb3189c6ae471a049515721898e13bab8fc20d0b9d5c7615c9310ae3745742fe571985ee09b244bc771112d5c5e07984eea94b52946245443a8863102b15c1d32c555c562a78d5eae2727b411d8a60ae232bac0938a9eae1f0f1462c55cb878a31d2513c9df135604a45134a37946e572c52d4a0589062812416c82d25f55c3633b970b8bda19aa946c5e10d064a32b84c3ab2ad15c1e0ef81d929f15c161d8928aad3f1a0cb4f93baa4cf1bfc9335615872e0e640f3961502b15c0e1f6841aae030ad41e156ff9d3a5bf623b9050a42b007c90a56fb81c6470ab7cc05301455bde3509072adeb137c362565389b2594ab79c6a1033d582eb058604ac630794b1856e780c25b9ab78c0e301ce03ac74756e780c6019c73550c9881a0be486451c5a38a470a725c6ff1c95513e2c8944eac8f16042c4818cac6b012cb2345c389f6176c22585fd0906170aab3c05b0a394e3e27e938ea0071a143294f1baace0f0a08cc67705720f041de86f5023206cc33746b589b21ad23d8c5ed2c691eaeb7390031e3508f63d891a10f561f2411e56ef80a6458ab76c10d022215eab75c58b0a455ba6343870d22511cc639881baadcf066c78d56e5ad1a29b26bbcda514ca14ec6bb56e3857e50dc90c8264acdf178c35984d90e9d401626484689eff173407e85ce9e3b3c740ca81911e513c7678e819b20093c9e7938f029efb3df40c98f849e4f3e1c0c98f7e9e373c9c0c88f1aa007065480147cbacde1b1235ac31b0d6907f60fe87a90f9550be0b9942eadc305cc0b48e62adbf132c92756dd82e605a473056db805a04fa934c58724d1385e01b808c82a704240a942019c2e0802b6cc4d12809224601b8890adaf161c0f4851f0a0e0562b6ac29d083d5b4e2ae818ca38b471419256d188ae00bc09f524fa49e03fc27756cf86061de272ec17302d23972b66c0bd01a213ba861c4c721855b1e00e96c6ad9707a40ae56af80ba00cc22796aead9301f403d8f188c131824b5747bd84420b0c3de56c7805e115ab62c1611df95b0e82e837d21115b0633b95aead7f2c1c4d881f7158d5af60268144ad7703d410c56b9803a43f2008c0112d6f005443e49b9937233fc50b81f3159d26e64dc8b0d03e2296a4dcc1f703ea26e2b3ec6752cf90e16031806507095ad633d82eaad6716042d0857aaa17167ca858578ad630f3459556af80ba0992b56c6f30af615fc21d95c4a6ff4dfc39f56ab8b0a484ab54c4d109292726b5489c90a96270ab54c5590aa62e125c6d4ab17194ede34393b6ad4f137c22396a58d7e4ebc2fe56a381ea084ab35d0df2cd646e2b50c685179a4c04b4fc49f0d7d)) (q (ReplayFast.packedGroup 6 0x4cdc718944b1de5045ebb580151e163f1477b80b71dde07341378f03015e040c01781c301a60c6c18a8eff1df20df414382d702f6130425d855d1e123c1424e86a90b6d00567e28ef7016e3bbc0e6826f1e0602bc30c84c3002a045c77d976b0d1e0df43b48efe822f00541378f031f8a3bdc30c80b71dde0c2477c852d0f2500561378f031f8a3bdc30c80b71dde040c01180270386005406b80e501aa3c1c26584c71e122194782401584de3c0c2618fc51dee186405b8eef039a01ec03180af0f021e0c8ad87f90d1e0a3c77d811700d638c400a800708c2053c8a8428f816e3bbc7e28ef71dfa09bc78184c3039a02bc03d80630f02456c30c828f282a3bd2347c26f1e06130c05b8eef039a02bc03d8fc51dee186443d432984de3c0c05b8eef0206008c01381c301ae039406a8f070996131c78491151e090b5e1378f03016e3bbc03d81cd020602bc296919c84df0ca4137862d1ded09be05b8eef005e09bc0ea92251e1109be0178027016e3bbc137837d1dfe02bc19486150d1e1da41bb81c31dfa1f1c77d841110b63c1c072840500c6387477c83b91de201ec43e8781043e209c77a82d708c51f1e3e384d724691f1e057976b0d1e0ca430a8e1d1df202dc777826f06fa3bfc78587c70d2201ecbb247c79e1600bc35e90e91e0d1da618683131df63be4bb58e1c8d1f00bc25884628c5f3bfc9968ef8872702dc7778023004e070c92180ff1dfe474c1be8ef6865300bc233426f805e119c91a84d51e1202dc77784b103aa132478380e5015e133c782807f00c61e048ad86150c5a09bc77b42878f364684112828586fa09aa08bd76b0c325074bb040b7816e034c08b8115005e3dec718828508ee3c0a142ce1108c902de017868f016e118c78140b7816e3c2c013802303861a3c06a80d7050e3bfc1428ef702263bc405786190986354205bc113022e04547088f3b016e5d2c37c40b7816e1a3c31786b70d76070c0898115050e3bfc79d8fb91e0a009c01180d501ae3bc4057810307260f0c202840706663bec19487c70f324a943b4462f9c22044c08a81171e763ee478286150c5e3cac7814fb98cce0f0a79dc0b70d1e0a1c77f8117022a00bc70896230c2a18bc7818f2b092e3c12795c0270046070c34780d501ae0a1c77f82851dee044c77880af097635466a881c52ee23bca6a8c07b10f60ddc8e440b7804e008c0e1868f01aa035c1438eff050a3bdc03281131de201ec08b8115015e040c0178e110e8a1d2437c8f0903a2354478284bd016d35463318496816f02dc3ce92a48d1f1a3c0728f0709923c0c3f1cf7b08ee38c2347c2871dfe1a3c77e838d1f711a3e00e87e3099e131c7818f0701821a3a3f1c1131de201ec05784b1050a3bdc03280b70f3a0304081801d1e0a4a9478484d509963c0c783868f88ea43f471843e38046009c0e180d701ca03542668f06871f5adc230428782260f4408a83be850b0e3c0e1815c815f0bcc1438f0b005a02bc142862904f90a1605782851df60be43474287850e02ba17ed2a51e0902be05482f3020600bc00e8023004e00b40e18ef7060a0c0c17b82fd1e163bfc77d8ef9015e49fc06a80691de638c4a6183b91de20f8c15f8f3b067e3bd498f86b31e121f8c08b850b1dde12740b38f052386591495247e39c2218821f1cef705fa3be41818eff077202bc1828f0b03860f8c3b4cf0909171d24b21850b0b6d0f8e77b82fd1df20c1478586671e0a19341818eff07723bc405a8103005e157c952879f0ffe122c21388991e0502be77b83051e16134c78284d71e06109c26c8f0900460bf477c82f71df60c0c77f80b5015e02b4081802f003a009ca6183b91de2157c952879b0f3e1ffc245864d1e763bd410f875900765d8a1c5c1d71f720e3477f42898972130c25f8f071e063c14043885a85031cdc77981c706ee035c05c8efb038601c40b381011dfa0e2c77f8289081a0f8c3f1876905024ffa434c30f23511dae8ad90328387070c718876b1e06034405e88688387070c783876b1e0603443bec47b0ef921a623187c5804243f2072c0e52ec51e9615096c48ed7070c0ffcf0708ea5d8a0e1d7631f8a3bdc03281c303fe3bfc0ee81e303d65e147798ef11e12038403d876b1e061e9477e829d24ae3bec78082f7007a45423d2c4c5097a5dda3b5c1ff1dfe078c778807b03ba3bcc07081eb1e12079c777932b2f0a3f1477b81c3098214c402f8d5122263bec3b591c32f1107fe009975d1e563bbc0ed8ef301c20784778807b03d23c240e180d1017a10343d281ff0b7213cc7e28ef7060601940e186bb0d9221a478597550f891e96bae8f2b1dde076c77980e103c23bc403d81e91e123f1477b830300ca070c3d287a90ef21ed426086152f063c0a795d75d1f8a3bdc1be83031e5645b477980e128961ebcbc3578985263bd2795c79522b63f1477b837d0386517479580e32f0f3bd41498efaaf0b07740f38ef302ce3bbabc1c4bd25de3c12bb5c0e32ec73dec718516d83b60764777916d1de11a3e3478efeaebb4cec0b981db1de550b626184bf2eb909c61388e30850f0bec14353ffa3863bd2142c2851df91df690b8f0085130be41838efb1e1603fc26691d2850f0a1c77d427185123bf2009cefb053a3bf2006c1d300c60df4006877d233a46840098270801b0034007942ca23b) (q (ReplayFast.packedGroup 6 0x3c1c7bd8e31001a11ec780400d8fc63c0c21587e31e06118c0378f07022e1f8c78180131f8a3bdcbb584d7099e3c2c78286bd00fe119c30a800d0d223bfa037c0a70fc63c0c0aa812d1e0a3c2c3f18f030992070c037817b029a4cb477c864f1f8a3bdc112801305ee0e6c8c1417b825a3c1403f87e31e06132408b806f00263f1477b82f72ed6070c0bd8e1d001a18ba0bdc7e31e06055630a9004801b045c0098fc51dee0bdcbb5800d038621ec1bb837d2edd053677f84c90386075c0e48f091de648c487c85c90fc216d2096c7e32ebd045ea168f0b0fc63c0c072c62726bd02de1bb800d03860534bb740b59dfa0e2c0ea8eee815f179c30940ab801a070c0ac40a79ef638c4266847d08ee3c0478186270b6101a62158898804719dc178401581fe21a2008c019002a070c008830f23c500560068029003600ac0438f0509763c0c313940a80233bcc7188efb002212c40e180d5002a3bdc01180690502029c94186290d6d029e25881c30b6901a677f840d1c62059c05580b522f23bd431491c521a20b0a011cef31c62005477b84b1038600443a485b503864a0c3149222802b00440b380ab016602d400681c3109e512c1bb8eff2302101c00a85b925064cd491187a90c2a1ed200ac749096216d2008c31906363bdca258efe801b00bc1378f03002a3bc400684b1098212ec0348f08801b005477880b71dde02bc0818023004e070c08b8f09051e00340088f0b02f6136406a80a71e0e4cdc8f680f91de63bec71881670259029e00681171e120044785817b050e0a3c1378f03016e3bbc0578103014e3bcc0e3847522e61e9471840a784de5db4781406985363c12008c26f1e0601a477b8619022e3c240068287051e02dc77780af0046009c00881c71de63dec94097811c61003614780691dee09bc78180b71dde02bc13880a706163c2c30c800d1dfe0c341898efb1df244748c18f070f721fe49bb84231e0a43ac78040a781a60a3c0348ef7022e3c241378f03016e3bbc08180a701ca5dac7838efb07260c3c18481551e163be43ca86190ed50c2e14780691dee02dc77780af02060c6c18a8eff1df2074c1be91dc84e30a3c0348ef7022e3c2400a8ef1016e3bbc05781030aea3c1403f827106163c2c18d8eff03a6473a185c271002a3bc408b8f090aea3c142ae828f00d23bdc1378f03016e3bbc0578619001a475477f864f06263be2138c0d3051e045c78480b71dde040c05380e52ed63c1c77d8393061e0c240aa8f0b1df21e3c3fd8270851f09bc78180b70a5a3bba138c0151de209bc781855d0aea219c7824069816e3bbc1378f030a5a3dec718827106163becbb580b71dde0c5c77f81d306223be403e80af00d109c6138826f1e0611d414742fd88ea3c0a16bc4d1053715d424a428f822e3c24143826f1e0602dc7778023004e070c783928109963bcc06a81c701f238c40b3852d022e3c2400a8ef104de3c0c05b8eef015e040c8b9807f08e23c14780857521d50a1e01180270386035c07280d509963c1a08bc11703ff3f1477b4117851e3bcc08b8efb04de3c0c1438f0b0c3202dc77780af1dfa0a6c07081fe853707542988010851f0a1c78581171df60054778826f1e0602dc777810303020a3c1868eff06fa472c8fe9210851f045c77d80fb04de3c0c1438f0b0c3202dc77781c3051e0ca41be8eff1dfa1044108428f84de3c0c1438f0b0c3202dc77781d50a6202bc0084287822e3bec05b8eef03aa09bc7818531002a3bc4057810303860c3c1f1817b233a0a1c1be8ef31dfe105407d8181042105ee00a8ef1005e05ea143c1171df60c3c1f180b71dde07541378f030a6202bc081917302ce5b140ffc29b1c61045ebb1976b016e3bbc0ea826f1e0614c400a8ef1015e00bc00886191e16045c0bdc07d00fe3be478284d30cce062c24e4117816e3bbc05781d504de3c0c298806982064cec8b940118fe60044230401584de3c0c05b8eef00c602bc03d81cd1f8a3bdc0348efb051e5dac30a80151e1214c426087830ff20e3a00ac2871dfe009c01181ff002a3c2c0ba826f1e0600bc00e8749022e12ec25a8f051e0e1b24b3f82d6822f005478582871dfe1d2401380691df6045c01181c32ed607fc06a80b71dde073403d8063015e040c3bd879902f615746b3428780d23bec7e28ef7016e3bbc1be828680d300547858fc51dee02dc77781cd00f609bc78180af0206008c01381c3061e0f8c0ff80d500d203ec07f8e311de63c1c0b384b51dfa58843e68f0906ee0df4bbf8efe83ff0054785826f03fe3c0a147c0151e1609bc781828f03ff13340ff428f82ea00bc00e8023004e0b5c1378f03016e3bbc0e18175002a3c2c77d8117051e3f1477b837d1dfe122c7848531004e008c06a976b039a02bc03d80630d1e1e0c3f3877b0f32040c01782fd0e6e16742ae855f1e0a199c24e42fdabce199c17e448b804e008c06a802f003a501ca61848b07851a3e05b8eef1f8a3bdc147837d1dfe3bec08b80151e1605d41378f03005e00740118027038612c426084bb01aa3c2478294070cce0b5ea6183c2851f3bec08b8fc51dee09bc78180b71dde008c01381c3050e3bfc14784b1096a478406a93371c62213c779428f9df65dac16b4287822e5dac7e28ef705ae09bc78180b71dde008c01381c3096212d406a8f0701f2) (ReplayFast.packedGroup 6 0x45768e285d922b947162ec9148a3531e0c31a50078e1a164439f4e73a00e11dc739519d89c21b12259c0df09653dbe26984949ca339440b58f6e9c9305a47244a7781020ba2539ca7314ee2bb40918c20a33700bc01081468b3701ec2af84bd0b3521fe1228253006512ce25084b310fd33e6077821096132c24b8881250246307a584ca33136e04a44f6427184e229a255dc3cd15752b2617b821f00820a1252acac919f22c240f88a54a30b2e741e78af899231c2c3828c90a30741c438b8cb2a2f30f144f4414d8b1e13740a64ef38b063bca778c0fd1de138463868e10850b0c0c142516d8e1e55ea8b5c1df24a9456e0799680a2a31604a8551478ce650aa7bdc02d1ef53db60678f6c8d6b12eca2444878dce121a2e2c5c52e9918263a486b4845308a43045135867a5ad288ec1652d0d44560c89684a18719ccb3d4f558e4e3d5285dc67b2c5142ce2c192ba89170694245503380f25b227e9c0f31f593f161fe96549f87162495a4659897219627dcc30523093dee00e95a097730d445dc4f6d87e64d2a7aac7051ea93cee5db94809e5716ac8f94f0f81de3eb2704c0ef1c11098e2ba82629db704fc0a1805b25e5054e0e681529c2f0b1c70b4ed99db211dc239846f1db53b6676c847d08f23b8a76cd0b308fe3b62785d44121313c262c385cc890f1bb437a848695933c240f981f715913c26a7d8a109e0f19ec93345738dee1bbc9e3857322453c161a0820908413c0e2d4925e9e03077c8fc4effa7e6466c28f4efd8b124c2c965427984f209ec3594efb8b1244d277cc72304f63bde1ab839d24ea0efa615c68721bd1b0e13d94f689eb1cf427a86c293d327a42a28c2a9deb1624b8f4ef3a5e6430c95d4ef1899a00ea777c5d90c353a1e2d0819e9c9f19f419a95149c633dfc27785cc9c3b38746fc86891bfd387634286871be908f66fe8e030d063802020c21f05a20374020823c9c231784344861c9bc71764a53969d1c0936e634290bb27ad354e33786691aa30c5435b4825904a1afa5edc68702a92ede2a194cc945354a4af18793945215146a942cb8f260b2c787487d8d0e505cb4e861c90f70af41194869a05e3f2c0b38ea484fb0a8c18b827c90cf078c2024865875a0dbc378872c90b7517c418484f89062f6c32848278d0e0f8a3ffc5d905f91fce11a95728fcf0fb43cf93c6815f19d405747e38bae1b5c9cf866a8f9b162c0e047c7a40e48aa3ddc1851acd1ee61a084208f6b07ac3a487b5037a13640c285b683f7071c0fd47b58b0a162481a47a982de48323d2c71f0b4a1aac3a5479f883a106cb29874c8f33016ca7684588f2702241658fc305a23f4a3c1c43708c51df600f802d02811dae05f95648ed3016c9194691a93a1a44092812913cd1a46516812318311a3e07780a08ccf57248cb93d68c671a14b08462f8d2a41ca30fc71f0e9d16760de80530375159e02c8055037d153633b9212899f111ca8e84ae89834af412f80fa894f04340c6449d80a654ea245c10d03b206321d1c3a3228d121e21b84668877168cb0e44238cee0ae417743e389c21afa1cdc43b09350e4e41987d327b617fa1c7cdc529d636fa14dc13705350e2e33d825329b10ca609b92da86331a543a643118d2659e2185c69924710c26b06837285fb112c2fe42f5826e0dca171c4df27090b0e1288de284ff0d3c92c839f04fe106a14dc25d25b50a3e0178021027d0a261448125024e2a72144cae902463072143cbcf176e13845be426f85c609bc2a985591aa50a0604384d126c509c6590812318c109be1718d9505c615346ae426d8b1e36ba135cdb92c2e3732134c02f0929098e0f29604844b08947b681711cc908960b581651c9d07fe22f861e83ab0cf420d41c38bda179c32541978cf613ba0bdc483262a159a0aac5d92d49053624184a7271d04b6a178e86822f1a0c35f40fb8cfa184a05bc4fd032d02d633b970d05d61a049da40b3813e06e2055d2c9279658c413140a783d616d2037c677057219ba01ec25d027a0dca01dc31b26cd002625b80df0942157c0bc879f0f3a1ffc3ba84870012023a009c1e32c7500462f186b709a619ba006c1ff1dfa003417b829d1df50036006801300225de499b401180263dec01e800d02020044782803b2ebd00460558eef1ef612fc25e8010807b01bc00980b301563bbc00680d7017e3dec71881c301fe03ec1448f071de63c2c25b803d02ce3c2477b8efd2efe517477f406f80260ddc0378ef72ef202ac777800d1ef638c4783933701fe3bcc4278efa80df00ec781803d23b23c1a01ec03b1e0612dc25c8f091e1618cc918403b81563bbc0068f7b096a130c2608f07266e004678580111e11004e0ff8f7b1c6200f477a821f001a035c053803b0eca45ac135806f0f76004c77d82f51df209b40558eef2ece0ee413481cd1de101be01e8ef5043e00ec3b2916b04d6029c00680d71ef638c403080b72ece1de201dc03d1dea3dec718803b01563bbc00680d7018201bc039403d852e3bf2009c0a72ece02ac777800d01f63bcc0e380ff1e0e035c0608f7b1c6201848a8803d0025029e0ff80ab1dde3bfc0e9800d01ae3dec718945d01563bbc00680c11ef638c4037c1671de64cdc23d80139e02485c17e400d8fc63c0c006801309aa02d4784401380de3c1c3f18f031ef61df4718400d80de)))) (q (q (ReplayFast.packedGroup 6 0xd1e00c85850d2a19cc92892f10dca1b9c78183190e9619a41fa8575068e082439892b5037a5bbc36a46638d2a16849ff866323ea1bbc86183b92d654fbe00c80d12d9a4fba1f1d3af07c551ce36e82fca8bf03c40de53c1a4a64f0486150e78896120c2e190e727850e7e00c8721073d51768bf8420a8ab1c7ca39544b8bb25c6aa24c6ff25e134e615c8d3900dd5106a8b93caa85f1bdc9e552a58b0a4a92a0ec235023e4b6a952c019030a50749648137254950b689d865f078150ae00c872f2d2a00caa0ed2db06a206142b392d32b85198e2c085a10de61bb42bc866327fd505637c92078032481aa05c0190b424e540d993fea80f1a84b3c53ff8b421d2a9f9c29b0f5d498600c9260a7b7098c33453c18be65aa28e1c09723f940fe9e386e50dde0fb430f8751101653e42c0903f0af121462d085ce8f5f006442892c9056a1cba0a8c1d9034a0842058c0d90f5e470c0588150a76b006409b960ea73f0504a1b517b8bc245ea9c2c25f05e14d9e2c68ef4a66b4cd41b95363a5e2032a9a5c6770cd54b8623890449f6f04ecb754e858b064b8271cce8502d63eda165ce3902d60b2a99dc55d09294cde12892daa66b1bdc291532b8cfa499a98fc251255d3fb634189e897072e0c7f6530b86a24132982c6f706e14b362ec845f0bfa4c147024eb7a8f23ada965ce5f08e23efa95dc67b25ad4ad61049598a54b1bdc397928d857a0f0a941c05b2bb12cd633b92cd25a52a6e54d93c11669497e28190da9e5f2a0c1e68b3a8fcf0fb4a9a87e69bab0a0cb9646518ca21afa0c9cdd5032a064c7c44dd5801a064479741779c1605da619d5891baa30ca7a2d25f1ea603ac7a2525f81ba037c83c4f2180f201fc79045718ae21344b134c918e12324291cc5870a49456e86a8522a10b112c9a84ef18a5a14ac8424b838a5614b485748ad8a523f82454c6f90e5f142c28480328d331d342db456b8baa077c2e642698bc21a0cab841b38e9e173c77885cc81ab0fec58a8b830e9902d6383928c812b025405a85ed0366515434a856a816b02545a782b92546430c350915a812b2d3c04a80bd016a0ce48fe88e109fd02d65a782b90e5e4a8c34c806f0cee515405a8010812b2d3c39792a30d3209a43f9806f057222b4454840501aa0ef41e0835f012a063234cc6a50d32456e0d994548e5f09a45a782b90cee1bd42f683bd2ea206cc202945506360cbc33691fd22b61b52134cb4f057219dc45688a906ae54441de83f704d213fc21180f101aa1fcc2f985ed03665154185872f0cd91fce03784d3254509a65a782b906ae0ef41fb951111521fcc03792a309a64d1c5a782b9012a09a23f9c235169e0ae41ab83bd07a2528433b85e70bda2a5c54c870d0fe619b4340968b0e791fce2f681b328aa198c2b5c649153254140d99455169e0ae433b88ad115219b4b3e92a3152e1bd437685f3077a5d442b58a89162a0fdc3f9872f857219dc27f833f09225cdc00e872e8ad70ddcab9823509fe0cfc19784d124be10120d9ca99169e0ae433b88ad11521aec0d986f50bce4b4c1de9751152e15aca8292390d021a1c33694a107fa55cc11a84ff084603c406a84912e6e00740c65239aa0a2d3c3839671246b55cc18f97488ad71aec0d98b4f057217cc3738a990cee48d434086870cda5284ad1819f0e6a15ac24a5235969e0ae437a83bd07a2179c54b97510bae2a6445692350d820c7c27f82352d1a4c24a508831162a20a454487150c362a6422f8a90a46b0f445a782b90cee22a442a885310664374984936b046a528427f83fd066e0354ad186a70cd906ce5458b4f00de4a8c269868115320ae433b9455115a22a49418a97246a1b0442a8857106621c4984823509fe108c91090f501e203541ff97511c5a0f04a828189036548d65a7806f11520c7c8fe84ff00aa08d4ab99505247248d424994c2816b2d3c54582b92cf21a8434094a1254a0d5c54494d711121d8405a8a8b169e59e435094a10d024a941ab8a8929ae221c438871106be17b45458087169e22a4394887f2a0a124c91a52a5969e59e435094a10d0217b415c83bd24720f4486f9504a5072d3c12a925589fe108c05780f11f5948d65a7923906960f241e2923515124a8c340806f057219dc54981b30782460492a96f315321c5494180212e6e2a4411a84fd232a191c54b5283969e4a069518f6f00dd49561e483c515262a2424094a129ae221440e9255152a433c548525587920f1454984812426161c9e684fb2a0e2a420d9c3c9078a2a4c1af8175076e06cc9ce94a11c1a2a4291cd2350df64a8c03782b90cee4b4c1de975106361cd4202856f0e32436c37c52358df601bc15c8a8f0e3a0d5ca888f1b21b64b4a55dd49f078a2aea397c72f01a2125205dc447226d025619b91fd012a13fc05d80b9092621fca61818b25a509a606080bd017e09a439752338ab6150c520522b89d21b523cfd1152c8a1e7a912c1c5039a3efa908c6770bea0adc33551fd857247da8fcc5392a3d47ce26996748f4302143d051ed817a57da6ead4d31895350e6a18dd48ca3127c32851e187da0ef28eec0252165476614489b5025227aa8eac3cd14f1474e29c89f68f3f00e4070816d00e508f670e823c873f4f4c1f8839f0f3d473e37b85050a0e31149574feb8a5214ac7f548ef851e23ba8e5c25501f5) (q (ReplayFast.packedGroup 6 0x156c5228a3b147e57d48d956b584ae016c1ba4b6d92a22db2b0dc3ff07fa4ac2930d61b221d187e1ff96310c3d2c9e1d586f70a0e14149304411866210445934e2587da55ea3ddc7bb23491446b5a8e250a2108ce13b8232aeef1a148b65771811212ba6e6c18525ed26464c8928f131136be6d784fd1b9908ce15a8232a3f347e46ad85531481502e38f940aaedf0f34578576d879a2ad2a65cc470a963072a5dd4cb079a52ea531ca6313f60f545065645ac8a27aab1dd63b19c55a2e61383c519b933a6674968a8f3f157c3cf562781320e2aaafd6272abd4f460c4857e830f00bc00e94fb27a20ac40c39328aed758c497b556f8e1655bab4ac12714012a1e4338a86abc7578c53f83c7158d578e1e4969496db04ecaf14137826e095c1238b6c826f0dbc1ba813729392db69da949d06e1219e1e48866950f2b3c1e78b6c90cf0f1c543477d86a2443c3be886722491df61a8910f252a0ef21a9c3530ef9180e36e8602aa9f0f34aa757678796267abb2c3cb14e1571eae384acad8b5b141755761a48a107ab43d7612d0e4b9a6b3cd670ba14be697c8b52aec7156c2aa8a56aec3062c2c385031c3e15fc2cf88eeae4b0eac77e56ef9df657b493d4f2f9e5e5c94b774ff1819e0fac7f8575f8cf65d4417582ed0dd61abc470575d878a305abaacc4525b55d3610680caa8c3033ca30434981820d221cec27b07395d2eb3e922f0d4e1252b9ec05500b20702166c3cb05995cb686a851cae4b0d841e58f2eae3f096488757158cfa556ab88c3a52de70cd48c756ed86ae2d2259dd6ed1676032cb77c3cf15395bb61e580cb1e5d5b7612d824900655b264239002ad7f0444b1e53858cfa4e120fad6bf03e207d452956c591c20bb2b5bc58f1bb9545e3908b15112a0e72562c5e12ae1100e39084032a2d29f653e8ac4ad6b0f1428840a38146040253ec3c9078e29f2b57c33909fd5a961e28c28ad2b0f3c5b24b6f87ce2dbab45cd431b655a1eab3813ead0b0e341cc5681a1aa1be2ae6c0bd2b9959fe37f85030df159ee026852288031004994567587ee0fe4994438d869e0e340ac810b06e147aeab391eaac5b04f4b165671ad8e0632ab3d5670a3d59be39985d4acc75cbc2105655804a15e2b29c5b727a9536e2a794da96c75c5429c854714692b1656283cf16c559161e28a12ac874f4c26c9072a9d353a460e563b878a30b2b16c1350065502e2c0940a883b0f9c20e56298b3e15e48d2848d092254c21cec357290e0fec93a839c8d5b13644e346ab8d5a1aac994553387ce0e94a99555faabe2b12b13c3c9079a2fc2587c3cd161d58861e595b28f73083c3dc55f590da437443788470c6657d497d511f86a2447c1d5961b84ae4494a1b9619821a050293ec6bf05f203ac93e560d8cee0ae4b3c95572c19583eb3c960d8d461a94922957d265144c63409130ac0b19dc93353f386a20a6c96981811e054c2e0c2835126164fcc0f592f6a39f25448e755f7827625448e78f82abcb053c2cb875eabc7473c28f4efd841a4e4c77e8ef4abb34d9c44055d18d461a9499448ef91de5712ad6d3ed271d56861ab81e5077d5646a63839ca7b75b1c00c51f58d2a19cc18c91f50de21bb49ed83bea6c73c1c37f858b26c5477633185a123b9562638c83b10fcd55eeb37874caacb20c441e9610aaab1c7c3f3553fa1aa147aa9dc73305e106ce0d9874a9db75bb476d53358a464cd4283850504ba092c0195273817e49caa95c32b066e4ca2a94c0c101a20842a8fc3ed0b16083410482032a3e0694a7c912307821bc43d0874caa3f147c377948eaa3b05f4a754fb38412080c88087a1030a0f0206ac72101a93d461f682e505c250940d383c09d035b74740816b1f653a06b6e8e809e9b54747a884a1093e3d327a8d08f094a3d42a8ecf53213e128c84855178b4e1d3aa8ac74f2a561d329f7d1630ba94fa638c81b3033d46a637986f72351030e06180cf27dd4ace0f195548efb1df41b9514786860fb4a9a841f27d2451c101928725661d328a3c3ed2a6a107c9f482032566523cafe87510dda132c8a39724a91f0fb4a4793c6a3c715cc0668578a3bf54d41a091dea2b7083c99447319dea1cc42d391e2a07f168481f47318b121cc200cc01922b51e8600c87a091530064454472f80321cba3f3c0190fcd06ce00c81b2a39f00648e7487f803221fa77ec0191df91f1e00c87c68613006418444c180321302140c0190501182e00c860a861700641855177803245da002c0190009005600c80148077006401d49c78032271aa88c0192e79542e00c9618a57b006495e54578032515a8efc01923bd541e00c96aea9f70064ad654eb8032598a1fac01907e9203600c880ca567006495954d98032594aa69c0192b214d3600c934ca99b0064b0d54c3803258b2922c0192489527e00c95d0a93b0064b06531780324c5aa40c0192bc9311600c8c44a8f30064a6153d1803254fa8f5c01923d54d9600c93d0a68f00649b2532d80324cb2958c019268d49fe00c927e867f006419f4fb180323ec2929c01925613f0e00c8fc2a483006492052438032490a8f1c01923c50cce00c83328067006401950d5803243527d1c695057251e2131c69525460ae437a86ed24a60f0c131874a9f3b3e747d185311ee151e69e0874aa6a70614a434f03a40e4a8a398c01926a5) (ReplayFast.packedGroup 6 0x1ee499684b11bcd09fe43283532d6a57bc148826d2d8e4b9459392152986190499c8283052609fcbc9841b06aa1cb437883710a36484c5a087b9248a12c48a8848b0786197c6f3ce0f09b643e46f38ecb1d4a39e47628ecd1cca3ac47634de79bce05ac23b8fe09bcf11dc703905d213640847f082f701c614ac9ba4b4189d6383a50ecb4114ae137c50e4353a21e379c148870104b2095c123864b1d2638a4593802f06a605241b584eb0c563b62785c6610785379e88782910c82095c12382931d264354bc981492232379a5a5d10b0f9f4d7c90c426da21e0a4413685870e022d2c3e78e9304ae091cb848b271c523c2c324863f24363e0c784836b21ae1d1c3924fe9af323a92785c2911d262c9c0a4826c94f33fbc98c8a788f9f2d2c1f3970889cb1f3c2724b4b852209b4b4782590b0e2d2a735ca43149a165c53643978c960a0c1cb426d84da443a53cd4671cd509b6243864914f209b412c864a94f329e4785426d84da0a42714d49d25292d0626e84e31445121ea848e2886a74c1429042918756443c1a983ab0522598a1a9c3ab1fd21c04bc883530ce64aa4b84910f03ba096412b91572f3e1b5431f935f1db10d4ebc883ab1fd25e74243925906a62d04bcd80af0c95121e1d5825904ae5e7c2434ea982d63f2a243cfe907565e7412b8251090e3aa476c4487a216119c234935f090e00bc069867102824eaa754c3ab2f3a40144a04ea79d5211bc753579f88b24e7e017939eaf3b190479d579187565e42bcdc64104f93ac630c8eb0af33417423a9060802300443354edda216189c90c42af9dba0abc7725797af2a43d400885f322195e56335866d010e481abc9c3ad08415c7e8bf8374ae33114c76c5157a1e2455a845c2dd07853f9e8458fe706fa418ab42c02f00420502b0bc0bf019e084a1f7c4631db10e5e1a78723072e0fbc1a787232d0918ae3158437221a1e0a6f3cde72ad711a476c531988f64c6213ec27d083550d67768ee90c9e3acaa0fc4cb0b9d3c2e7f4826d07563c2a9bcc04f21fa04f41ba52d78d0a2092785ce290b0e4b5cb47971f0cfd0dbe785836f283e3b22714ce290aae14f45214e2994b215146ca4e0f9c52383a780c21f00825c62136c3ad10ca1cb487d8f0084d709b41355295ac5a0dc28ffd23126be067a8f5d1c92d961d3a88fc70f2ad53f966f481f316493b0e26e8d4a9bcf4de48ff842084d7364c6f3859704d509b6b0b826d04d50dbea1a846d1d85086e1b7837100b2086a780c6ef0de23f941b8968f048e0a4c210841b1e02077410980bf252a0f0c245858323d642ca13fc71d069e49641d6827f07de0a0cb424b4196820dd27f4d68f223d3f961d6872d0dde21942c3814925ae183cb47867e9fab3fa47f286bd1fa95e46149910eaaef55dc394578f8ad633e2a85c55b0a8628ea4f8c50313e210b42bf5323a646182ca8548518b022142bc6c833102217f436e8514a8e716140c296aca2eb51cc8ba578b846a17fab0fc08501020bba560cbed079a2b02affc67b010a0204aff82ecaac319f4abf42a9a51e4c04813830105514cf62c492dea3a71a149d35169890612b2694c5db0bfa34a43ad4a1187865d4425349f58aea07948b449f18a06587c70f49bf937e28bc4df855b142227c41e489b293e32db48bc49bf8ab626fc4f891d313e927c64df855b13e24cf41e489a2a67b156c4df89f116da4cf24dfd561295655841d089bf0ab655845b69789878e0f144dd49bfaac2156c4df83cb13b22db44d25561940e156cab0977b87925cda4d6c5551359286e2a18a1aae6f150c4d5571587920f144d0553d879254f2ab0c7272ac23cec5b6c58b16d9558639383b3140e156cab097152e4b153c4ee5715878a281aab0c70b0dfe55841e297252e2a2792b92c72910de20745e6843f2aba0524979920513be14144f0849b13b64e3c241852b1fc555861e2956113c547661e28c14954704e409992bc94e329c45514b7589c62dd2144d1d9051228c2b71c4e3022d473e1e389ba8167057498d9205017a076c0594a7187920f1c5384fb7a39e3eda4cfc3c9078e267ab5fcbeb079a2afaafbd0d5056a506a260c29725b500f69df84c101f61bd401e55a18cfa49a2a88c3cd13d14fce393864a886b119c21a851c830f009c0c353a587f25682952ce9327e51ebe9d287aea3074e949524e178e12460a06cc0d91c2d53ee28c96bea2d703f48b54f7b805e3dea790c07b1e414eae11396e280830bdc020420181c208025acc3d116b13f160678fc4a47f039cbbd41fd81ce07f2004c1d1001145ee33b973689834eac260514daa6a5442892d53529f53fc6389917a9683016c91f4355a40a0d540ad4a79968229e47f8972501953fc653c8b41223e0eaca1b8351221e44947f884a70b0618fc1a8914d16952d06b478a78934b26941e789be95472a8c1e78b4094f329e4a8455f590de20cc9f58cb694f357d4a5595f707430e84503c55b140d0e861e383c9133e0e662a38a78871b1c8c13d83a111e60e641fc838caf0f1bbc8d44a3f8ab6150c51f55f5976e094496d83511d2618ec38093bf027a182c11996812bea5e1633d9268abeb0b0cafa9232af070f2456c5781888e3482602d75118095dfe02d845aaef311242238a18ad031c7cb404a078a86281ab40c60b2d010db6123825706da54faafacc910a86))) (q (ReplayFast.packedGroup 6 0x2df2494c9bf26b9219e13680c304ee0b8c4df886704da0ebcacf94fe90cf09b417189bf01860ebc56683cf04da0b8c4df80c3075e344c3328d0d0bc23464342892b125231d41a88b6b1b560cac44282a52d91199631d82768c6f1c0428d873485c709b406183af06d20b8c9ac82e304ee09b431b866514d6219cacf85531afd219e1e48b228ccb09b413b866504b24b6c2f383511a8a0b8c31d8ca90e5218dc43690dd06d20f1c02d8b5329ae0f243408a83243204c4a6146378ab6284a171c2770cca096496d826d0bce0d446a283690c76030c1d78867269e0b8c1e3826d01860ebc13b863b0cca0da412c92db0bce0d446a2886705c618dc5e28b5512b222243b093a716f918de343935c85c709b406183af04ee18ec332825906d24b6c2f383511a8a219c33a8d0d16d61a1c5a18d7d2b3e33cc66a863719860b8c40a4b43879e2b32433c05b19521ca443a8761168638a443394c324321a04aea93a716fd219e09888669c53156c50b4b4399521ca443690dd10ea1d8471b8e292baa535c9d38b429c6f016c1a897391c52437c1e883bf021a00cc22794989c53016c34086872432530c09895e28657094496d835104da30141e180bf06560ba40d5926a8f7b1ef43604dab9692505ca53884707ba0f6c42a9693022d35f61a881852ed6460a622d2db04ae091c1a88e9304da3114a69818127424bdc04f801286d30d44136825105720da427f4d4590f60af41398c0497734c6c97b8ba583ce0efa448c5f10465199e4df8ba48c6318c40b981691ccd18c6744816b1f7518ae21d932884ef030c1d782770c95188639290d686d30cac602427781860a841b4827701860a5c96d813b08a510f60618375875e3cea1b4c27701860ebc7db8f3a84ff36c46a28a6c84ef030c14b92db04da030c1d7843d053a0a5c1458f3b027a4efc2c383691d26182c13f921510f609da13fc5e3027a4efc749860b0b0e1c0413f83750c56188437c843f0e0618c444884db2d9a38ec779858d0cce15146d68bb91b6135160a78cb2977344a43428f3094fb0f2458f463189fe16d631885b4912329f444885451b5a36c43428daa9123299c534868514d919862ad8e288bc7281c2ad977a86db3a4cb16975484ef030c749836d25b60d449df826d0e020dd413b851d25e61bbc71d80d12c9646a221ec0c3075e121a1f7c1db1dfd04de2fa813686eb04f4b9643418682429c23b8ece868311f42378ed0826f481c2f180852f29030e1f78d450186162438092f128ea2ee48d840c39afa0d4488783ef1a8a096497f80c32746192a061c351286e0fbc71b826d1a8a4ea474981370b1216e46a98375068222449d08243018613bcb29437587de50dc098910f04ae3a4c90381371afa0d441368d4527520964a1c858907a20ef41ba95af0cc210f491890050ba110f622994b3087939969658fbc86eb443c12c8d7d0c950d061ba8341260e359a6f3c3c7171922460c783bf035622426bec3ef28725e72448cec1206e3f744488f4a9aa706142c28509092615fa6a2c3ef287228a2121c0d329f908fe2758ed8800f08fc00382428ccb0964057465b817e030435b45e38bc6481c332865b018a354a53eca7d08e62a1e23f8ee694fb3bb423b90c0934b124c21e499f9afa1a146c0484187922c92222c8411aea11142248d449083111c2248d248efb29a453296e514c107ce1e88a7d150e2104b4695e283e307cc0f88cfc8c6315142ad918487df0fbc14c910e87df0fbc1368351221e50dc97f824704ae1df432486310282043497b83bf017a0344b1881dd261d18c639686ef06a250dc71b8e930b0e58b428e842b133e18c23becf3b06a24bfc1f7826d0e02161c4d292f10efa1dac8d849a586a24bfc4d28de71c53453c1e797368ccf299c5348a6113fe199c53649a5a21e095c749824721aa50dcb16835104da0fbc2c3851d085638dc4cfc12d2a521f9470743ef9d2659641f7899f06a249824cfc26d07de08541a894370efa38dc05f9379025a18c22dac9b7079228521a4c0d306910fbe887825704b2091c2da979f04da4e7ca4e803306e2043497b80bd01a22f1c02783ee8c63267c4d245b58b6a19248878257048e38a42f990d50e020d4437c863f0e4916d6887824704ae38a42f9802f21aa09b438083510df216d41ba80bd2b9a38ec2c1942a8b6b00bc86a8e650b06124c9e8942b0b6a18c426a8e0e9ccb00bc71d80d123da121c38d84691c1d38ee0c692f69c6f4c6c8e083be9c0f1a9c3a84dc5a32637126f3c9b7079e274a6a9c5f32f2a443435b4d33ab3a15ea593c44b146529e62c78d3286eb013c87e804d06e921962ea96df0b9d18a626584ee88e338dc23b8e3a86e70dcc53c43ad9f8e15442ad8aea875711f471b437386e63a2c0b083aa872b50146a9437382c60dcc1ca43aba87639621cbd759268a3e7a1cacf8508e23e1a1b9c16d02ce3dc42388f7286835cbcb8f40c383d6030a136c26d06820eb43968efd0de20dc409d8a28868309b41d58efd090d0a462c5845284db0eac136427f8dee1414b16837284db0a441369379068203d4210426d852209b413f867324d219242434355a4ea0e5213fc27f221d0d4e31482a284ff50dc1a996b5052209b413f8259072e3a4c1238e29085610b4593864b06aa0a4c14181c30e020dac310867108360ee421081dd1682) (q (ReplayFast.packedGroup 6 0x519404282b501322ca407d86f30dea17a495e94d303020f442fb811d02960e0c1a695b2965319f4a3280891c9e0a9431d870b0e5221bc3f4843f2ca202d459484ad095e120c2708db4965334ec2a58d1e9507295432290d894fb0eb49fb872e939329f4397ca55075a032c52a83ad2e7202bc39789c9150612745948451089e0af4a664b298e4e1cbc52a803d2b660f14ae7472fae7219d41d686fd13921cd439783ed0412080c0d482c3233127265418727007a0eb43228a55015e179cb9c86750c760e540698011057a2ca4b1089c896531144227949e959b0604aed4a83875a19d4abf4a5594aa0eb453589bf14ea0eb453589bf1dea3bec2658a8321491c96392949895070eb42c4803d14d62a0c4df4a9587965312541c185192a27c49794a558cfa295253ed561075929d6106872e94e30a74a124a6b8cea2956b2483ac945f19d4b2449bb8cf20eb24dcc58b01f62a8ca3d49ad88be30424d2cb31079e2a4a4d0c3cd2ec903de07b82f091230fb48fa47bf841e0c2a333c4df181d0eb63df864523f200f433386611c9e18ec3df82b9054a1c9c51780b511220f341d648918a9e30623dfc6610c8a5684bb186670cc218ec72795a1054a00f44d08891079a1efa448c9e9016a22424d0c6670cc20ae4727486790ce2a5242cc9290aa6553c42c492992520f34bb3492993760f3c4d048918aaa310a433c3cf079a2cca420ca7515191f1e1e796b08f7f156c4d647438dfa4bf2397c3ed2daa5382392c3c529b5199e4df80af0cce1a9e8bd8057084501ae37e947c8083087c020806a8ccf00f45a745b5ab220efa2acc09729a113063648ed8826b04d4a9c43f3ae720b0a1d3ca4d090628921c6c4cd09961d4218ec62125b50aee1fe82bb06390dd6ab2939686532ca419490da869f0ae41ba8fa2868b330c689848319e50cbe2b395c285871aa4353932884b3176c40f8821100621149cb965b0cad091e341821b8906459a0f9c67322c107c61f9965c828319ec05f832f06265b1209ec5872c6d04d6a0485590a7e271201ec03d06a20e3401e864103e604d409d8f3a826b3cec0f88701007a3a4c1a8814103e604f409a9681048e224416141f3898250da061c345245500f601e81f306a2443ca1b813104b20d3c10d80c2869f096401e90fa84b307cc1a8803d25fe50e41368de72bb9095eb2f86b284371c74141962483e700f41a892ff03e209b412b803d221e0d4497f821b0e4a030c12c823503e209b42da871d03e60e9a12bc6490b69086e12b803d0e4a030c887821b069d095e01e910f04ae091ca1b835103e24bfc33382c28e4b00f487d834e8ccf0d447498701026a435490386f9151e1c640a0434f807a0d4497f866684371c741a7821b190d18de269874a86570cac019449dae9610b491743af9e3a3df400643758dda430a01ec4c106ea00f414b829d075e4aec33d81b705e10ebe1d7864b098200f41ba829d0bee4e1201ec37509820a8414e8297007a18dc33d849d05e118de1d7864b007a0dd426082a1053a4e1424ec49d0e4900f61ba84c105420a7414b813d007a4aec33d851b05e2027424e872e807b13041ba8297075e192c33e863700791cbe060956a8e4b5a14b3084cf88ce3b621bac375098204ec267466783e20b0a267c1f1075e0b0e13685b484a319ac33685f3092907c613681f1058626fc12884cf06a24b6c96981ab0845123e24786a70cd1133e0f8826d058626fc12884cf0c4345ec02984228bef06dc96f44cfa66e07c221ec7432d5219a21d0c4952db2381a1aac355077d0da6185866a86571cbc4d242e38066124c3e3427799ce14e466b41f58bb218720f8c1f104da2db41d041f184da52aa0a0c2770c8a030c1d7832b028209dc38086af06a24c7cac141418656094496d82770cf60ce4178805306d20b8c0a0809d2bce48aa0a0c32b04a24b6c13b867b06720bc4029808904da0da44df80c3075e2dfc171835117723a4c10a8141277e58b404e849d1cb602f49d08e3b1082199c0f890b30b1a3cc40fa8a651a1a329c6fe83d50c6107d60fa8de91a9e137426741f5a2de1a24b36888483e308544df8481085a0db44dc8a5503e207d42058b7682830cac12892db04ee19ec19c82f100a62dfc1b482e301860ebc3809685028217dc39295aa86570cac171835101860ebc380843d02763edc3108c448657030c1d7826d04ee1efc1954841a5de48c485947bf8ce6121c332d2691e7507c650a81f115990db6745904308f64b82195c9bf0b690ca606782bf2ea10b8e31f82778cca030c1d7826d05c626fc13b8d171c0632bc6ff823d1bf2535c2f08885108e4d5c3df832a84ef09dc1b6959f04da0b8c4df80c3075e0ca4a4b8d8086530b8c13680c3075e0db4332827704b20ca474992db02624af443383510e0229c44208b7f0c424ed2420c26d01860ebc17188670cca26fc11e8929108209b44df83af14d529c64df823d01f64d6c535884187aa2e2a1b6c86704da0b8c4df80c3075e2104433827704b24b6c1a8826d05c626fc06183af0cca08f4541805b14fa113c9df836d16fe29c45a14b7f856a0caa53ec9bf2c320efc1e183d1054a2d0ca0b8885108e551453e4b43937e0f2458d4a8385c609b44df80c3075e199411e886704ee096421e803d26b629c653583d514e129ae3869417104a22243b095d509be) (ReplayFast.packedGroup 6 0x448456f412180aa0f8c54589a100aa0f8c4af8a890e160d3418482350ec60e142f690e50e520f342ee85df10de21d4459884115b60e4cb95876115464a8ca03804715a21a0456f812121be50c48dc86bf0eae075c1ed84b701d61dea545ca890e160c2411a90e5079a176c56c4a89879a2a924d0c63f12bf01541f18309046a55cc3e3c3cd15ad01561f187c718062f4c3858a8d061208d4394886f10da20cc40e83cf21ba4e5c59589e90cee257c2f690e50dba0c4415c806f280e59e46058481181e1a049de87e3237230041e8831f092647f402a914c8f8f0f8c5e9870b061208d487285db13d21f1c5fe855313b51f1e5468aa30f8d257e1f18309046a55cc60343e387c60f144af4095879202521f1c3e3079a257e1848235296a2a621f1cb2f061208d41f189bf159e55cc5639407169d0f8e184823515122cbc4af8a8b15420c2411a8ab9155a55cc55889a10e3e0fb4a0387e10e9a2acc55a868107c64e5a545c309046a2a2c550c70b15332bc43944a8b846a2aa43848a8b26aa2aca545caa31341257e184823512be2a2c385872921ca21bc2ed89d515cd257e184823512be2a2c385957315321ca443789d51bfe2b9254cd08515d92a2e553853915512a265978aa115162a243858309046a2a649aa89e895330c2411a95731bfe2a62597c309046a46cc578c86f10662af62238604936b12049de487b86ba21ea184c03d06120f141e4854315210c2618485432d7d100e2cb975a8803100c39082c30e96500c2d284008a2b112c28a495faa862af2494d135177242ea42cc5db0d871a14b534309861254222a3c5d912bd0e661d2827b0d86569c8de4309873236d4a99830887332dbc184c11d06120e641e689af0a8e2bc21ccc03d13ca151c6134309936a35f41cc83351c0e21644da839915460f342c38c910e5221bc436883306110e6601e83cb079a0e6449449b59ace35f442c89b5165e0cd45518e07007a52d44f48bcd0bb61ca443690dd10ea1d8443788471686151c63f89ef1ac242a25a1cc310ca22ffa597c03d1252151c571cb2f079e2a424dac03d296a3cbc605872915462d0c4374859807a35f408e89b51bce21646fb83cd15c626bc29d8af09bef305c2a989e490b300f442c82c1066a38a470383cd1bee1c14a814df7879a1ca44378875108e1d846fb8ae715a25a845764e29807a101c4f48d411c0f1e940f883ed0e5d35062ed803d26d22ba439490e50d0a57844378875108e1d8480186bf044235026f3c03d2d322162574c9ef0aa630824dac03d1ace379c1e68ae90aa626d26ffc3ed28a919e61e586789bcf30742a989ea86130c246f393969bef154c4ea89a69bcf0d8c6944db5823a4fca6bec11d0e4e192c6b3c63f1acd1cbea9a872f083d359e6be8d669b574e6c33d8c092456139c1fa87510b9252b26bec7270ccb19ec3324d67807a04742ad854313be271451d95751479351628f95672da214724f8c587289121ee2fa887a8be3160c4f842338be208ca247c5f3091d34ee26c8fb291df13444774cf38dfe5a02654c0bd2ebd3256749930a8b3707442cd423386ba08ca398d3930e6129ee2c18edb25cd26964d283cb079a29ea643d3d7287e37da63fc5030b065a1a62ec5810b99311615c811910152ee61f682b1295a5c1c7d8869d071a30225c7c5db2ae12e2e33b84ff084651dc040809916da49143f986f5240e0604969462ba7261624b14862a93ab20cc4ea4af587724e1a551c6ff15450c264d9854715e904c6017813106112dfe36e856296db0ae469c83c12cd2134ca8e4b578cee0ae495197512ba200425a1c83327d627a2328c6850ca12a8e33b92fc94ab301c2258c188d1f4ee4820868f2df202847428a5493ab112c8ba467993aa154c5c745e988961812227c02d03190cce1999760823b18ec08e441da2361e8208ec11d089e10742f4858b25be032a2f4c44f0bd21076788811d883a2d0c33c8aa302392d4eb3391bd0b9d1076227858925be04745a1841d007a3d54394835725d621b486e886f108e2ce45a485108cf319e422744918b3e12448594b51a83e17525a1c6752c92113a594d3a7226e2a0e3409676889f2a0c08e844f0c8a2a8e3908357093b0feca0194132af5113e08e8a830e422ca437e9739015e179c228844f29021be4b3f90d5057a1272541ca83083a2d0a541c03d023a2a0c20e8aa2968700f4a504b318a86156c5224b29807a10745944aa3954646ca594c54f27992a8e437886d108e437445794a12dda52ea541d255007a10745a74a7d8de62a8cb7546299df618a477a4a6b8aaa31724e4c3a507ce4a2a44ac20d0b124f22314c0ff0c5110764e4833508390d561ab83e7262222541aa441d9392107408e83e7262252fca6e8895005a0e94a7b81e12a6d29562c38d669437234c97949c9823a0f9c8d7441d883a54223a1c55b1435107633a874308391cbe103915a883b19d437e80af023a0e948938735297e10741039646875b53843f381a922e104761d6811d26561cba2f4c67524cd047608e85e918fd26ee15280b48bd30eb437e858925da0eb42f489bf14ea17a44dd83ad137e083408e803d25f217dc1e589e92d122f922fbcb512d122d5a2f4c11d14d631fa0a5c3cb16a504761d6872f0cfa499c541870b075a29543978a7d137e2724394886d0fb619f401e87271c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x226401092010b9a1ccc17885cd0b1231fa599c3c5007a27a2139c775079649e2116c273045a3012190cbef188e0c845994f85803e5b6a3dad24101021ed27c0c55d0b593df66a48d4b294e353a7b9c13921a9340e2b685ac98ff31fc6814f71877206f27aac1eb26593d2e27e859724c53cc69fb92549e471c441c095b522853c76abd8f0da7ee31125dec255023902d64df8bbd01693c2eb7f847f08e63a621c3c38707653b2e17b8e2a8c3f187cb25410d838206f408696bc9533391c54c4e79800a26fa6e2cd350b2e34aa6cfcec71d96157c73c4ce99b8a33a46cf462b87da18ac6224eff879a2ada56ccad9294d3bce96986f500dd3bc62ed90e12a92207a767c447274e4ebc3024ecd8dd60f0a6e2cce91b8939367788fd90a523f5a724c1dd03be4e7235bd5a90cb651c435b416f9e1a39240b2816f1cbd39267868e491c99373652d89f907aa282a6becdcd0b6d2e0e7f58b828f071e0cbba8d7c9d8714b47374ec182e211fc0b58f769ccf4ff4a984acbab522b2a728ce5102e205947334eb1ac720efa24ad3fd09293a4e2a8854517013a2ea9487e49d1302fc92540fba5ba097c37a80fa9387270c29b89c49c7745ac2e581b28f8b11a423380c10f8938dea518f8e9c5334742434bb58e660a7c14c82f096f748c49af874a96eb2dd426e84df17692dd65ba8b7a9c0f133435b435b86b644b21aacde70c8e3cec1d28de71c0e161c96f83549c0f191c2434d338b0a34ca6fbd71313a52c363778b0c95df0f34577477f89b21dfa6f3d14507ce0e94a9995690c952a2654493e69bbf0a2453986870d2136d687e809b2cf535f626a85d084af095c0cf41938326402c0c98f231f0123167d882f0855f0abc4624aef8b222bba157c2af08ea11ec85a4d698de650cc86a4d67851e50326a0c2a52a8921f6386887c9a530a643094d1d8e3a1cb2686c5e123ad0d5637e87350cea0d5267fc5e70021328e910979698ff3f34aa34c0b826607021fcc23b276d0da61ab83390cf647f495092d30572025c1fc859506d12ee61ab92a1155a4b4c1fb859516ae0cdc8e145958be60604903887f0132108a242d3090d0e5a34242883110660c0c86e8855294e1afc360859522a92db61e689b6950b2a1409189d296874ff424d4b2f8b1604e494196ea946b291429b8a34961b1bcc37b961495d311245fe432b9d0a04e409992070655236646c851490b7216ca1f4ae789fa498a572c4df2c152b6e1ab92a0893b0d5c556849c958f2b1cb714ad9a32e50fa56ad70f1a192b3e68b83c518c12b1eae98ff09573353c2258d8094ef1c8453b4ab3a18e3b0c6f24aad86ae0fec9504aa789c62f6a550c05904c92a661ab9322951b526c4f44a8baf2a19bc269803a951329cc144968d0d212a0e224844719691ae606780d10d7129de1fd88f294eb021453b4a5584ea58924afc1810785001601e8004912b118c87484d52349203e86a94148c6f0a0431b46ad87da328c16493c70d5a1d3233cc4d509ae1d420eac29703a918ae5b691fc8be3555c9224005800a17c402a83350c56499c33b94250356547a315c05514ea3c422f8c5f100aa001453a8727079604d22f8c055000a29d4ab645dd858659a20e1c335134100160e18a6b0aaa00120d5c1850a0605fe2f8940e800b01540bf858b236621bc419886d0e0a18ac4af81c3035655b40028d290cf2203a002d1b310da4374437883300aa0014a7741ab8b16437464d8c47069a00146948dde800b0cd4b17867717160ae42a9858b066a2e2c15c91fd254234e4129824507820d7c00281ab003105fe315895f038605fc2aa91b310de01542ee88950a9e347244ad1b310da4374437883313aa252433c8d6b0cee2e2c15c82352aae4c242ff87e31ad20f44b3c957d2ba119e68d988750ec221bc42387052d41177669e89d51ad9154e11a83d10fc617fa0bfd1b310da4374437881d10661c1431583350582257c0e18055080e532cad88d4113d22e2c15c86772c5e08d4aab9351261217fc52a85d70dba1f8cb3c85dd07a257442a9817f078118ae0e18555288a56022a9c9e10aa6304a0e1c05503860cd433c8a891df601548d683e90c560fac8e8462b8b12061495a862a8eab4d341e1467980aa070c19a91ad07a22a242c6888116c518a68dd87550375070e4af85f9038619fc02a926712be015477a86290b1a01548d6948b0cf1070e02a895f0c5201549c991ad07d62a0c93381c3018222542db8a899dea015244ad2e7030a354c9c4813928f23c2a0e1c055235a0fa41f5939312be1c9c922889507723bec2669177038619c2541c3d100aa576433c462b8a0618aa33cc67915d1257e02a895f228e01541a1895f13430834a12495f92be01549b18055068646b49c983eb07d23bd49bd8efa92bf3c4402a85f912be57fc5b1833d235a0f4433d90df0d02302491584e72489257e4af805501962d8c02a8343235a0f44aec495f80aa1c9c1a18b632b0646b489886732ab61b9c8d6866b24560ee444a484187a25a323e3c35f10fd1efe15c8c048ec70f345534697879a2ae22efc6812cf11776a278a8327790f8e67f83c91619015601e80548727081c3df438586a20ae496992812ea200bc0c64121a73630240ea943d0d2e083c01d4055824201541f18309046a2684ab987c7079a210456d8ad515160f34b3c94070d02) (ReplayFast.packedGroup 6 0x2c3656a847320b92b5602d803715aa43f47524ad588fe495c8304465a0c2132423244f1913213c482d48999132495c544c5dd14cb43b4752498f81b23fa244cc03710d2026c752486988fe4182416d10b1fd11dde876905a8ecb419417d905689e310fc0278589006e389c4358ea508f641849d984c928c5131635d86d30d92415c83282fb23110dae26c932882db0dac818416188fa3a92027ca29009e418401b847908fe416c75285190a3636d2027c037009e487c98393b2822b11bc82e404f8a360452004c04f205e00240b08ea480e31924275400980124184027902f006e4c1c87e8f8b003a05940384163a1fa00740ac41159c4e486c275410380ea3a92004c009022a040a004c0750011045600480751d4a045423d905a822b0024027902f1c4e06c47c581631f96076c08a815d161a444499c40d9806e026a004c0091f96013c8178ea902ca3a948bf8f8a80130364004810389b63fa206cc04f205e076c0ae92752cce00dc1aa91068013013c81796671f163ccc93a9011032a076c0ac810301b2416c913910b20c6002482f41619d5205c4b338f8a81b33ccc06f8037094a11b423d905d1d4a0a6487e829f208e008482b82d1259e22643bb90650eba0becbbe4071a4ee3f2a027c03700e23a940278fcb02c20362027d275009d03664358f8a809f01c4752803701b25ae47c58037202206440278075208e3ccc14f9057219249bc82c40d980e23a9401b886a80e305b403881ed10d213145d2807103da0362262c07103da49d4434416d80e207b40b68f8b10d20d5c9024115822a49da261c55d280900de01b9061018211e4239905b242e4172163d01124ea3f2a01bc03720ca03e475281c788fa11dc82d806920b9024682d922720b900de07c882d27660b1c831882d20b603fc82b82fb01f23a9403080f31e6600dc07e902f038e442c82f84bf094621cc808809124990b1e41680ff20ae0bec07c8ea501e63ccc01b807901fa40bc06b84c503964ecc8be81c781f203f406080bd246e21a206cc86902da13c2048c7670ee21d94416905b01fe415c17d80f91d4a01840798f33006e01e407e902f01ae130c91f877920b2071c7e580910946417cb41818f01b22362048c091058e23661dc90548987130c25f905d27f2417a416c0f91d4a1a6692b85dd88ee4172278d2291f150cb60c28b34852b392410c41e9a65a1e8434c4187a4425b1209dc48100de165477941318b1604ec99a411985360d440c09593211604c2008cd1b06c22b5401e8c5915122f140088f071aed004601e8c5900222a22069c18726520634b2b40cd8cee0ae4b348d3902320334269865b21ea5b12008c82d1bf22f141aa8011017e034c158832d078246b40c28d4909e2376c6e384e103d206940d38a65263647dc1748df50932106c2418ff9052a3ea40b18ee883d320b45e28011065a107a008c82d1bf22f1400880d102fa0efc46c83c10de2376c8f682b909c61acc3a68bc5105a05f41e082b906aa434446c8ddb077e1bdc6538dfd047a41bc858837d1ffe07a496490c50b22371a008c82d178a17744c78df50cee4a8415c86f50021263e2ee8e1d131e37f44168df91bb64a9c6e3904d030a1bdc699498f905a44ac5e245dd9c3a20b41aa8ca7007a31641a68bc5131e271c06085dd1bea55ec3788703250e47846e38da5054a13f4a3585db1bd64cac6bb4e1d905a2f142408d39288237d46e384831a912c6e38885912a4520b66fc8bc506aa329c1e883e907da37f4388882d1bd61bf433e8e2f1bea387497d88890ec23de458d955b2952376a7bcc03d079a3162717c67d057233fa416c3ed07d22f144c7882d0cee0ae400886f50786165401e8a8918b120b66fc83ed1bfa0d54653871107a200f462c834d1bea38742ed92fb110a211c430930109ee3524240803d18b20f342418b1b2796371a3ded2fb11121d84a23882d0f7a4b5a171c18b05c52f165e283cb1a3537167d890ba9a3700f462c4a89879a2c6a46cd1ad041a16242ce81bd01e244ac04f48158f7e4a8418d92a48e4b1c3c3428e2e8d2743acb90921508a65b1c9fd92e68c4b174c3928d1d102a445c34984550e4a1cb4312865b102a0a642e9917f0b9a162472d873301ca00f42c08f0911b2026c323829f05e22d3c20d83d12e62554c7a68a8927ce37147bc4a8995123de47ce85970892346a544ca8914de14dc11d8bfc91b31cb431286f10b12196c72d90fd0136007435883bf2e623d3456983cd17fd205639280e51c1d1c9607282a10c8e3c24b8c46939e1217342e980e50b124e7487d91a30c8e5c62260c7150e1a32ca22ac03d005717342c4869306123c24015860f08a500ae78485d30d2600ac10787248057174c2e685890d260c2414c8f09005613042a784d70d9600ec14b841b279900ae00d802b08aa226426046938c921a4c7848fa30bf211147c382350b9a16042c48b092bbe54bcb2083cd16091a4e7d18f87046a17342c08f09187a303460f8fb309f6145446c881513d220dc34991c518b13e8e7c385cd0b123e8c6288a9f079e095459e4fb39e1217342c48b089f4717342c48f092a5e3e7e1e68551136d2c4e1e68b129f0f19143658f090b9a16247c38649088a114c7cf84c11132466c5848fa09f3f0a848484f879e121924222845308e63e1c76c82a121193e1e2e685890ba6)) (q (ReplayFast.packedGroup 6 0x1143c38771001640bc004818f034e04ac7998237012502a620383e080bf036482f905d1f9600e421384bb00c2013c7c5810500ce01fc004805f02a658ac831901120b20a648238045015212243fe875904422362054c0370106490406c80a881b7013c7c5810501b2417c21384bb001200dc3f887f50ff6444c244805f02a658ac831901120b2020c92080a987724ec2030c5dd1d4900e606c905f00724184030905b09463ccc9d9800b205e012c884406180c24172034c5c91f4d0186005902f08ee018201cc0d920be127c01c905a80c3482c752403989b6263a005c03902ae3ccc00580610205002e005803920c216fc07480d920be12f40e5807f009e3e2c0048069033a4592034c0a920b60384034906505f6036c82b40e18072045206dc03902ae3ccc054905b00ae0c040bc40a98072055c799906108f6040a048c19722c500e606c905f0072416c005804f1f1600dc23e8ea501524044041809103c211bc82e84c926523a2401c905b01b2417c0278f8b001602a4808847d1d4a02440f0811308de417426480371c4e591ca3140a9820e06442af87a91c16445201cc0391f96013c7c5800b01ce59943c887a701b6002407080a903f616e401b82731e6657b427584ed067213343b240e1801600e47e580e7009e3e2c08280d920be12f40e5807f001245cc0708a6481cf14c4416403981b2417c00584bd039601fc0278f8b001243b4752803901c2039c80881e122fa020c01b82f32652133483283070602236482c40e79d4a013c7c580d920be1e7c00540db809e3e2c0c7819b1fa63cca005c0d920be002c25d905d097e03948324091809e3e2c28980d920be00247e5810500ea06d4799400ba0c602440059065038e3a943bb800b20ca11bc072905c8017002c82d906301b613c475240db828e3ccc0278f8b0336036c005905b01ce416418381c920c6036482f807f0012489c82e80670ef645943b885b905321e6c93c41478016416c0739059060e418c01b8e27244e4174033814720c2132caf6819721de13b20a3c1c901b2417c03f8009006e03a42e0817722c9002e07380d920be013c7c580090a2611f475281a10016019c82e81b51e6610fc23c814720c106d625188a08343036482f807f01ce41640e4830708fa3a9421f804f1f1611e4237906120ba051c79980db0946225c3bd4147a0b2418c0f6804f0b8a0a7c2929057083248c420686412bb9039e073905b02c2013c7c580e720b6144c83180d920be002401b814720ca3cd49208f330106128c45081072021051e0278f8b01ce416c023906303d600dc0d084cb265a41540f680d920be0c040a392430106020480881b90f563ccc44684a310e5051e06c905f20aa193c0278f8b006e389c82b8299208e08843e08f3309da051c27740e7a0c606840da8ea503d600dc265932d20aa0a6414f904720ae039cbb4906481cf039c06c905f006e462c35d84ee836b1a640d0d0630123418423c8473012104560ab81151fd105e69b6905482ef063c7d64157809e3e2c0cd8042828f396c3579634822b3ccc01b804b21f9036602781a11e66051c02580d9022a0b1c82d411583f2063c08a901102ae418c0e8804f1f16041c00481772419036682e8147009e11bc82d842901b1055e0d08f330462416c0ab963502c1055e118905b03423ccc0ab804b02c1055e118905b0ae213440278f8b022a404408381a11e66002401b8e27013a063c90687850f2e0acc81781b5055612647bd96ad0aba05e40e681cf1f9641641c881568567013c7c581152022041c004920d0f120c3a155ce27258108c60d08f33006e389c11894932582234a08ac11501b3036483041f983423ccc2408e5b064d04560d08f33006e389c26384650ade04540c7809d208200849608496822b11942bb8e27006e068479982d7022a587472d8fd31d4a11f482d411588ca15bc02792e7006e068479984c71f1645dc08a809d20823f4c470802120b60c2424b85130a9a2baa08ac4651c4e00dc0d08f3305ae418c26380870902069c0c1902f0396045424b83270c9a0bcc025963500660b04159821d24224154155958503f10456216843302291196263940521e6045608a905a85af021c2ba81e505ae565401085f3013e19dc95190ef0586469a0d0c1472216013c08a905b085206820b1c03703b6058a0d0c04f1f1606840214327a0be051e7528869006e131c276814720b611bc2324147828e00dcb9041479d4a2a248238009006e1aec36986c920ae419407182fb2df61db43ae9189028e0c9a544c60f00ba013c22992e5242a161ca9f482da4ae41723cdd04705a2415c02187738da613aa1bfc58708a50b1e216837f21e50366239910b20b9010e83080df009e3e2c01f800900863a9406c905f265e4cca06cc82d00870364830804f1f1600fc004905b08f6010c75287730f120b1c14c812b06ca411a163c04f1f16041408382c684e7013c7c58105033600fc00496650f1e444c3c3827302550c3e0278f8b0f3648220fcc009061e0c6c82b81f920b110a62168051085113c691385dc88cb5dcc82e41f981ce07e20a3cf33058208c2027c04f0222043c0178ad520ba2a2482d8e2708f21192027cad520ba2a2482d84f1009e11e423e90611d4a013401e81470b0e147428290e895ab2a24237905a95132c348308ad51511) (q (ReplayFast.packedGroup 6 0x884359865d00d508862c092df0b42597c354903f007a26fcade421d89be471422393c5095d072661e81c9185d086e7f68c60842f0b0c78141c9839230320fdc3cb13a507c60f889d283db07b44db41f9878a001a0f8c3cb038d07b601e83cd000d07861e281c7807a001a02fc3ed01965d3420f83310e61001e0e389e500c2001c4f6805f03f5071e0e381f080c301840f640638d0e151cae986be80c3085c0fc81e113d627bc4ed84df00c2018a10bc1c713d907e64f789dd13b607e44f2844b03c227ac26f8bdb13ce001c32089ec83f3191ca6d89ec83c319140f041f18c8e27b20f6d58d13c507864f280070c9227b2033c44b259901864ef870f0b0e1aec9ef858d1ac238c4281915080bf001c4f69589000e27b44ec864113ce276c00389ed00be5e22003c72700c2001c03083551cf101860f0806713de01844f58aad03d90186030806713de198c131406180c227ac033834f13dd019e39381db00cd018603081ed8e4e00144df81ed13b501860fc872713d2001c03089ef0d0a0e94b3540618e4e01844f38723000e0fc41cc93d283db07c40f641f983b61c9c0fc81ed93de019c0f641f193da07c45a689e683e327b4b9289ed13b207c44f085832e2a5e240c29487065a26fa0f8c21713c613844f689d9043607c4b3c978884371a0435089e90bb6086a10bc6ff13b2001c2c392c12f1107ee32489ea83f3276455691ce800f27b473c806113ce001c4f78723073907c673c83fb2bf1001e00389ec80c327b40f88e2d10ea1d84437884713d2176c38390e5046a024c03081f92d3e276a0fcc9eb13b60c242258f0713b907c64f689e90bb639e4716886f108e07e44f790730d0207c20fcc9ed1c5a21bc42389e90bb639e434481f18ca60a9498841ed93da0786bc481db13b1019e4ec89db00ce07844f3406785725c34340806683c32d344f641db86aa00120e8c4dd095e4f148e2405f89be017c32389e5088e471441c88331012215436284af063e073604491fc80bf27a402f86832d4e191c4f241c9a71e27a20e3c54313bd06d6517956c834328bc106968913d1067690191c9083d066e9229675137d0656348845f144d06461e68c0c82f32c7c582848315b905de1d38a6682c700f41d9416186ae16d20abc70d0e2636c20a9c5cb0b8e115436a414781ba166a097c3eb083d00ae2e3802a825745bcb4e8e10822b1cd437583bc82270614342863326020a94240942f0785043634287bc820f083c10381f10f4a4ca2082c6fd01960eb49554103807a2f82074cf7105d9039eae89678812306f42ce80f30121038603a810c81b7095479840d98bce01bc12682612e76124c01940a985620fa41e04093979a27a2047c68106e9019e4f690df29be0f4456d89d680c719044f34061af122762003c9d92f1246cc43690dd10de211c41989bf13d20d5c02f8007272e279431d8b4913cd017e2ed85e113ca18ec4f34007858226fc1ab91b310ea210c437884706ee27a44ec805f07a20f5c1de82a5200627ac31f89e70d123844b088e2b0882001a02fd1b310da437438289e925f6437c4f586890c7e279a027c7072aee187200dc029010a006c04382650cee19ba025c09905d9010e021804b1995010e6b78043170a5c745b78d6b080e0ddc4a289471ada013c6b891b32bc21a1443a943121be1d8493e404f80862e144a4839f20e60fc4b218721182a0f3457083570592389430f89c6809700f48ec40478b0a0cb2022c16b1d05010e01e8b9880731ae40ae4037a4a6005e2d093ff06361d3a005c7070981002644c905b02c2005c005902f01b2013c7c58009006e482c87f8075003a3ccc7a6803d0086276c0c781950252404450c81d924be1ac46da40178072495c01c84c9001640bc00b8fcb03b648da00bd05b00721324005902f1c4e0a6482380171e66012c916921c802f013c7c5810500c6036482f8425008e002c817807f00be005c3ab875d0f1e011202fc0d920be1094251804f1f16144c0238061089a0414005902f001208e4097878500be1e2a030c04f1f16002c81787ef0fda017e3ae878d008b447483184c521f100fe1e58b8c8073002c817803902c6018201cd05d1f9614b40308039009e3e2c7e5810501b2417c82e84270976019c005902f00fe017c3c787fb0ee21ad4244855d0c9a0114831855f202202a40c781a71e6600fc04780dd01261d5c82b82c1043a0a9ca6e90548153002c81781d9031a007487f4045a0ba036482f842709763f2c01c80db08c2017c3c787fb0912178432686b50aba1e543d987710c2a002c817803703be01143d0905501520384073905901d240445f3818c81d3101c34080d920be158417f871506f220fa073c4d90e92588a054c18f01ce02a480840e7831e002c817804f1f16020c0d394d91e66415c01f80dd011d02a600491be808b417406c905f084e12ec7e5803901b6118402f878f0ff612242f0864d0d6a1e543d9878700c2013c7c5810500ce01fc004906527621a3430b86830d120a6482380450eae087411180a9202207342b080e701c2063c92d40e790c21f74005902f006e039c1e8936506260f9c1c084cb057e0fb46048cb081cf101c1f0905881c3002c073902e8153019c06c905f00fe013c7c58105084e01143ab800b205e0ee482c81d301520384073c21708e64182070c04f1f16) (ReplayFast.packedGroup 6 0x47c39686ef1f064b9c28f87330a42093c37883710dda0c0c62d82ab186e301c62b8bc913d20e543f98b3686071cb4377811f0a3e1ccc29092e71f06093c03386ed0c8243ec1e68b1d160e2b5c57f8b1917922c5c1e583950fe629fa092c0670e5a1bc408f83710dde190461481251aae093c0e1c3cd15e5049639686f1023e0dc432080671852049c51e40678c920494033872d0de2047c1b886ef0c8243ec181824f1f06147c290873309d64ce470782991cb651940e143039822357c32381959ab6355413983d125160fe45c04125823e43ec320872d0dde019c092845525ce148499c845f0b5a426c2a28a36824b191c324872d0de2047c1b886ef21f63bf47c1828927ce0de49668a7280cf143c092812700ce43ec51a412580ce1cb4378811f06e243ec29b8c3080cf019c1d683031dfa1cb4378811f06e219243238125153a2a5c22492cc80cf0eb427c83031dfa143c033872d0de2047c1b887030c8243ec1a68129024e192432389af1bbe06542ec91d6875b0c0c77e83ad0252049c4d543e587a209ca1d6c3031dfa1cb4378811f06e22a44092c125000d0c0e39686f1023e0dc429b83ad055619243238c2d0606309a1d6c537024e19243238a3914762904181c449154d019e1f28649228a113421983ad02522ad455484410e5a1bc408f837100ce191c181406780ce2a921d6c44d075a10cc8a28762889b0eb48a28efd089a31f422ac53d0f25113677e8433228a049c4fb853d13f111061d684330c824514640812713f90eb6219811f0e5a1bbc3209145049e0eb41e68ab0875b1cb4377811f228a4b9c7c1824f086619241f28703075a5db4220853d18ed110634384e115de44a2219c64907ca1cb4378811f06e21c0c377864121f645145ef8be10d0e10cc7c192e705562f4c619930c8867451439686f1023e0dc45ea91450e5a1bc41b8853717ad0f9687d872d0de2047c1b8914517ca1a5c87d872d0de2047c1b8914517ca1bbc127969519090c0e5ee8129155d0a1618181d306fa0f9414244299eea395c73e41c395c60f2c8ea405f80be28fc0e18b3108521d0c8d9933f23a5017e0e18bb70866542c9348587007a047496f8611029248e42838059027e017ca8b89be886700f439395012ada04741e582550269070e51f803d03860f1421e41c3976e10cc22095090dfe161c39a8e7903860c2416f8b148387542422084330386281a220ca95007a10f62ad8006883b1c84a4383fb162a549c0f2841d0e9910ce2198bcd0e0a2cc2219c4470e8510a691986452a15109e01e82aa884b329422f8c8c87e3586c1de43e19f9e18647fa4045808a3ed21ebc17302d239a21d9ce9102d63f021d6cc790c8e325c22386491936190489e84df193243dc5ed8c9e874f0f1415541878bce4d2c67f865b030d0e862a082aa873f4e5c4f4413192a204c21cec03d18310e66a728c508723420475b4381888e2b92139c273282d0de69f3844708925de4568812317f90dd602d828f027e4fd430395aa86633bec10695ed03790cb644880ca865320ccbc6941d0c090c9e414861a848b4cac33e93312c7a184a118c6e92f0d0466b9c8230804f009c08c416d867a36aa034c0fd00d1043e087816c82af1c1c0ab4233848a08ca190d52118c1042e0858b52861f1bdc19443078742126a180c6ed08790bfe1068d3a826f17b409b42f3835e47f216bcc991bba0f5467b42c98bc24e42163cb6f00090afe1f68f0c856719dc3b08807106e452422385d716510aae61282a78a8a001a130d315271d08e61308c43056627a41538c4704720aaa159cbef2a7a098462186412b66581405742ab8c763102153c2610c7e310a139c5d90d0e22144438889106620bcb4d426184e609843248c4684e702bc624870704e61e4c394886f1066300c3ff8bbd188109ce1308c4717de02bc783953c84c302bc1308c41180609962ec84df088e4714b53883910661a04341880910aa27a4362867705720c7c33691fd09020224254426184c2191c6244261977a02ba126c719093902be5b080af18920ec43238c41049a310c2ec8261188e02bc62490fb18961a1cb538c0284c302bc3248c48849b02bc3208c48815f219c126811d015e2d8414b8104815f09cc6218c4b054e311c343803721be0c7c19083d103b63104130826528fe02ba153cb6103b6191462042738c7609366208727049a2d82132c0cb10cd0986307811c849b076c6244239980608e43418c430c8255b462442398bb65a9a118c0d91e61088652f85511ae501aea1f883310aa20c486e8687282e2f6ca5389592d2100de34391b8802f502c42893950b421604035822104160694b59857d0dde005c31b8036844301ac01e85810b423b6a035c5a12a4e160403582210df644bc743422180d60884118823900d5088601e86630b42160411093fe8473077401e903f0cc626fc9ca85a10b023f0c1d991dd161208de70d912e846300f403586630b4216043a782218dde5952035c2210b424e74035864a84472c2402a93e6844316842c08f7f03ba40fc9ca85a10446088401d422383ba0ff49ff86ef2d6640fc9ca822326510886269885d042101ae322903f0b421604035857d0af21bbc3a7801727fe0ee40c2922f2a521aca035c5a100d61d449ff86ef2d6608841fe880c84470614a9442218b423172035c64509a6)))) (q (q (ReplayFast.packedGroup 6 0x15044b244bb80ce260a25cc03d0346484a153c03d034503c60c2858500ee01ec03f807900fa1cd4a2c86eb1c42388c70984d1054e47cc07880f30da912a601e88fb094b0f2c46d44a380fe01e403e92c72511127e01e88fa846f1bec01e81a32841088e02a8e7904461bfc2c592c1000a155411b44258de6140c28292808447088c00295b686f300f45f54237807a2d82111c03d078a00141558223046e14fc5ff4237878a52d4394886d21ba39e402a854b18222f540238bf51842501c1a782368653112c2a5832905550c3e01e951a84fb0d4440a42379cf21c9cab7832109c2152c3e59235183102ae2818d53030a02ac597947884472d842a5954c827f155401e83ae81431634a7c8e6a805718fc324802b01421914ab483eb257e2dbc1a1822322325a8cac18237242a5b1c13e815f00ba04fc11242379ace265470742238c9206769b19582814355a41f592bf01fa084c9b180672b0500aeab483eb07d24afc324802b262e172c375921a80572dbc1bc87b9125a19142dc92bf0686101c35d863f00561ccc33d86c70142088c0ce8f8510d62a8413e419d833a089404d90fd1b6a3a1400f830e84473d140a1822308a63e3c7cb8f99001a3e4c98e84b9094a1392015c64524d21b540a18223005608da1bcc92d0c8a4afc1a1867324d219240a182231c3610948788378820b041410694e0818b021404380c5018e3c9a24ed207093a1192076d17f21fa03b40de449d885a01ba244d0dd107a1cf4b088e0088f7541402a955e873300f41cc419183222b7215bc0310cee17d415b845888cb00cca3c970088c34d1c0de44598cd63dbc33740f780ea03dc87e444da0ee4224206903a88675574a07941b1ee5109670d873487f32a1459e436b83be0daa1d7c3cb05550eae8388e171b610e5678b852d1ebd0d868e6956729e2147a153d245077d019e1d8806684d7056c0ce801d2e69088603296ce83ff0eac1d741958bda189c879866881cb0bc457a82e880cf192401e8067000e019c87d80e5024b151461840e581ca06542a281250d0e176403396a717fd065603386470a8a309a072c03d01ca019c15340e580ce00f461640678c9207fc07283610e5a1bbc32090fb00ce052429092f3281e0e54275826b0b5a0a3c23382ae80cf0394324864703fe0d84092806721f628a4aa98efd02863e4c1108f4f089215140ca41ff8c9207fc07286471b36151452f41ff81ca45140ff8649029603940ff91450c92323487d8cb1024a17642fc843f0e5a1c0c376864107f208d42128601106220a488f8eef2e4632aa1fcc33526061cb43778641228a114c90a827d22fe03d4127851f1f5a54ea0ffc067087e0f2c1a681250bb2039439687030de21bbc87d83cd2e3650fc418883b21ba1f6c3ec94e3046a07fc1e8838307f219245918daf1dfa02aa1fcc3d101ca049439687030e7a1cfc344852f0c922e6c57b8b8b1b5107fe07283610e5a1bc420d81ff09fa19249458f2f209a2ea20ffc649066a2e6a072c12501ca10fc1fc8687089a039435d836121f607fc2c686470866118422c8ce91dfa5dba22cc6412672191c39686ef0af21a4c2168e0f00a2026c22c8f0514f5118687d836101ca07fc32384330d7616341fc872d0dde164c2cb854514a229242e686930af110ce2c6843306fe33a2219c29114f6114a0ffc1ff024a0fe4a5388890ec21a1c32393a71a5507fe09283f9294e221c417881908661a1c07286bb0e5a1c0c320933903fe117c1338e050dba14ccb61909d2446426a219c3f901ca10fc092843308c217e456c8bdb0b1a136c784845288c3451432389fb0a8a322a219c64707f2039421f8125228a1a1c219844da87e20c441990dd10aa5a5a219cc8b0a7a325a1fcd0fb07f210cc220cd970a8a296a219d0fb0a7a155c52243f98e5a1bbc1b086471dfa43ecaa985871a890e5614f8394875b191c6c643039d4e11f423b9066859b0b3485b84771dbd0b36237847d1dcd0396072836100ce1cb437786411282119c802802f004250449b040e58e5a1bbc033829f072a039418182cc81cb019c072842122fe3e4c2378f94872b51742904303824a1a1c87d83cd06063bf4514430395da14dc57d42cda8ba3e62092c647059a190487d81251b4e14f46ee4125a1f6190439686ed0e060494166864907961bc41fc8395060643ec320872d0de21bb43818125059a19241e583f90e5a1c0c3768641080e0eb494583d1021a138c41286810a7a4a8c6d043f9880e25ec6e78bb11bb24a2c1e883cd160e043478283e916ae375a1d6c1250c820f2c29e8b96872b14f46d143038a7a3662166c12506c21cb43778efd0606161c16692df1a890b3677e81250c820b321bcc02b0da90c0e3238efd024a019c32083031072205c1ca8379079a2bcc27c851515ad0e5677e81250c825302181cefd024a1904a608efd024a019c32083791dfa0f3457984f9079629fc56b844b2e660c0c58b82350c421a9c7c94379824a19045874125807a19043238379024a306439686ef0b0e3bf46a24379807a0aac29e864106e10496320812506e300f46144125807a0492181c44b2bbe1452092c53b000d019e033872d0de2047c1b8864106060de460c853702490de618180670e5a1bc408f83710c821a4477e812506f228b429a8a5286f3049c2a0879286071924033864121f6) (q (ReplayFast.packedGroup 6 0xc03b807b00fe0d5c5568b1526a6249405a82b5123a4a3c44e87f7124624546b49320835b000c39487091231059e25f8893000626fc0b3892327ee0f3445841678006240438589bf00f601fc02a872910de2074023891d0ad213f448c40fb800603ec458803d11c60f2c4638f07293103a602f800382ce000c074803d2a1d059e1e681668353521c2b6952682cf03a4001950c82b300f44734129916203ee1e684be815b177c44e40038006127c0748003078a24aa001c0e90252000a052c34d2bc9004e1e283c71185000e01e800300260f1c44988c28027000c463803d0796238a001c23700061bec0ac80130e32568cad28495057202b41db903280270564052823700061bec03c807d02ce03ec00981a920663d041db81ad093212548fe871d252106b60018079001a01f426395a904863cfc0e08f25074616fc2c587931136049c15541a987720ae40dc95a9093103ee001823702b2059c8798079014a003437d80ad07361a7c24d8499094a10e426995a901f62a3c0dc81a907762d0c38d889d21a20c7451b8a47024e00f461941a980f201f47a18f410e723ce2056c07723fa0ae4b34903309a602b20b3c07b00f201f4af587b705723c620acc00300f2029411b807f00fa3cf479083b902fa3d5c2d781592b520704796858b01f6059c6818f6482cf01fc03c87391ece13347b185bf081624820acc00300f201fc790807d1e7a0ee47ab817d057208dc03b85b302ce3d947839741067e03ec0d48f491e5a103448e85911241029611b800300fe01e403e80a51e7a3c841dc82b902fa06b47ab974102b216bc0b3c07900fe01f479e93730b663d9c7b28739094505660018f2100fe01e411b807d1e7a0ee40c0817d0182581c03f80791e42122c79681590b5a3c547b28a3702ce21ac72140a5846e000c05281b72b4609041cd849b08722a3c12182b7037a41ac2c594ec856f08dc0d69741097612e426084e4848301dc15c87f30b2a40ca0dbc077093247f415c9033015b05f4a9540a580f601e403e848b2b523c6415c8498801f1fdc4a54003836e12a404b809905821bec052800f000602b403b807b00fe01f418984c52b4a404c17082dd05b20adc8c6900f203a17e480482410f5a1f242078324856f01dc37d84a9036e131401e82b7074e248a262c0970132161479594210f5e0b842d483c107fa4ca215bc0770132025c18986fb00f601fc03e95a520260b84933918d056d0c4e96982b906be0f041ff8216856f01ec03f807d2b4a404c80482d9203a103c488891d122a439c49241b7895201ec03f83130cf63c1cba096ab036e03ec32182b7126e24d44888933258616444108823108a222c94792651272240c1ab92d2856f0adc03d807f00f213144b487930fee112c97444c580fe01e4262891d1286112c2568801107a4a3c1e2897125aa23aa262c07b00fe01e496185911042208c4038845111612b4947844b122a253c93292d306ae241215bc97912460adc1d183a7878a23c207dc07b00fe01e44978977127e255c3fb8821100e12b41e2843f089623fc07d898c86270c4c1d384a3930a139449f43a789520c4c2518097013213144908969074e13b42cb895a874f4b4c1a883a6898b01dc03d807d098a4b4c33b82b90dea0d7c2759795202a0f045459241200216fc80b44c580fe131449992a71271128e03d807f12fe249c4cc8973258616444108823108a222c932890d06ae506496983d11322401c31c889c862712a427884a3124e24ec4cc84dd06260f441ea941912190c4e2c284eb012e026403d807f00fa40ac80a902506261ebc26881eb28ad128e04c84a2897f00f447144a38b0a01dc02387af1ef65ab42c684650a122a3c64a84bf12222494251892e897f12fc03f807d0a1e24e4481871107aa5142287d29309462004a41890a89e31614254809900fe01f4490897f130a13c402387af2d5a25f42b8868525a22a3c42289071112535a278c0770afe142c284846489db01ec49a897d12fe26140bd896889cb01ec03f8079133225dc4b39289253a46da260c4c50982249a262c07f00f24a24251880110361e8a260c07b12e624345158962897f0f1447f42b780f624244a5958712d904de04b8099008e05f40c082b909fe039c15b8137194512ee37d807f00fa24844be897f130a4b4442288892bae241c0c2871d06ae2d0a25cc07f127624fc49c92a7030a24ca254c1af09711296b758e850a0a126a18ecf371ed218647af4129807a04a2153c1b127dd03a603380e88253068cad740e98252262c37e82a7097601ec03f947d12ea03a4411856909fa2592074c129131619144cb80e9132601fc03e884d25a24ae4aa2899b0d0241ec44e4129854e03a44c984bb251e2134252926912a503a607488bd02520f3c46d412981d222f425d807900fa2a8c33b895305720c74a3e87011d9a385447d818b2ea604a470c431d927a22f403f8079079a23ec1c2831d0bae179c11a898b08965562252c0e9117a12ec03d807f10460f343fb88fb12ea1c04a3e40e9897601dc25284a901d2264cabc86e707d31fcc1f3c677057217c2074c4a9094a0f4425d8589041a01fc03e83ed07d60f9c1f4899b121e1c44a28899728ea19ec19e86eb01d24c5c04b93d50f6a1b52252c49f097646b419a84a4897b55e437592a08977019c45184bb00ce) (ReplayFast.packedGroup 6 0xfac0be812f037606f49b783c0815f00f48ac40a1aa6a034a03fcb21163e1a14592407d85720b8c9694077807a001c03e807f00ee140c1e689b7233e286c9e5407780fa299c51280a114d201dc52c8a4d179229b40bb807f007a001c1e583cd13a626dc2c592df083a290c53089ff09fa30fc86740a180fe01dc01e8007079a4d8c4db407fa8de28ca03dc4472aa202ea03bc1ed014201dcab081f080ef02843228a69144a01f453381e1142a293403b8a3300f613ec9b3826880ef01f40bb80a10c8a29a40f08a15041a16245128a67007a01dc21f91371002206c41e807f277605d400881bb0bca04cc122833080ef02843228a69015e01f40f08a15114a26e403b820d14e20412050ca2514c2111c0508185014202d4281807d02fd028603e81e1142a08342c48a25149a05dc06c81bd011212b4400881b1486028486640d980fa2984533817500fe53cc40f407f80fa29345128a6700fe438205ac0b5023e29840f08a15041a1624512807d14ce28cc22580d9011206f40ba80e9149a590489c95c081d3078450a820d0b12036404481850379036605a803d29da5dfc5308a251466112c08f81e1142a08340c785b900fa03647bd882b2d7a05147948e3f006a080206cca2500fa29340bb95c72c8102d653080b503c228542c4820d037605d493d8089144a01f45339427149a05dc06c8a3324ce3c1c7a8807714d1036622592e92b8102d60f08a15041a49ec044807d14ce29842ed8a25007a37dca1381772ab25bbcaae8b26815f00f40038b6d015e20c440d8a25016a047c0f881e1142a01f45338589041a49ec0dd942705ce05d452692672b8228ca05ac1f1046a078450a803d000e02bc41d87d9079a26dc106964d29c627fa057c0af14c201f453382352692111c51240af83e21bf433e803d000e556c5b6407d807a001c5b6807d14c200f400393f703f501f603e8a6d03c2285401e8007114a0f2c1e689d3136e02b61f6862b0572202cb34809707820794161407d807a001c03e867703f501f600187370bf201f453481e1142a00f400388a5113e0f2c1e689d3136e0ae45c59557046a022c008877d07a212f42428a5880d7000c035408b8572583a03ec03d000e07ec04585ed0022078450a833d144a1914530807d14b2111c0e681d0811728943228a6100fa296431f8011264e1204037407d8c8a2984512803d03c228540458a4d0c7e004403e8a6d0e1a1764003835513fe0d34223971b0ce6392c51984f91485022e0f08a1506aa01f45368645007a001c4ff8711069a18fc0088a2514c2457403fc4fd148501f63228a6103c2285401e80070d2a18bc00b816d13fe29345218df7069a13f438b91950c7e004203dc63b002101e69f6938a80ef290c5338a6d144a29340bb8e6b04c1004e6068a9f01162cf2007c3b302d205cc7384003801e0f1c001801310de1ca438488cd00ee03a45568003002621bc39487092366259a03bc079001e00f403b4079802621bca6a800280ef0f1446f4013807a004c0568077001e101c001803d00f208e429f88e880f32a8c0744077815e01dc03c807f00f620743fb80e9126600f447283cd008e22ca03cc00f078e232203bc07900ee003c078803d00f901de03f807b103a02bc3fb807701d2000c08e8309008e25b203bc00f007a0f1440e80e900ee23c406c80b481e30f1c00740798fd201e4057c00f078a0562056c3c5001d004e009800e80fb0f14461400f8006003c03e8003015a04a4002863b0a86257203ece2d1139003e05680af022a059c007803d01f601f203cc07f00f24b8a03ec00300ee01ec03f807900fa23c41e688b70b0a06140d187351c26516407886eb1c4638842688d53209a19540cd82dd28ed003e437881d000601ec03f81ad16de0014007896c835b21bc40e8847000606b4163807b00fa25b44c3893721c21b749c541ad807a19cc93383550006001447883cd116d059e00181db1311045601e886f0fd2191447a91050cfa1bf403f8079079a22ecaad893b253e25fa05ac07b00fe059a057c86f015a000c0948005015e06b40db8115057e20743f4807f00f206bc4b88017016906be03d807f0ad213f44b04115858224c403b898707da18ac15c8c45078206bc08a41b790de02bc0d68003000a21b486e87e900fe01e40db8909130e263438582b9046e06e41e884bd12f24a2449b41b98e7a505c0dc4237916e00f41e688f083731a04b86889c816b02d44be41878572061a0dbc003177a02ba0d6c003000a211c03f807d25a2195caa292b90dba2274340907b131a00f447f867d0dfa207403d807f0ad225dc1e69421118102be001800510de211c03f807d015e4b44aa292b9113a1a040d6907b131906b6001811d046a00f442392b90d0201f4aa2889d00fe4b440d6907b11b906b642392b90fd21f0c03f807900fa0b5435e83cb09562392057c003000a02bc46a89310dfa06b446788c900fe01ec437881d0fee232c3f4929325fa23420d6c6fd10de1fa4464929328fa2342057c3cb007a000c002886f0fd201fc03c88f1059e1bf41e788ab2ab602bc94488e482cf239c3fb88ea82530d5405640fb83b6000a05ad289127102b625f88930252059c07d8927000601fc03e81ad10de21b442390dd016a24bc968892515b60f4486f9417015902d60d6886f108e20740b380fb124e))) (q (ReplayFast.packedGroup 6 0x1c0c0ac80111776307c6ae8c831aea17641a6886110be1fac3ee8823108a09341258d79183e0d346b280771a4a013c89f8b5921c1093638c815904c9092e01e87190142056460f86e52af254b20acc24b01421c8400a89bf00aa162437292c102b1092e390801505ce00f4bae42138a6e323a104c02f2849034e37686f101a5081e01794e084070f141a241f38d065cfa0c8c5d90bc237b20b3c537185d03c60658c7e81a74a843a292a281431c64ac1402f87da54d40788017041a083c01793c70e9a3f141b5402f81e20834ac48015002e034c1f6820f2e0e00f437786f12246129c0c6801d005e027424d816716120acc05093e5071a116c1cb819082cf005c2538f8281e3059c078824b07da4f1c17f874c81e3059c1f6970704264464b5180fd01e207cc3a6948f0d8e392a0f9c3ed0fc200f437786f1224619146a284690b0659c476c40f1a232034c0b3803d01e215cc2c191e311de0d842bf40f187da03c4a8a4167ab120054137807681a737fc00a816707625d14209807703e6081c106820305860bdc10480d3015a2d12069c16707620e9400a8077040e083406985411939092e943951e81a7059c00a8207082607ccba2820305861d343a8824b0b0a16a414980d28497059c1d8801500ee053c1d28011040e083420981f32e8a080c161874d0ea20bdc10486ed240644041269461220619e433b824b21a20c041e5828686030f847ff4209802a00f41048c2e85ef19cc1a3824c841300f41d0420783e6059c1d884132e8a082410382c30ea2171c2d28293056700f400a8c7e841307ccb83821283e7059c20b80fd03e608241d880152e8a00f40568c7e82cf0bdc0b382b285ef191c17b820f090d0bde32383550602121c00b820707e659f417b921921a2183c21682a3082a0c1a17bc5e705ee5c0a180c5e701360c02125c751050219c200ac015023a0a5c12543018cea34a217bc67516f10b8e9189718802b0b8c00280152a010adea34874e849b1d343a895fd091e0c0200ac2b7041a162405a82b707da08342c49393235a09342d2801485c71c841d287e685bb13343f242b7856e0c2414b9554856f1c9c32582b7074a0a5c002803d12522a6a15bc7270567192c1a19702852719dc43c92b705860fd43a6424da3be107a125c2932e0507c600383c52801070e2aa85491ac903ae0758cdf007a5a92075c06706e200440f88d99000a03ac6c783cb172e0e94b7981c283e3004401e8c2907962ef45cb40eb81d636640f8837107962e5c33e83cd24ce2bca0f8c0110a96355a075c0110b7204fc5cb89c90445013e6bc80110bc234946bc938b1ac900de01b8ccf0c76333407582b3009e335415f886f10660b7401b8ccf0e46245c1848235272e17fc9e68cd10bae0d5c380825d049622a41c240eb999a32d40278cd5198e1c240758c5519a103ae15982dd01d62ab466b40eb85ba03ac0238cc881d70acc0278cd5057e21b486e929705ba00dc66782e319a61a04342831c809f00dc3208cce806f05641718cd3006e1a1c66b868319a22ab41594037806e33540278647199900de0758cd705660ddc1718cd312260adc86f887507a21d841ab803716b64a841de89bb19a100dea6481d7006e452c17c8323096e07c41ef40eb849a335401e954d009e2ef4666404f85660ddc1718cd30bb200f45f4833119aa0afcab983cb10ea1d84192804f0d821afc0758ecb05ee457a192c32519ae00f45f482e319a60acc1e58b5b0d062ab46684331864a335c126c03d05c61854159824d2a9908de34387370bb20ddc15b804f299200dcab990df10ea3b2c4218761234238148a584b501d608da192c5d905c6334c343832485670e6c1598ccf066233342ec8c6905c6334c65a8a8309be47145ed883119ae00f400b8be9198e38f4664439b88aa331a198c2e70c8e3352173c9bf02b200f419882e719990cc61598ccf18d21c54394886f10662a0ca1f42b385ba0b8c669863b199a190466a8c690e1632d43948875056626fa192d6a719690c76b3c8cd085cf4fdc9e642e38c9233543228ccd0c7e2dca16ec03d2a950b5637b834b275a148a167cb3f23a62caa163d0d32b7e2fea0d0c6452a42544c0d089a4857f0adc02f87290e120afc1e583c506aa2ab45ae42bf8e520adc01e805f0e0e1c2461496f7007a2ab4a2d42b7a3662d8c01e91b30e521c2461883cb173e017c5518a6a83e31ecc0f8427980be1a54339925101861002132c03d0c19088631d86f10c8a393c1f682b11e39000e001822084c3000c2424245800645f2120c00322a908e60018658846f000c992420180061dea0fdc0030ef107c6001878083db000c8a941e39e8e01da0f0d6e11c710736271958a837316940f441b7ae1600420d7c243014d06b62238ae8834716442cb8c888337078c0f2939c82531cdc324812882ff00f461b83c519d905de01e95e882b300f4aa6412982b204a41e28067141105660e38129825256240744129807a05640949513180209940b6c641186d0566074815921f5059e38c87e682b30ec41e2812f8a8a3362094cd870a8a292a08ac03d1755041639083fb155a549c77b94030b4a09e207dc3c5158103c637891e11eda1c7c1f686b30ea258c4afe40ad87da02b4a0380cc81d3293c2a28d8a81b35cfc5be40d38e3200f49438c7e802b1d4400a85d0816b) (q (ReplayFast.packedGroup 6 0x88c2c492f0822f0d5c05782bf10da43744378847022e2d2409bc01502fe18fc00c4117822e00545d382f701f6045c05780190ce6556c09f801502ee2d7a08bc115026e00f408b413780be02ba08bc01904f203ea08acbbd015d00660578115177a045c0578015003226fc15f886f106600f44f48c3527d6300208bc0af002a00644df82bf10de20cc1e28ceb19de4fac65c411582ce0f2c00a8a80803300f400c8c3b002a33c200cc015015e006408b8115079606d45af81c3026e437c61586812cf233b209bc015123e1cdc05783d1026d070e07d8015022a0f2c0da8b5f123e2ee20dac3c5022b02bc08b91b310da437401e801517da059c0da8bd929be25643408114836b059c01e88ed0385059e00a8166822f00f400a80e9022e2fb4a48821301f5045e07d80e9002a0f2c1e2821316bd006607d8235036a162c0578117002a07441e2891f19d61b6cab983cb023e33b45af85ed046601bc33b825305720064216845883a308d401e8117186a02bc600844726a21c2461141b5822e00f405780a101d21c140da83c5186a304c8428c0083872ee407d41b5815e02840748705022e0054675803726a2112c65c4117807a00540578bbd022e55020d0c2490b1658dc00c8acd2db9045e0578bbd007a0054af44115acf230da00ac11501f602bc00a939312de391c1114015815e068400a89c900090056057801501d206d48d9886d21ba045c0d08335022a03ec6de838f1b7e45bc86f83d1235a33a20dac2f7022e068408a803d015e005407480fb03b60d54abc8b8b192630d46de8db3046a34d48d9886f10ea1f4c3b094e3036a209c6e041b5807a30d40da80fa8343045401e80af03b6273a08bc115015e045c0579533000a04540d08dbf192625ac00a80e9080e0b040e1863f1b81070e8d9886d21ba21d43b0870525f65784adf95c907ba0f6c12041b59e0e29240938d62834303ecb0680af2a66001408a803d139d045e01e9533000a273a08ac0af01f600f408b81b50229045e08a80af01f62ef41e58a2f0aaa2e8208ac0af177a00f408a864523e104560578bbd007a02bc00a80e901f6032cba681a12d120b4a057c1c3022e370c0e880af1a6e372c26f8447046a045407d82ff01d236e45c58dc885ff0454178c3350411074617b80fb022a08d408b8dc3067219ec17880891a6e111c31f801103a21abc6dd41c3815e34dc08b8dc3088e04540e18dcb09be0e047679729063e02248fe8dc90d0a082407441c385ee045407d86af1e0e070c6dd4117807a0bdc08a867d1a6e03ec9fb86451b92372c8ac955b1b76138431d826b0022211c42a8116836f1a0434381b683af112c301851481f700f407d83cd134a075c61a8647177a30f20ebc0fb079a0f245f681d700ce30f20ebc5f905fd03ee4d28a9301f6075c582864715fa0c643208afe863304a407486492e0a0f9458141d78632269402a8afd03ae036c58041d7934a0c6402a8afd0c8a2c0c54980fb002a03a4555870b078a22d416095e10d0a50c486f872903ae0f6c43a8761048256fa18cca9306aa03ea17fc2ff15262bf40ed80fa85ff0f341e48c3503b62fb206cc2ff01b20c22189c03d18a50c1e1bb82ff80aa00f4aaf4137937e0ae433b83c1084604dc18442f78df61bfc79d42f583d61012173c99f1af1097612e82f480f301e49c042938b220a4a161c849056713ec6c14187a7ee061a149c4fb26fd0a1ead780ca8507025c04c8adb06ae59d496987f30302481a0e6c1cd055509be342826e84f357fc1b4426f9092221c627426b8c76393c6a0801084cb0f9c2f687f2849b0d7494640a181423c42125c25b0239086e1018213857219dc10b82ef23fa0cdc12982131de6021c1894213857219dc10b82ef04a647f419b80830425085e040809701320c4c109c18102fa085a0acc047069d0366141829714ed028610980a101b205642c48203280e4b7c9f9421382b2036408241918b1246aa0b3c03d2a2505660ac8015007a14e40b0d45b0796159206cc0a1009e09e4bab8589002e080c34a83190ce61d2c12885a7077207a4105945f2455028600a803d169e0284027801706120a0c1fd8160814301545de803d002a557a027c0d901a6059c00a80a1007a013c29c945a82cf1c640b380a18142153c02740a181b2064405087190cea013c372955b1f3d06460c88537009d064638c80a1002e2eec38f8011009e1c843818c8f1b3a0d342ec875b10620bf469840d98e42080c06c821b0e321c7c00881910142005c5dd804f0e061114125971b069a084a125c5371b39086e38c87210406059e027803d02cd080e00a89be81b31914027871901b214dc6d640d98436028438c803d01b227a45e5933d2971036638c80a1002e086c5dd871f002200f43908703040603641258b3c81b3080c34185e1002e09941a687eb108a55149dd82a51b12393c06c824c84cb2d5499e8efe8407005c13295cb0bc20d343f5884504064eea132c03d167a4cf4a82421b8142005c38c8bbb0e3e0044322803d0de20b041e58c3d043627a42f08c0d109e05d489195bc849b372422f8d0c809f1c64126804f04c909360278159807a0054aa6404f809e2ef40ac424b81424cf439087190dda00f48e593e500ea09ac7878077028605ba0acc719007a307c050804f267a54b2027c0a1002e00f438c87210e3e) (ReplayFast.packedGroup 6 0x16242c382eb1cb608c43248647064a065c07982e304bd0c96b6685a704bd065e0cb83250b4a067c26685d2864b4ca49969608846318f43d2863908a65c5c3d287191db2189c311862d227608c41da817e857719048ff4197ab1233e2022ca7527d2169c2d28197017e011405781e9049f43ec38c8641054213bc5bd8ed883d343ec1d4800c832f3ec499480f30ba9011653a93e90b4a019c02280f3032e04da022d78f0ba900363238719001a162402292e50365011638c800d2b5e01141058e4921f60a2c14b829d0c92191c00b85a503d20aec17483f108a606c437b824e85774b9433f82bb26510bde2a28b94801b01147248067007a1c6410880fd04be0c8c006425f8c4a067a123c9ab09fa097a10fc067169d003602285c70e32019c87d803d0c824ce4724821101fa47ac14b82a11e1654a43b58fb10c92191c21f80172db2114c6a2836109ee087c00682470a8a2a42123c545079201ea006c247050a10a4091800d0a8a3b04ba18d2e850b151457b4247879a0d942a28ec11caa2b4a10fc03d0c82191c00383cd04bd011603390fb007a191c09f864126720a8438c8649002e00542dc84530b0e173c5a884ef017e03cc19283370d664604b6087cd007a191c38c818f21f65b1c0ad92e5242a114c320933905420a5c14e843f00b60bdc933834b0cbe011410f8007079627144e589cd137a13f4123421f8c62078416581fd1f7e07c60b58e8c808b019c87d803d05420a2c14b829d0c821cdc0f886311d02078416581fd008a087c14284771cbd0cde38c913b037a07041db833183424fd2192d6c702b6114c21f832306c235140b784f7000e11c412fc9a3135626bc4d8834d048f1c5ca25413f86fe175203dc07b068e19ec01e8beb079a2afc1018f07066e336a03dc32504be337409f8ce10bb6338c65b824719b60cc46738017002a120c03d433184be33742ed8ce30d8632da123c13f068e091c19883378a9200da123ccb719c6138412f8cdd19c2176c19b8015048e1904075413f99c60d1c65b833712365b0466d84e10572011c1098bb919ce31ac09f93d90e221bd49a586812251097e1a3834f27ee0d1c55f83cd1e62097c5f5434f864a0d3c65b8ce319b6138467083470cfa18ec07585e1048e094c00a434f868e19f4ad78336868f2d741e58378866f0cdc6724343908e20cc2ed865127ad0cde39395dd06860cdc66e4343807a2fac1e58bbd16b90cde393837919ca0cdc4df8ce12bea0afa19bc3250b160f2c1778b5c8663140c9e580471436467a197c01700290c9655f803d079a2faa17bc2f7101d0c8e17b8374863b0bdc54c431985ee1e0a183c2f71ccd0bfe17b835a85df0bdc96042d385ee55e213cc2f728f9099e17b93fc84ab0bdc432425385ee5082128c2f70ed1090617b92f0845f0bdc78d421b85ee493a101c2f72ab507d617b947483a30bdc11741c385ee10da0dac2f7238d068617b90d6832b0bdc878417f85ee1be20bbcab70e2e2be20b6cb1318a1059e617812315f1052e1e28036827b065487987ce807f027c0b3803d000a1c9ca6d8255007d027e04f8167000a0954330412987962dd204fc00502ce183c04f40b388a25ce4059409f8252001404f8a2f09d6059c14b829902da0dba059d5070266068204fc005177a00f421e8167040626fc11a80b30e161ca443787d329c6047c04f80ca816702cc4df820307965d342fb409f8b160834b9e927b065e027c8b187ba816704a401e87270642052c3938129007a0c840b38235000a080c9f1872910de1f4c4df858b29c62cec1e5811f041a274409e927b2e7a499c44a80b322c658d4308837282db3b745a54167823a001209bc2f70e6904a6322800481d30f14607400585ee03a40028129044601544df9579078e5312094c005140d03a600280e90252155467a4129800a00f45b382f7000a03a463783072af226fa074c03d1b220f1c094800501d20c1c10d8555175d04be34a874a82530bdc002803d060e26fcabc8b6681d3001401e8b67000a00f4aaf803d1b223244002803d137e03a401e83d52c2503a6394886d21ba0f14b45804718a600542cb9142800b0014a85401581d200540978a08822b4d8c275401580ce0052074c03d01d20f1461a8647002903a601e80e881f719dc15c8adb0506154c17740e9878a00540b683c5002a192461d8115025203a42ec80fb04ce102443e40fb878a03ec5ec80150c9230ec1d4812901d209cc00a871d026d04561e280fb17b200543248c3b07521c7409480e9022a30dc38686870d82215c429882f21ba07d49b58267026f0f4447941158c82005207dc03d078a52441e28115007a30ec07d8015025203a41ea871106ee101c60081372d820ae415584e1027e1bd4951806f0d021204a6b84f5110a0c7c3f491f7011212aa09fc2b90cee0ef460282430636094209bc03d078a300408a8c3b002a04a4074885913d1045e34289e8822b192400a40af85ee1aba00cc2830845005607d80af002a006408a80e9014245047839603022a02bc07d801901d20284783803d002a550405781370e0e00f4394886f106647141e28c00822b006400a813f022a0b043229602822b04fc00a811729ce04540b3411782ce04fc0578015022e26fc39b80fb27ee03ec13e8c3482cf04fc00c8645174504fe17b80af002a045c4df801901f6))))) (q (q (q (ReplayFast.packedGroup 6 0x17644f483c500f6036405b83fb1a29017e9c589e9078a0d8c03d87090eb500662fc80491bce058402f807d0612006415f886f1066010c0b0805f061200f402a806d0132589c59793eb238a27a406a831f05d20ee41e280d99df2342206ac2bf10ea1d841e296f51a2101b6021805f061201b4b758133057e21bc419803d00aa4fac8e280d513d101b615f886f106610fc01e93d713d201b42fc96c701ab0f1418e8d0880fb058402f961f0cee391c73c405f8092015411a8af1057d01560ed804300aa017c4df82bf06ae21bc4388833108e01f42ed9397055208d418492af01aa03a46624093a8e659fa03ec04300be34b43848cbf137e0afc437883306ae5e0c03e8235255e09da03ec04302c24d4421f8131078a0e7a02fc04302c219dc02f8cb70792499c569405f80be058433b92690085017e0b086770086088c556835715b64b4c1e88e4b24ce05d400a8c390a7e0f8a02ac04302c2015402f978503b632dc29f8cba80bf076c660405580aa00f42038043054e05842fc8f0701b1015602a83c501f5015602f804302c2015456d83d11102437c34092111546024c03e801529122eb203ec3571c8e02ac03e8b870611024e697853f1a7901560b08737080e088c02a827d2f0a0f14a904043808601262fc8004808702840b082bf10de20cc0218049012619dc06281130bd208d400c83088227024c024811302c219dc15f886d21ba21bc40e883306ae2b6c15c92d307a205d486f87e30d0219b424087f7002a011cbc583088227024c02180a102c219dc062823700920afc437881d02260d5c969817507922b7c023821726860052049c043057e02840248237012621c401e835704ee0a9c15480e902250aa6382826e854f54841e28cc084ef45e465f4093857e21bc41982fd0dae024a11bc9c902c1044e050827681270afc437844b13aa00f404940fb807a303a024c0490086348c0508d27046e347c38282bf10e205841ab826f1a422b6c89896788093010c05082bf01f60d5c0248d7f0226005405b8d5a82275c9c01e94e8809303ec15d8049002a5c9c01e803722f25c9c01b803d01420afc4378847022644ca024c0fb05760d5c05082bf10de211c40e883302c20b0415382cd12aa35ec2ed93d709064e2c0248443054a0aa41e1850126810b361ab82bf10ea1d844378343016e3562153c0fb054e0aee1ab81611c8e0afc437881d10664b4c00c804702ea085c11a8015090221dc2ff40fb807a076c9e64043807a058407d80af03b64f3407d82bf10de20cc021823503b605842f480af157503ee15f886f1066010c11a81db059a17a415f886f10664e5c43690dd02c217e455d82bb2bfe03ec1cf83c5197d0b360ed82bf10de20cc0218235272e058443690dd006e4c249e682bb078a1ec407d89e880871c9c2a782cd0aaa010a166c161015e0c2215dc0a1059a0f1401b82bb19890b3615f886f014230841948c0e85770afc43789d506510a9e15f886f2e56112441993972f025caa142c579002905860ed816084bf387c00a40aba6a602aa0b0c03d0a86058212cc1dd24fe2312129ccaf195a2f2463d40e584a65bcc1068335235a096404b829701c9096619a91ad27264912129c589041a2d42118cd791a4a0b9c5c7416d807a05b20fec4fd22da38344428175103a26d4779416d82da0e640fe80770462374c2a08d9c849f00b49ed4231880e08c4650858905a600f46f68c51069a07d41788df11be61c4489583d125f6221c3ef838314c2053c6ce42319a0a5c440fe421fa84e005210bc59500dd07fe3f0874f0e9a00442c68681158907f65df803d1b0907c633d825283db085c21141e9856a0d620dcc5192efd065e849908f0abe407a085cf5d21060b448284045800e0f2c537400d83d206e402290fb001a042c324829d05763b640cb84cd03e25c5c0f641f1973615144e841978372042c15d8ed921f60a2c181829d0e320ea48f586410c8e1924022800d002e067c166910303e203cc0f6819713a107c62d28649049d042e32386bb0372011487d8067001a00f408586812276067c8f285a50c820a7414582bb049e3b6407980fd060607b40cb88a7000d065e17b82310c32065c0f8854516e107c622383d682171aec08581b9008a43ec006829d05763b6416684cd049e03cc0f68e931385042e0f88589031e1aec0dc804521f600342dc85250272042c15383a9053a0a2c15d8ed903da0e4418182cd099a0b747188749068207f4732837d168e15144de41f1801a07be01e821e83db0e440f681ef1d2e0b4471f41ef83de0b442378e4083df11bc74c41ed88fa11dc82582d11eb106e615090fa801b0034022c29721f50036006829d21f5003638c8a75008a0ba4a9d800d0366035e00b85a70371003605f8a75008a54ec174871921f64fa432483a905421904918800d1db2035c1698559077255ea0cbc1f11cc9035e87d82a1075200343208a75008a54ec9f492311db203f414583032d96163432387190c92019c06b80c1017e0ba41608017002a00f4177957b0d660ee416681971a8a13dc0ff81e1115e0c14b7382310d061864345828503da48940f78e728463151407541ff802e005411881ff14ba297c1348a1e846300f445741ff83fe120c5108683144507fe12c8562832f050c0ff816f136626bc4d485c3134d011653a80450e66) (ReplayFast.packedGroup 6 0xd1c097874b0b1a158ca5b881e825f003400b80150126120c322816d0d021a6c980812f0021035e00b8015001a19140b680d70d021a6c34a80110126120c980812f9092200c8e240d7801a00f4934867b066e4a1493486730c8a003438f80110de2005c00a809302da176c8e28831107a4e2c15291e081871a54339801713e2013c09793c10186035a087c34f032d02761af895e811f00f4047801d033a0ca2047c339013a19ec101978504f21914047834f02820bb41758e5b02860d5c1af810f052e057c0f1414387862844a63829703c5050619c809d0cf6080c0a0864502da0a9415c83b501264c5ca468c1a813b0ce433d82790c8a05b4bc28203003a32a415282b9069e024c9eb8831107a409c0bc83c90689023e19c809d003a58fc0474121822603be1e28188811f48f4090809d03ba007433d82192b5203bc12c82ed23fa08d415280930c8a1b54047816c824302740ee801d08b9027633d815303e9007604e833d0cf60074a568153026d0076322801d069e027419e81d50242083c2108397067a19ec36a86810c8a05b41528c1b0572024a090c33d0cf6075436a86810c8a0074229834f013a0394136816d27365b141528c1b01260e4c185812103ce0a8403b834102864dc472941d5813a4e6c27384e924890276ac1801d96de5e140ea826d00ee00ac2098397072242ec03a863f003a5abc19e867b0daa1a04152807703aa19140b68093183610fc04e83ed23cd02765c481d5067a19ec36a9035002a3c1c136869d09ae0db4157838f0b220e0200ec1d504da01dc0158391217601d42098f070cf603cc09b91b5178e027400e815f02dd0e461368077052e00aa0eacf07295a0e44b0b81d4872f0a5c89a41d5a95a075488c8dc4872352b4783833d0cf602f406881d903ea0f04ba782b90daa18fcb62802f23cd0e3e9b182ab079a096a1c6d363080e0ca21c2c2bf07070f1415d41ab878a0afa0a6c093088e05340d5801484a7467c00a42298c760042049c093166608a2002c00504a508c6002823082db00140b641ff800a07fa0bbc00502ed0e060028fe4836f00140db4167800a059a135c00504d503c600280f080270014009437f800a0fe20f1c00503c501fe002807e80ef001403b4379800a0eaa1bac0050911072600281c882f300140bc4011800a00421b9c0051ef90dc60028ab886df00145674369800a56ea1b1c00529490d7600285ea86b7001463f4345800a0d121acc00515650d3e0028444868f00145dd427f800a09fa1a0c005161109c60028270847b001411e433b800a260219bc0052b790cae0028ac286530014a824325800a23f2189c00511f10c3e00288be861300144ce4305800a3572181c0051b590bfe0028c8e85fb00146ca42f7800a30ba173c00519f90b8e0028cd485ab001468b42cf800a3492166c00518f50b1e0028b7c857f001460642bd800a34c215dc00519850aa60028d4a854f001469f4277800a2b7212dc0051615092e0028b20849300145fc4237800a2f8a117c005183d08a60028d128447001463a4217800a2f3a0edc00516d506a60028bd0831b00146f24189800a34620c1c0051c0505860028d4e827b00146d84131800a37a208ec0051965045e0028d80822700146324105800a2d5207dc005195d03a60028b2481b300145ce40d5800a2cf205bc005153d02ce0028af88157001455b409f800a2baa049c0050126027c0728bc31bc1027e0028b1f007a5442049c03d000a558a03ec72107f654949d287e106ae0efc32281f5239a06a417f818c80ab595c9944049800a32b46578685196500fe0028c65022e0c82002c005007e178a021c183002900662818014800b2edc04f801900921c84002811d2e72179c125824921aa0362002c0490032010c0024049803200fc74a8049176e027c050803d000a047403e867501660a5c14c813d128101265db809f06ae140c055946d2712061421d92e709220fdc958910b049a04cc9fd832a80332edc04f858b003201241ab81f525e901260248bb70032027c393835701261c8c325404980323dec5db938d013e0afc43787d30b1600f45de811d228208d412495070092015416a92f480ab00fc5db809f057e21d43b0803d2a4227a406a84df058e0b3a024c019176e4d4c04f4019809219140248bb7007e00f400c8f0716cd01260248bb71c8e027a024cbb7013e012408e824904b6435405b805501b30d5c0bf405580922ef45db809f057e21b486e886f108e00fc01e86f10e421c8c288805516922ce206ac03f061d02de5db811d177a00f41148a7c8093005401f8019176e027c15f803d06ae5a2c05b80d502ea521c02440d5976e027c15f886f007e006401e835716ce5a2c05b84fd103a14fc2b49443020a351c2418dee81430da45dc403f86aa00fa002c005007a00641aa8b6680fb0af41ac406d867653ac92281890781017e03782b9045d0156acd92ea8093341c1e2831280870284556809e8033015402482bf10de20cc00c8309046a2af200cc049057e21bc4198055157a01242fc8de700da006437b8043046a4abc0b0842500be27a2036c049057e21bc41993eb00a9017e00c86f7008608d49578161084a012415f8503002a017c1e282a500f62c5405b8d1480bf015402482bf00860064281801502c21094437884710da1bdc27b805f0bb6)) (q (ReplayFast.packedGroup 6 0x1bc1e8928b14de106c18f86c110aa215c419882f0246191c9f341238bb250fc1e58e05089226b2037c023007a004c1a086410d220a240068a731bbe1c3439e8885110e20cc41788250c8e4f9c2ec943f08da3812011d2d9023e08342c481bb01ca49ec98d806700ee58d40b74013823e019c03b8013041a00e2009c0230c7e008c2c382410025008e011806e820f0aa4342816080df047c03380770073161c29285d50b9e43b4b6b816e804709b4037802300ce01dc106812300720f2c1bf406f841a041a01cc20d00ce09c408f807702ce0a4413b80671546024c2c390b909be006496f852302da10fc6dc4023841a019c124401380ce00f403b801302460c3c03780670b0e05dc3254013807a019c03b81070522047c0b3835500ce008c04980110d12178403b8587046e053c15f80130d1e100c00c85232672117c7b080391e25041e01e810703e6019c00b41f380ce02dc1e7837e820f019c01e8587020e05b40bbd2df06b5041e033807702460d54055834d02ee00f40178271065e059c14987dd227e0f441ad8067061e0cbc19a8aa3083e09dc04981070bb607cc0084293869a019c03b816709fa21841e585db06fe2a8c04942918226048c07441c185220702141d0a10abe408a067d39d2c0e0464067926c84cb0c84132836e84f30634867830280df00740374275803207c2135c0190356147a132c0e5079a092a131c2b50cfd0986763817302d640f4b338fe284b30f1403d4257865604c42c7813c8493008c1ad422f89f63bc2116c55d0b6d08ae2ae850c843b15742d9420f8aba12620ffc55d093500562bd801483eb15f400a41f18afe00520f6c48d0029079e2cf801483cb168c00a41e38b5600520edc5a9002906160c2801483ab142400a41c98a1600520dcc585002906ae2c18014833b160400a418b8e1e3d2a0c3d23b04c9054e323826a82770eb417e40b5845602d208cc02f2af502561e280948103020414140e7a476039a078c00d0529034e0178256819b10bc0dc402b807a00aa061c02f21ed02ee324801c81231ccc04840b584ea08b2056c0830b290286b1986ac802f005cacb40258a8201da00bc02502da0afc00d8093004600bc1908017002a120c05080110d06111c9e140a1857e006c0498023004a05b42ed802f0642028434096a68143008c00d8093005e0c84012816d057e005c00a848327c216340e48821100e02ea012c2290cfa008c012822f009e5254011802f0036185400b82031f8a38941944025804600bc190801b012619f493482f7158e0aaa011c0230642006c0124023857e1aec050816d003600fc01140a18c8a0c8431d867d02261aec0c380110126178434382bf05ee100c00a80a11112529c2c680ad0a6e08ba056d0b30902137c8b340a190863fc203cc5e10e1a0b2424184fb10925804a578b7680df017c0784025803a0ca400e8249005e044c33d808f04060aac1c6822f004a510400a806f07820ef40ba83572b0e08da037c08f004a510400a802f003a092433d8203071a08bc15580930c8a05b42ed8113054a01bc11b871107aa0a4c6db834b26f901be047802528820054017801d049219ec101838d045e0aac049864502da176c089941902ea01e415f4025812600bc0898481004a01b62c681990c7e004200dc3250572006c190801d011e0ca469c96690782134c9f8817d067e030c04b9382803719dc15c86bb064a01b419480ad022606dc1aa82370e22006c00a833509fe08d405096790bda1a94351806f090202d4442873b0e7a16441e8872f0555028619a84ff046a0ae4727816d0d76004442080cc80db0c9435d867705720b0418993f702da01b420380e52aae02b45c582ab0116044c11a8261002101b619280a1027601b2050c2490142084c08940a1910a19dc15c8325036e535c050823680db006c00a8833103a034c036811281a74fdc0b6940703da59cc00840b590661aec19280b50226501c056801106524c249fb816c816b207400d801500db374417b405f803a0d6c1018589041a02d4b378b5109d20cca023c0770a8a0bda011c4df02264e9c42990dd10aa1fa42238db901263b3c11a804700be092419a97710045017e1e894d715b608da023c4df2d4e1b5c412401b8036108c33b961f008e13fc01e82b900be1fcc036832880bf054c044811902da17b410e80108037006c023819c8037046401e80d30316006c037805f09261f1a0c5c2b90dea17ccb19818a833b067411a811902da054c95186811d9d067633b86bb018a0ae437a85f303170f0c0c5887e82a705640a94179855205842c9916d2eee0dcc3409679012505661e6827682a700f415f4143811e4a6a0a0c5291fa1030e4a6830a80fb41f480c855f20fd00be324807d080e00bc061803d26c6013c0a0864503e2023c0ac816d002a1d3c049858d06d2170c0d5414180fa101c097c03d066d01f601e864900fa092409783cb03b504be324807d005e030c9b182e3009e0aec0f8808f02b2005404984fb03fd01f601780c3003a0cb2017c07d007a2d3c03e80c311220fb44e08207005e509436586cf026e1d343a8856d0de20794227841081af00f4194407d80fa030c131407d8c8a00f403e8649003a11ea061c00d007a030c15f80d707960b1a06bc00d0cc9030e06180d7009e0034322816d002e005404985db0906) (q (ReplayFast.packedGroup 6 0xefc41183d11116593a005c0a7000a002c049801b054e42e417e401b8126017c0b685db17920af45e486bb09fa1c3c0bc8885108e218445c90028017029c35d80050cee0ae496980c5078206dc37a835107d2005c02281fd04b100160538175003600140c682a70016024c33b82b9036e383417e400b865605ea002c01b02ea029c02f816d015600f400b800b0126176c0498005069a020c5e486851c1a0af2041c2a90906062c181400b807a005c05580a70b2205f40ba86770572020c69c966909021a049618823078a222c39d800b0e220044111955701cd020e00d803d002e02ac053817d078a020c15d80a925220bca041c083015a0fa2055c03d06aa005c1e2886281530dbc1778bc90125006e0ba801b054e4d8c5d982ce8037007404780a700be05b400d82e70156024c2ed80a9103e2084422938b054a4a641de80171e0e0d5c1b482b3044502ae2c8808f062234e4b348adb00221204340800b299e4b0a00dc0a70156024c0a183c5003502ae02f816d011e176c0548821108a0f149c595f3002d02a624192c31ba20bf2053c05f02da02ac0b080a7011e0c4404985db015202ec00b9299054a4e2c12b95ad027902ee00e80ee8153029c0c2814e814f04340dc80a9026e062405d80e903e2005426880a723f60f0417081bc81d30c2437b81d50392119412e80e88153043405d80ab02620c2409e808b003214d408b408b837202a495a808b03e20054a8c94bd2b8a0a0426885ef037a4914ba383c10de20b6431a828b0831043605d816100be05b408680930bb6120c0828189297e047401e8017069a095c09e837915cd043605d80ab05724b4c1e08351030e048205dc0ab061205f405d82b90bda039c3f980972a5647da05dc18502ea0584098805f02da024c05d814d027902ee0b0811706e208ba055c161021a06e40c2801100be05b40a781830176044c049823d01560554240827506e1053e00e808f0312048e83580e8821b04340498113003a050c090411380be05b40b08677002217640988309030602ec0898855106617f4933837082270ae404e86770d7e4674340831f00963c0a086c16100be120c055801d0312041601e80e9878a005a055c64d02da00442ec8183017608f48b3405f8c76017a03cc265078a1a140c4405f80f2017c32280ab007a005c9fb8093002208f41c185e1078a0624201807a81b728141c140d987860f040f59312815702ac03c40d589a6083a055c22927ee191402f8615047a024c2f080e51392393c9f282a501120d64329884d01562024a1140bb8306138409840ab85520a9c1668b1b02c1017e33e80ab026e499c0dc804f00be4f1a055c07900be549c9fb803d0c8a024c00b80ab00f102de241838281570e0c1e2863b0022178416a82230d060296b9f807a813f0a0c84f405fa656017c114407f89060dbc1b4925d10420d8c403884a80bf191403f858d007a4fdc049805f06de09a427d836880ff19f4933804f0442028203cc1b925bd01be341836e80bf00f400b82f10705011e0c281b903e901161e282e68047008c015c02b1de900fe15f82cd02c2029415e402380ce00f41ad801380ce039401f8277007e00f4033801701ca00ac0118013008a2724055804700ce039401f8023041203a400e809300fe017c0b692df0c76161c0ce801100f2027a02fc03f00ce007401180e5007a082403f8093139202ac00b85db00be5cfc059405f80ce024c2ed803f003a008c072803d0056082403f80e9139202ac1258017033a017c42488451112360cae485270165017e2ed863326020a942409311050a02ac27b86f7069a1c4441a826e808b039410480e9003a092c01e80170faa1f644228045012601fc0a9816d0bb618cc98082a50902120c988819d01560a141a6871109ee1b8a022c7d7102e1f5441b80e500262a8c27f80db013e08d40eb816c807f00f403383cd002d00ae033803d007e005c033803f01ca0564033803d00ee008c01583a5007e0114072801d0b1a017c104806f033a4b7c0b68093079a099407495c9110a22243b0834280df00f40338077004600ac1d2803f01ca011402f8093041200742c68483079a0994074807f0e224c545bf93ce80bf0d340098aa305de171c20f83d1008e1f443ed913f0aa20c12023d74929c50116072806e807f02ec033803f007a0c9402f403f8046019c01e80bb01aa00fc4d083cf016d00fe033803d01760c8401583a5046e0354023858d004601dc08980450b1208348d68629145e0f44049803f0c12450c44387df05ee053c89f8fdb0dbe0b147fd40bb80ce00f41ad802b074a008c033807701760f2c06c40bba35a0f44106858d01760d340a783cb0ebe50940d440bb87960412023c067004600f402389a106b5011e01e8067008e02ec1e8806702da00ac1d2858d00260f2c10b82c7035204141a691431e46221444488330fa61fa43b094e3088e137ca1f84af1e021b1205dc03d00ce008c8d6835a80df0f340554045807a019c1ad402b80ce00f4011918f06b6019c01e8077004600ac02280132606171c2e482ef0126182496f820704ca05b41e884071c6e379c8e08fd504fe0de40864045a31e00f4945835a80470a7419a803d00ce3bf41ad40138026008c01e8341076201bc01580bb008901be011803d00260d040068a730c821a441d88ddf0512) (ReplayFast.packedGroup 6 0x16340368055007e061202ac005003a009ca9a82b105b2012401d858d00be05b4005803d002e01140dc805480db16340058005007a005c02f816d0b1601140c2805583b61182024c01d004e0b6c0029267009d00ee3a78004804f002c002803d002e017c013803b009206141df86f10e990126017803d00921d4c38f806f002101260b6858d008b176c1e28223057601ec1a684830e2e2b9a01fc3c5057600dc225807e8077017c0b6800b0bb60074152865310921934002803d002e0f1411182bb00f65cfc3a0832f09f20d8c0a68036804f017c0b6800b0bb600f400b86810076009c0c2403b80be05b4005801d0d020ac4a9a864d000a00f400b83bf0de21d3c08c803b0372078c09b86ab05c20b7c9c380f502c60d4a01dc5db004f0f1411180a50575007602f816d0016176c002803d002e0f041de8175030a1bc43a7801b8e9a163434080da801700141098092800b00f400b801d00360f44005818502ea001407283c51872062200ec00501ca096200dc00b030a0014072801b09fa041403d401b800a0394005818502ea02bc02f816d003a0ef41a5835706f2006c16980928037176c41a881f110e438400d401d800a002c0c28175015e017c0b682a50572024c2ed806d109a2114411888921c20af40b087250551006e0b081070576535c166400b800a0394057805f02da002c00d83c128320efc15282b90696024c2ed806d109221144448379106a13f409e830300f6575c17f401b800a006c01f805f0b12039459a80af03d60f440058e95003a1bbc37986f707864bdc15282b521aa08b4022827b0efd0076002801b007e017c0b6858901ca2cd404985db015e16341e8800b1d2a0074013809d0076005c152806d00ee212442288131112012436c84fb0e7e045a024c231024e14541c1403f83d6039474a85890132159c2ce9187250601e410585c925ee59d426a8ed8803b0014072801b03d6002c057805f045a090c18e864a80370f44005800501ca3a54057805f02da006c024801d165e01dc01d803d0102024c02a844702c20aa401f8273063a0042040ce9505723c0c18d924680ab0014057801b003a039474a8b2f00be00ec01e807700920f4400585890c9a0154076808106ae0e1c121803f041e120c13040818c9a05b41e192f7054a0c7411e8c1a80f30d5c1da929105d1015600280e5007a01242c481bf00ea04dc0da82e105ca0f0c9238387273100ee2c48133049d007602f834f000a017c00580af02da00741ab83c325a60a9404985db29ea01b200ec00501ca0074105804900163a5402f92f70486058c37a83b500764d2c1078453032d007602483d1000a03942c4859d037a06ec08f805500f24bdc1af801c80f30224002805f001602bc0b6835701020f0c04982a50bb601b4424884d10262024b209169059d01b6329938b020d015602f834e8093001405e80d1040a0014057930e803b0de4002805f0016039474a816d06760074969827d1e060d2c00b868101de1cf444287d3102221841b385fb2c820da200ec00b06760de400280e5015e017c0b680930bb600741a5835110c2005c4428265078a4bec0c4401d80be05b404985db00160cec1bc8005015e03941e182a5007a005c00e8653288e212409e87410239007603c809280370f440058005015e039474a858900be1bbc37986f707864b4c15282b5003a592c10292b30b3a046c7b9801b08ca094402281c30c6a0a2c087401d8dee4b4c1e182a50de61bbc1e88005015e039402f92f7003a070c282804500921a04956404982da024c1a790e2808b024c0b68011047a055c1ba944710620dc4643401d80161bdc00280e51d2a0f0c15a8589003a0b8409b401d8b1206fc7b981110455006e21c81fe801700140728e950b12002c00e81bf0036011c021825f002a58f499896bd0dde1bdc21183072a323b6200dc00501ca3a542c4801d037a0114105801a808b16241e083bf05621bdc92981e70029007600280e51d2a162404c8097003a079c02281e500a90116002858901ca3a5404c801d012e006a00ec043002a0754232401b800a039474a800b002e162459a81e71eaa006c077400b8b120d44835829b004e0f0c23282b103aa07c400a81ed03d6494cacc92b0800b002c049800503720614053801d011e0efc37b81f1002a1204036401d80be05b400580930bb600140dc8185014e0074a5f9071008a0f44041804703e216348ed84f70dee07540e4937f07861194152825d288e005c1a680488107011400281850372007495a8087248a134412f9582808b00740058093000a06e40c280a72a6a0efc37b81f1002a022c240858d0332004200ec0050372061409b801d07820efc17086f7037a07c400a84d123f5007600580050372061405383d100360b841da81bd1d62077400e88d7008d0076049848116ee004439182672b52125a00dc3d1012606e40c283c30dee1bc437a835703e20054240951901b246045bb83170c6a0042005c00503720bba002c0050016006c15c8ef325a60f0404386f506a2023c1f4836e80370014053805f02da024c00d801d011e41ac00b8f07016e41ac00b83c1054a50642ed8123204e088c16180368037017c0b6809300160014053818d0552120c00d80fb06ae0f0c1529027109a208c13c401b8552120c02f816d0bb6020c370834b277a)))) (q (q (ReplayFast.packedGroup 6 0x5a623b816b1fe9011e0238e8e819f005c23585b10a0a147201fc0cf007e05a418040cf82d23ff202ec05d05e900160678004801b0034002418b850e001204ac05d012906260cd8004830f0174565418380ba06ba0c0c05d2c7d05ee02e82d682f3017494840f1800a017407841778c4a001205ac05d016905c602e86b681a7034c002416d9c9200120b3c05d14c5058e68e800482c301743df415b80ba090a0acc05d2c89055e02e963a82a701745b3415180ba2e420a7c05d2a51053602e8150829750b4002414380ba1daa09ec05d2d7504d687d80048267017474a413180ba4e82097c05d2b51049e02e92ea82470174a584121833e001208eca8f0009046e02e8b4e822f01745884113a73a0012088d3dd0009043e3958004821b1c7400241078e320012082c05d19ed03ee02e8d0881ef0174633407b80ba01ea01bc05d006d03be02e8cba81db017465e40e980ba3302073c05d0809039602e821881c3017410840db80ba085206cc05d1405035e02e8a0c81ab017450940d180ba282a064c05d142d031602e8bf68187017468840bb80ba283a05bc05d1a0102ce02e8d0a815f017463840ad80ba31ca055c05d16c902a602e8b68814f017467d40a180ba343a049c00500ea024c32082a11452396403f84771f49024e04982a100e9024e002805d014e3e4472c80e3001a01d41d480931eee05ac14586411f1a028406482431f35029e14e80748127017403a92032d9647947c480931f56174c7cd85bd1b99029602e8348814311f423b8fa10b623e9204fc05d029501de02e807707aa2fdc5f98bdb17e1026602e92f6812f0174938409382e605c47c4409182e239ba047c05d006e0f545ea408b80ba090c6be403b802e006401d826a8113017429e82ab19f633d42208c6d19ee378c3888687069a176429391d6810f290407596e9148901d600290fb0046021c84c847708de3b24848807501360a7c7a98649051a0a6432d90790012412402090a2810f008c04387c51d91021e011847d26724242041c4e31a990206a3c82b5077901fe00b9339086901e660384df18ad01de5ee8be117b62f7a038c72d000901be1d48004802b16342c881b9002901b6323800480cf3b94770855f1cf5017eaf88a56805700ac73f405d80ce001202cc18503e101560c283be80a70f1462b4051801250a429588ac806700ccadc8a5a8067165c019404d802e4814afd851e8067164451c4017800a191c00b402788de1132011c6410009005e00b858b03de001200bc017000a008c377872d0a0a161c01084eb009900863248004802f00142c3851725ca5b1c90a8021006610ac00b80510532009a028c005002e5b1c972851700424854019842b0b0e1ccc07b80278c922d0200bc5170042162c00281ab0a36161c21f8067007a0ea410a86470542190400b816f000e0f34123402382921474a078521004e008a026c005054219042674023800a00f432080231cb62ed2013c0710009008e76c828f08cd008600295670b0e00840138521009a008c3208466804f559c2c38057004e0e2c2754027800a559c02e80572a760144013829d0e59013e85f84771dd5009e002871b0e564ce4707402380b601640298ed90ee654ea00bc00508ae5b1c0ad803d0e3a008c1c4872c802300142c380670022052476c80192e823a2c00940118b0e4b7c01e8011000a161c033800d2e820c8c13580132a521f94718856b0459004e002800d0baa5b3400d40118b0e1bbc6a2400b83d608b2002c03d0022001401e8016800b0f3401380050016004c013400b8016035a013c03d004e0d6a024d26d056e3e02023c4772089011674784731d19010e04f8d9f08ea426c810855f212d00fe07585972d6d0016002825b0a7a02ca00ac185002900ee9fa851c805f077c10e402b9dd2157c7754025804a0dec720402588e611dc722401d803a40a423f8e7a803b11cc00e40238342359a008c01106b5007623b8e7e802300441e58023084e009400e401b8036173a011c03d000a008c19b40278796004200ec03d05ed006e5a8822c80230014097802b000a04d2005c12f000b00140089487030a05d4390835701420fec02f816d0016176c01e80170036549a008c487000a007400883ff07fa0fb402f803d0b12169401d802703224ca404b81bd03020ee41db85a52652025c2c487470e9200bc12a831905d25cf4325860b1ba900ee2d2803d06ba494a013c005003a017c1fe83ff002200f42d28589005e432c99480971ed6302c0de8139076e192c1198cf280230044002805f004e162401d851d0dde1bdcb1981b28077162497280c303650046002803d002e017c0138203065e00741ff83fd07da05b4005864d0322013c3a5868101aa058c01d820b24a638ec35584d700220e0c1648849100600fc21f943e807f3d3404c8e0905c21d5201dc005003a0fb40b18077004e013c3a58589007a080c02f85d1099a0d3c22980e101224c6c7ef4027800a00741f6800b0c9a00f400b802f00be009c01d818503720054023804303aa021c23284972b52167201dc16d070a120c1e282d505ce00dc27d844b109620144018813205a0d9428a4027800a00741f6805f02da002c01e801704a601141e283630b1e01ea00ec00505e254d402f816d0016001401e8017005e0074158802705b60b6410180490076) (q (ReplayFast.packedGroup 6 0x7e14e8008803b0a5c00440018002005ca294001801245fc01e85192cce005cb6381b1189a35140c781a503e2000407e8069030e06540788205003a0a5c36692730fca0b742588015001201bc073801f005638d475a80670b725b9c0208ea302823abc0a38e7480833ad40338ed72dce01047318e4d00fa3afc1be8fb88083037496281fb0ff21dbc8f78ea100e24dda015cebb1d363b4c7558e43159239b200fc477003e01048348f5b1fe642ac015904e803f11dc03a8f1f201a3ebc168801e8083157c7fb905320da3d7c857802b821205ac1be80b0803b1b4410d8111014a056c16d83c08003002400a829d00010056145800880030084004801722fe146401e8d45189a06c409b8297034a07c40c793f52cce5b9c02d8111010200540068f090ad6002c11684b10056009423f80df00525b9c75a802f003a11cc0e7800109663b82017c4731d320b4475c402b8056042c0178ebd1d5a3a7477680411c8900be23b810a8057008c0c7802b01d600b40128545111d00b67618ee280570c04012801d24921e743ba801f1d7a47bc74e401f82d6223a00ac1f1025e005400f816d24da048200fc02f009e00b401540158012008c087803d022210c40bf81f12d8e4b9421f81cd02520b0424e82e9076a0014014802f0106007c02780150346350c0358064810331340d8917f023e008c09d8081030204bc35984230cbe28741658b74810300340bb40759cee11dc80d40478b2229e2022c045008d01860068060805f04bc01740719d3214a42968e9f237a3982031c15b01ce0ee418d933b0ce10186024811280a7138c26e80e880a30f1406b403b878a0322013c0eb14762f6c520400380060f641ee80f680130444010800900ea13ac004807500425b340ae805100a60a34004807501f2009c03d803b0046008409a80a1015e0184277815b09963f9a028c053051a002403a80f9004e01ec0119005004213bc26684cb00a101862c68597033a173a029c02700f6014c004803b00da008c09a812d0176035c03180c8804f008409a80270262002403a815b09dd009e00480750076008c8028071004e0184876908720ea103481c4061801201d401d8021007a5b340304071801201d401d8021007a03fc27596cd09de2d4414f858902ba04b4b8a406182ba04b40fc40538102008c010803d00a6008401e80710042002403a8023200a018403680891ab6366c22484532119022629b854514610186010803d00c201c622f815680c3005c03886ef0a3a002403a8023200a00ec81d806102e643b47624061826a00f403083c50103008403d854501a9019605383d5193501761e28102803f007c0bd84e31bf60f546524055878a0342005c15b0015007e05984e30209002608884db007601b40118021026a00f402a813f2672007c239847f0b823b1414f828d20ee0024032805d089a060c84d81cb0102056c907909c81030ebc11c405d811201ea02ac11109b600ec011813508f211cc84684692462056c2e980548077044401d405588e6423426b84d5212642542dd8440807700ec09781350076056c02e803b029e162402a80c100da008409a9553010201d42e6847308fe1354846809b1d89020687c84cd08a6425202ec1350076056c02a802108de11e4aa9807521f21334264909b213a1ce48444055822200ec02a813502b601c437880c1029a0efa02ac0170a3e1bbc0384043802e0fba01dc043145200ec09a816300e21bc4040805d0b121734116808b00a902060ee81d9077d01760118469008600ec03680e101ea5c62021c03b004611a4010813500ba020471491fb2406010c09880968087094c00b8075143a028c1df86f70a3a147c261917f0085028e0ec81a5027a0892040c017026a3c240b180710ad608b437881850131017600b803b026a00f406d81431e12058c038836100ba521201dc0210fc900c68fe80d2805b007423b855f217900a6014847f08e63b42014ced508ee42b200fc4732075004e0aa80c1017a00c4016801f004611ac05a8017005200840408675049a00ec22b96d30026045476c4081832202d2014c02100da028c0188029003e020401e811b006200a400f80810cfe062a051c0b50046030405e8031014602fc098800d01a649b401d40bf8062007c0149479005a04340378a54814702d401180bf026207a405140bf818202f4083800d01a6513462f40a3803e00a401692bd004202d400b81990182055405e83fb023a00641168f7f019613ac05140b5804202d405f8111026102fe0608031004611ac03691e91db2003427540b58062007c0149479016a089c1de40b5806200a400f80810046066401e8155017a02fc0168119016a4494151810f00de07440af814502de08ac0e3821f022d0466083813502320a2c43d419981fe0304018802308d60a74707404588fe0112041c0830881013e027847f08e63b920c8c017026d055607e80f5018200c400f84631db201b422b413b80da00840498ed90d02055409d8177807a1e6400b94fb004605dc09f856b0cb61364116814d03e104ee76c843f0d02008c0b8813b008e064403d8a4103ee364a0cbc6810275055676c843f001a008c0cb813b8276066429e8a5302aa29420ccc0eb02aa28ea09dc5570a8a04ec0aa80ea832f00340c88a410aae364a0c8c5450a7a295a0c6c3c500f5) (ReplayFast.packedGroup 5 0x11c03180690942009200dd26d0222013400e801f00460024020806100620ee416585570a8a2e4a005c02109d60024011807f009e01b450e803300be065c0904003802e147c28286f70a4a01b403580030246115c0be805701ca0702001c06b031e005c28f85050a0e1bdc292843f04d6008c03f8111009a007400f802100da002400680030016173c784820509b613bc16e809908ae12c40ad81a7006a009c0218e4d00360be40718073048a1d9c2cc81d30ee20e548f78fc880373ad400d83950a5638ca013c0271489006e00696e71c9a01c416880dd110647bc3b781fb07a60f64500400b807a001c006818f002e147c28286f704d61494011807f0222013400e8015003e008403680090b1a002cb1883bf077a006c0d389f500b643e4012802902ce115c01a802f005600b4043402f80ba08ec447402badce00ac0178eb5094212cc06c83d313e5000e0358039000501a67ba802a80c7024c0b28090807315140c640038072005c28f86f7022200341028099034e05d427b8525087e09ac026801d002a007c011802100da002401e8063084657dc17489e9006a0ac41dc92531ca212c400184db00ee314c7788c0e800704440268009002e147c37b800d0072081404c81a7003a007c03182e90772394401e842313d2008401182c102ea063c27b8525087e09ac03f806d1e120094037858d01be01d403c808d151a04ac2f0876f109e000a031c0170a3e1bdc088800d0072081404c92670a0a1bcc292843f04d6008c03f804d004201b4004803d00c63c24045822d09b200a4037807500fa315c0348c2c80fb003403a8f090b1a00f40a9803d15b201e203ac03d0cce318a037c03d00ee0492031c43f09b619fc0318e5100ee049a035c02300fe002401e806b0023004408d406b802e147c283826b004601fc088804d0042002401e80db02de01ac1b096d323da0624019804e80d70444026800901b605bc00b852504d6008c010806d007a001c06d843f143a13ac7d68193048d014e02980ef09be029a034c45f00962a1c8604067804601fc00480011db1010e01185c900862e0c26480ce80cb161c2ea405d88fe5bf2025c06500960444343802100b90196025868702220084056404b807a012c032868700420312025c3c70d021a1c3448065007a0ddc39b89e9012a019c0108677012a23dcb3482b92546027437a920702c20c34025406782a219cc1019267055615245964065878a0f2c1bb86890d0e1cdc3408021003a030c05484ff2cd24a8c15c81790dea5d42014c0090051016e04280230cb60c546a8817106d6381cac7814e808f011c5e0400985420022020c10f0011))) (q (ReplayFast.packedGroup 4 0xe000800300460024088806d0042001c2a88c17183a023c002885a801300041ce8551000d001600081ac80070004003958d055600342a88c20800300240368021004601fc00080b9018e04cc00684f325ca3b62000c02300fe0084004803d000600040028041064608fa002c0010006008c03f806d0012005c02081151db23134066800b001e01649338f81009200140be814a801f002c004802300fe000408a8ed90082000c03683310272115c2188067008a0334626926702220134b73801f0042005c1da83b7244607ac0f8867124da19fc25882c10022078472e800f2de20bec0e28239040205a48c88eb3286a0ab2008c03d000e0f1403d853d01a1002e004802300fe000408a8ed9000601b40338045189a047c088804d002a008401e8253009e002c09d8121007e00ca005c1cd078a014a000c003003a0054010806d00020524005926708663dcc43d826280170024011807f007a0042000c02300fe000c0058021002e00040328b5109dd002e006803d002e010405e80c11efe08b400c81490002019419180f324ce06149c340038012005c1358003017a0304009953f001600341168f7e801709ac06080170a3e141499d852500ae02f421f802300fe0444026801d002a007c010800924da13ac027810101b64a0c005801b0262) (q (ReplayFast.packedGroup 2 0x8c0008007006e00240058449000a000c07680a109be007c00e8db9079603ec27f80aa801700140108023016500260008037001a00142a480230209001e0028023016d00160108003000a15442a48159000e00ec0068054800f00142a8806d00a2012c38684490bb250fc5ed883108e60c9a002c001013d) (ReplayFast.packedGroup 0 0xf40368003078a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35597 : (runProg 6 (evenMask 217) (s35597,get4 s35597 0) p35597).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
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
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h64 h76 h84 h93 h100 h102 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u108 := (R u44 Z2242 44)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35597 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3671,Z7295,(R u1 Z3 1)⟩,⟨Z784,(R Z4812 u76 76),Z784,Z784⟩,⟨Z1597,(R Z5365 u102 102),Z1597,Z1597⟩,⟨(R (R Z2584 u52 52) u58 58),Z5871,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,Z7705,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z4933,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1871,Z5468,Z1871,Z1871⟩,⟨Z2825,Z6779,Z2825,Z2825⟩⟩,⟨⟨Z386,Z4319,Z386,Z386⟩,⟨(R u7 Z1145 7),Z5032,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2102 57),Z5638,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6893,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u93 Z631 93),Z4666,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1363 u28 28),(R Z5268 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2377 126),Z5788,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,Z7063,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3738,(R Z7355 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z817 1),(R (R Z4854 u76 76) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5381,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u116 Z2640 116),Z6246,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4042 u76 76),(R Z7760 u28 28),(R Z297 u102 102)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4951,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1928,Z5497,Z1928,Z1928⟩,⟨Z2862,Z6805,Z2862,Z2862⟩⟩,⟨⟨Z450,Z4443,Z450,Z450⟩,⟨Z1197,Z5054,Z1197,Z1197⟩,⟨(R Z2186 u108 108),(R Z5713 u102 102),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u121 Z3057 121),Z6926,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4735 u76 76),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u84 Z1422 84),Z5285,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2430,(R Z5807 u107 107),Z2430,Z2430⟩,⟨Z3455,Z7147,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3787,Z7461,(R u1 Z41 1)⟩,⟨(R Z887 u20 20),(R (R Z4873 u76 76) u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1714 36),Z5397,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6724,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4119,Z7826,(R u71 Z322 71)⟩,⟨Z1076,Z4983,Z1076,Z1076⟩,⟨(R u7 Z1995 7),(R Z5605 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6839 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4554 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1225 84),Z5209,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u44 Z2249 44),(R Z5737 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6979,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4773 u76 76) u102 102),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5302,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u44 Z2472 44),Z5825,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3524,Z7201,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3835,(R Z7592 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,(R Z4892 u76 76),Z909,Z909⟩,⟨Z1791,Z5415,Z1791,Z1791⟩,⟨Z2755,Z6750,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z4262,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1112,Z5014,Z1112,Z1112⟩,⟨Z2044,(R Z5621 u107 107),Z2044,Z2044⟩,⟨(R u57 Z2947 57),Z6863,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z547,(R Z4607 u107 107),Z547,Z547⟩,⟨Z1288,Z5240,Z1288,Z1288⟩,⟨Z2313,Z5761,Z2313,Z2313⟩,⟨Z3335,Z7021,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z742 71),(R Z4791 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1577 u29 29),Z5324,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u57 Z2518 57),Z5848,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R Z7250 u28 28),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3677,Z7301,(R u1 Z7 1)⟩,⟨Z798,(R Z4830 u76 76),Z798,Z798⟩,⟨(R u30 Z1608 30),(R Z5369 u102 102),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2596,Z5998,Z2596,Z2596⟩⟩,⟨⟨Z247,Z3884,(R Z7734 u28 28),Z247⟩,⟨(R u84 Z1004 84),Z4937,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1894,(R Z5474 u107 107),Z1894,Z1894⟩,⟨Z2836,Z6784,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z398 1),Z4347,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5038,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2126 121),Z5643,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3021 57),Z6898,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4683,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1370,Z5273,Z1370,Z1370⟩,⟨(R u126 Z2390 126),(R Z5794 u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7077,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3757,Z7378,(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4861 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1680,(R Z5385 u107 107),Z1680,Z1680⟩,⟨(R u116 Z2646 116),Z6602,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u7 Z305 7),Z4058,Z7773,(R u7 Z305 7)⟩,⟨(R Z1044 u29 29),(R Z4957 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1947 u54 54),Z5502,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2866,Z6811,Z2866,Z2866⟩⟩,⟨⟨Z459,Z4461,Z459,Z459⟩,⟨(R Z1207 u20 20),Z5195,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u44 Z2194 44),(R (R Z5718 u102 102) u107 107),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6938,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z682,(R Z4741 u76 76),Z682,Z682⟩,⟨(R u84 Z1429 84),Z5289,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2441,(R Z5811 u107 107),Z2441,Z2441⟩,⟨Z3472,Z7158,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3805,(R Z7526 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z894 84),(R Z4877 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1726 36),Z5401,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6731,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4211 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u30 Z1081 30),Z4987,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2010 71),Z5609,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z2910 116),(R Z6843 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R Z492 u76 76),Z4564,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1232,Z5214,Z1232,Z1232⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5745 u102 102),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3257,Z6986,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),(R Z4777 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5307,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2489,Z5833,Z2489,Z2489⟩,⟨Z3547,Z7212,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3841,Z7612,(R u71 (R u65 Z115 65) 71)⟩,⟨Z935,(R Z4901 u76 76),Z935,Z935⟩,⟨(R (R Z1816 u100 100) u107 107),Z5433,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2766 u125 125),Z6756,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4279 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1123 u94 94),Z5018,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2076,Z5625,Z2076,Z2076⟩,⟨(R u121 Z2952 121),Z6869,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4623,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1317,Z5244,Z1317,Z1317⟩,⟨(R (R Z2320 u46 46) u61 61),Z5769,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,Z7035,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),(R Z4795 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u93 Z1581 93),Z5342,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2541 121),Z5852,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3620,(R Z7256 u28 28),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z7322 u28 28),(R u1 Z14 1)⟩,⟨(R Z805 u76 76),(R Z4834 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1637,(R Z5373 u107 107),Z1637,Z1637⟩,⟨Z2605,Z6030,Z2605,Z2605⟩⟩,⟨⟨Z270,(R Z3974 u76 76),(R Z7743 u28 28),Z270⟩,⟨(R u84 Z1008 84),(R Z4943 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1911,(R Z5480 u107 107),Z1911,Z1911⟩,⟨Z2848,Z6792,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R Z4427 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),Z5043,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2140 44),Z5647,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u57 Z3031 57),Z6906,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,Z4711,Z653,Z653⟩,⟨Z1379,(R Z5277 u107 107),Z1379,Z1379⟩,⟨Z2404,(R Z5798 u107 107),Z2404,Z2404⟩,⟨Z3425,Z7123,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,Z7416,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),(R Z4865 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1695 65),(R Z5389 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2656,Z6713,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z314 7),Z4071,Z7790,(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),Z4961,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1977,Z5507,Z1977,Z1977⟩,⟨Z2873,Z6818,Z2873,Z2873⟩⟩,⟨⟨Z472,(R (R Z4519 u102 102) u107 107),Z472,Z472⟩,⟨(R u84 Z1213 84),Z5200,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2207,(R (R Z5723 u102 102) u107 107),Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z6951,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z689,(R Z4746 u76 76),Z689,Z689⟩,⟨(R u84 Z1438 84),Z5293,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2450 u107 107),(R Z5816 u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3500,Z7185,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3824,Z7547,(R u65 Z65 65)⟩,⟨(R u84 Z901 84),(R Z4883 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1758,Z5406,Z1758,Z1758⟩,⟨(R (R Z2740 u54 54) u61 61),Z6739,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z4227,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1088,(R Z5002 u102 102),Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5613,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2920,Z6849,Z2920,Z2920⟩⟩,⟨⟨Z514,Z4576,Z514,Z514⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5218,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u44 (R u36 Z2257 36) 44),(R Z5753 u107 107),(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z6995 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4781 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,Z5312,Z1553,Z1553⟩,⟨(R Z2504 u128 128),Z5839,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3563,Z7224,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z141,Z3860,Z7636,Z141⟩,⟨Z943,Z4922,Z943,Z943⟩,⟨(R u36 Z1822 36),Z5438,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R Z2771 u125 125),Z6763,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4291,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),(R Z5023 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2080 u102 102),Z5629,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u121 Z2957 121),Z6885,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4635,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1337 u94 94),(R (R Z5259 u102 102) u107 107),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2332,Z5773,Z2332,Z2332⟩,⟨Z3373,Z7045,Z3373,Z3373⟩⟩,⟨⟨Z770,(R Z4800 u76 76),Z770,Z770⟩,⟨Z1586,Z5346,Z1586,Z1586⟩,⟨(R u121 Z2548 121),Z5860,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,Z7267,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3719,Z7344,(R u65 Z19 65)⟩,⟨(R Z809 u76 76),(R (R Z4849 u76 76) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1653 u94 94),Z5377,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2632,Z6122,Z2632,Z2632⟩⟩,⟨⟨Z290,(R Z4022 u76 76),(R Z7749 u28 28),Z290⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4947,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1921 u102 102),Z5489,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2855,Z6799,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z430 65),(R Z4435 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5048,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2171,Z5652,Z2171,Z2171⟩,⟨(R u121 Z3045 121),Z6920,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4727,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1391,(R Z5281 u107 107),Z1391,Z1391⟩,⟨Z2414,(R Z5802 u107 107),Z2414,Z2414⟩,⟨Z3443,(R Z7136 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3782,(R Z7445 u28 28),(R u1 Z37 1)⟩,⟨Z873,(R (R Z4869 u76 76) u107 107),Z873,Z873⟩,⟨(R u65 Z1703 65),Z5393,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2694 116),Z6717,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4107,Z7809,(R u71 Z318 71)⟩,⟨(R u93 Z1058 93),Z4965,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1987 7),(R Z5600 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2877,Z6832,Z2877,Z2877⟩⟩,⟨⟨Z484,(R Z4539 u102 102),Z484,Z484⟩,⟨(R u84 Z1221 84),Z5204,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u44 Z2245 44),(R Z5732 u102 102),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3231,Z6973,Z3231,Z3231⟩⟩,⟨⟨(R Z699 u94 94),(R Z4750 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u93 Z1487 93),Z5297,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2454,Z5820,Z2454,Z2454⟩,⟨Z3506,(R Z7192 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R Z7588 u28 28),(R u65 Z69 65)⟩,⟨(R u84 Z905 84),(R Z4887 u76 76),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1762 u100 100),Z5410,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2745 u61 61),Z6743,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4243,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1105,(R Z5008 u102 102),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z5617 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4594 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u121 Z1276 121),(R Z5236 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2261 44),(R Z5757 u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3321,Z7009,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),(R Z4786 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1563,Z5319,Z1563,Z1563⟩,⟨(R u57 Z2509 57),Z5844,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,Z7245,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R Z7692 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z948 84),(R Z4928 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5457 u102 102),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u126 Z2809 126),(R Z6769 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4305,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5027 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),Z5634,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6889,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z621,Z4651,Z621,Z621⟩,⟨Z1353,(R Z5264 u102 102),Z1353,Z1353⟩,⟨(R Z2342 u125 125),Z5784,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7050,Z3382,Z3382⟩⟩,⟨⟨Z779,(R Z4806 u76 76),Z779,Z779⟩,⟨(R u93 Z1591 93),Z5350,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2560,Z5866,Z2560,Z2560⟩,⟨Z3651,Z7278,Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R Z7297 u28 28),(R u1 Z4 1)⟩,⟨Z787,(R (R Z4827 u76 76) u102 102),Z787,Z787⟩,⟨Z1598,(R Z5366 u102 102),Z1598,Z1598⟩,⟨(R (R Z2585 u54 54) u58 58),Z5872,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,Z7713,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4934,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1879,Z5471,Z1879,Z1879⟩,⟨Z2826,Z6780,Z2826,Z2826⟩⟩,⟨⟨Z387,(R Z4327 u102 102),Z387,Z387⟩,⟨(R u7 Z1146 7),Z5033,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2115 121),Z5639,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3018,Z6894,Z3018,Z3018⟩⟩,⟨⟨Z632,Z4667,Z632,Z632⟩,⟨(R Z1364 u28 28),Z5269,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2380 126),(R Z5790 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R Z7072 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3739,(R Z7357 u28 28),(R u65 Z25 65)⟩,⟨(R u1 Z819 1),(R (R Z4856 u76 76) u102 102),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1663 1),(R Z5382 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2642 116),Z6270,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4043 u76 76),(R Z7762 u28 28),(R Z298 u102 102)⟩,⟨(R u84 Z1017 84),Z4953,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1931,Z5498,Z1931,Z1931⟩,⟨Z2863,Z6807,Z2863,Z2863⟩⟩,⟨⟨Z452,Z4447,Z452,Z452⟩,⟨Z1198,Z5055,Z1198,Z1198⟩,⟨Z2187,(R Z5714 u102 102),Z2187,Z2187⟩,⟨(R u121 Z3059 121),Z6927,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z674 u46 46),(R Z4736 u76 76),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1424,Z5286,Z1424,Z1424⟩,⟨Z2431,(R Z5808 u107 107),Z2431,Z2431⟩,⟨Z3458,Z7149,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3789,Z7463,(R u1 Z42 1)⟩,⟨(R Z890 u20 20),(R (R Z4874 u76 76) u107 107),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1718,Z5398,Z1718,Z1718⟩,⟨(R u116 Z2703 116),Z6725,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4191,Z7834,(R u71 Z324 71)⟩,⟨Z1077,Z4984,Z1077,Z1077⟩,⟨(R u7 Z1996 7),(R Z5606 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6840 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4559,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u84 Z1226 84),(R Z5211 u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u44 (R u36 Z2250 36) 44),(R Z5738 u102 102),(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3254,Z6981,Z3254,Z3254⟩⟩,⟨⟨Z705,(R Z4774 u76 76),Z705,Z705⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5303,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5826,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3528,Z7203,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3837,(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,(R Z4893 u76 76),Z910,Z910⟩,⟨(R (R Z1813 u100 100) u107 107),Z5416,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2757,Z6753,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z4263,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1114,Z5015,Z1114,Z1114⟩,⟨(R u36 Z2047 36),(R Z5622 u107 107),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6864,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z548,(R Z4611 u107 107),Z548,Z548⟩,⟨(R u30 Z1293 30),Z5241,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5762,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3339,Z7022,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z745 71),(R Z4792 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1578,Z5325,Z1578,Z1578⟩,⟨(R u57 Z2524 57),Z5849,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,(R Z7251 u28 28),Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3679,Z7302,(R u1 Z9 1)⟩,⟨Z799,(R Z4831 u76 76),Z799,Z799⟩,⟨(R u30 Z1609 30),(R Z5370 u102 102),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2598 116),Z6002,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z267,Z3885,(R Z7738 u28 28),Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4939,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1897,(R Z5475 u107 107),Z1897,Z1897⟩,⟨Z2837,Z6785,Z2837,Z2837⟩⟩,⟨⟨(R u65 Z415 65),Z4355,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),Z5040,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2128 121),Z5644,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z644 93),Z4687,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1372,Z5274,Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z5795 u107 107),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3418,(R Z7097 u28 28),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3761,Z7383,(R u65 Z30 65)⟩,⟨(R u65 Z849 65),(R Z4862 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1689 65),(R Z5386 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2647 116),Z6634,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4059,Z7776,(R u7 Z306 7)⟩,⟨Z1046,Z4958,Z1046,Z1046⟩,⟨(R (R Z1948 u46 46) u54 54),Z5503,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2868,Z6812,Z2868,Z2868⟩⟩,⟨⟨Z461,Z4463,Z461,Z461⟩,⟨(R u84 Z1209 84),(R Z5197 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u44 Z2196 44),(R (R Z5719 u102 102) u107 107),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u116 Z3106 116),Z6939,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z683,(R (R Z4742 u76 76) u107 107),Z683,Z683⟩,⟨(R u84 Z1431 84),Z5290,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2443,(R Z5812 u107 107),Z2443,Z2443⟩,⟨Z3489,Z7164,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3806,Z7539,(R u65 Z62 65)⟩,⟨Z895,(R Z4880 u76 76),Z895,Z895⟩,⟨Z1729,Z5402,Z1729,Z1729⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6732,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z328 71),Z4215,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,Z4988,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z5610,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u116 Z2911 116),(R Z6845 u28 28),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z493,Z4567,Z493,Z493⟩,⟨Z1235,Z5215,Z1235,Z1235⟩,⟨(R u44 Z2254 44),(R Z5750 u102 102),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6992 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4778 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5308,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2495,Z5835,Z2495,Z2495⟩,⟨Z3548,(R Z7217 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,Z7613,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z938 u20 20),(R Z4902 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),(R Z5434 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2767 u125 125),Z6757,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4283,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z5019,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2077 u100 100) u102 102),Z5626,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u121 Z2953 121),Z6875,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4625,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1322,Z5245,Z1322,Z1322⟩,⟨Z2323,Z5770,Z2323,Z2323⟩,⟨Z3355,Z7038,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),(R Z4796 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1582 93),(R Z5343 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2542 121),Z5855,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3627,Z7258,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7337,(R u1 Z15 1)⟩,⟨(R Z806 u76 76),(R Z4835 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1638,Z5374,Z1638,Z1638⟩,⟨Z2611,Z6038,Z2611,Z2611⟩⟩,⟨⟨Z272,(R Z3975 u76 76),(R Z7745 u28 28),Z272⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4944,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1914,Z5482,Z1914,Z1914⟩,⟨Z2852,Z6794,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z424 65),Z4429,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5045,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2151 44),Z5648,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3032 57),Z6910,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,Z4715,Z654,Z654⟩,⟨Z1386,(R Z5278 u107 107),Z1386,Z1386⟩,⟨Z2407,(R Z5799 u107 107),Z2407,Z2407⟩,⟨Z3427,(R Z7129 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,Z7427,(R u65 Z34 65)⟩,⟨Z859,(R Z4866 u76 76),Z859,Z859⟩,⟨(R u65 Z1698 65),Z5390,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2658,Z6714,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z315 7),(R Z4079 u102 102),Z7798,(R u7 Z315 7)⟩,⟨Z1053,Z4962,Z1053,Z1053⟩,⟨(R u7 Z1981 7),Z5508,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2874,Z6824,Z2874,Z2874⟩⟩,⟨⟨Z473,(R Z4523 u102 102),Z473,Z473⟩,⟨Z1217,Z5201,Z1217,Z1217⟩,⟨Z2215,(R (R Z5724 u102 102) u107 107),Z2215,Z2215⟩,⟨(R u126 Z3207 126),(R Z6961 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z691,(R Z4747 u76 76),Z691,Z691⟩,⟨(R Z1443 u76 76),Z5294,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2451,Z5817,Z2451,Z2451⟩,⟨Z3501,Z7188,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3826,Z7549,(R u65 Z66 65)⟩,⟨(R u84 Z902 84),(R Z4884 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5407,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6740,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z4228,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u30 Z1093 30),(R (R Z5003 u102 102) u107 107),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),Z5614,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2923 116),Z6850,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z515,Z4583,Z515,Z515⟩,⟨(R u121 Z1270 121),Z5219,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2258 44),(R Z5754 u107 107),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3263 u125 125),(R Z6996 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4782 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1559,(R Z5316 u102 102),Z1559,Z1559⟩,⟨(R (R Z2505 u108 108) u128 128),Z5841,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3564,Z7227,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3861,Z7668,(R Z162 u20 20)⟩,⟨(R u84 Z944 84),Z4924,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5440,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u126 Z2800 126),Z6764,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z364 71),Z4299,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5024 u107 107),Z1129,Z1129⟩,⟨(R Z2081 u100 100),Z5630,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u121 Z2961 121),Z6886,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u44 Z564 44),Z4639,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1339 u94 94),(R Z5260 u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2334,Z5776,Z2334,Z2334⟩,⟨Z3375,Z7046,Z3375,Z3375⟩⟩,⟨⟨Z771,(R (R Z4802 u76 76) u102 102),Z771,Z771⟩,⟨Z1588,Z5347,Z1588,Z1588⟩,⟨(R u121 Z2550 121),Z5862,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3645,Z7272,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7346,(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R (R Z4850 u76 76) u102 102) u107 107),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5378,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2634 u52 52),(R Z6130 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z294,(R Z4023 u76 76),(R Z7751 u28 28),Z294⟩,⟨(R u84 Z1013 84),Z4948,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u102 102),Z5491,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2856,Z6800,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z431 65),(R Z4436 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),Z5049,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2180,(R Z5709 u102 102),Z2180,Z2180⟩,⟨(R u121 Z3046 121),(R Z6922 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z663,Z4731,Z663,Z663⟩,⟨Z1392,(R Z5282 u107 107),Z1392,Z1392⟩,⟨Z2423,(R Z5804 u107 107),Z2423,Z2423⟩,⟨Z3445,Z7140,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3783,(R Z7446 u28 28),(R u1 Z38 1)⟩,⟨Z882,(R (R Z4870 u76 76) u107 107),Z882,Z882⟩,⟨(R u65 Z1704 65),Z5394,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6719,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4111,Z7811,(R u71 Z319 71)⟩,⟨(R u93 Z1064 93),(R Z4980 u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1990 7),(R Z5601 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2878,Z6833,Z2878,Z2878⟩⟩,⟨⟨Z485,(R Z4543 u102 102),Z485,Z485⟩,⟨Z1222,Z5205,Z1222,Z1222⟩,⟨(R u44 Z2246 44),(R Z5733 u102 102),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6975,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4768 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u93 Z1490 93),Z5298,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 Z2459 44),Z5821,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3517,Z7193,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R Z7589 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z906 84),(R Z4888 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1763 u102 102),Z5411,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2746,Z6745,Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),Z4247,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1106,(R Z5009 u102 102),Z1106,Z1106⟩,⟨Z2030,(R Z5618 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6858,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4595 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u121 Z1277 121),Z5237,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 (R u36 Z2262 36) 44),(R Z5758 u107 107),(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3325,Z7016,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4788 u76 76) u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1571,Z5320,Z1571,Z1571⟩,⟨(R u57 Z2512 57),Z5845,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,Z7247,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,Z7698,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z952 84),Z4929,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u36 Z1831 36),(R Z5462 u102 102),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u126 Z2813 126),Z6772,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4307,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1139 7),(R Z5028 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),Z5635,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6890,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z625 u29 29),Z4656,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1355,(R Z5265 u102 102),Z1355,Z1355⟩,⟨(R Z2344 u125 125),Z5785,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R Z7058 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z780,(R Z4807 u76 76),Z780,Z780⟩,⟨(R u93 Z1592 93),Z5351,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2570,Z5867,Z2570,Z2570⟩,⟨Z3663,Z7280,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,Z7299,(R u1 Z5 1)⟩,⟨Z788,(R Z4828 u76 76),Z788,Z788⟩,⟨Z1604,(R Z5367 u102 102),Z1604,Z1604⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z5958,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3882,Z7715,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z4935,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1883,Z5472,Z1883,Z1883⟩,⟨Z2827,Z6782,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z389 1),Z4331,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),Z5034,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),Z5641,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3019 57),Z6895,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4671,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1365 u28 28),Z5270,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2384 126),(R Z5792 u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3412,Z7074,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3754,Z7365,(R u65 Z27 65)⟩,⟨(R u1 Z823 1),(R (R Z4857 u76 76) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),(R Z5383 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2644 116),Z6318,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4044 u76 76),(R Z7767 u28 28),(R u7 Z302 7)⟩,⟨Z1023,(R Z4955 u102 102),Z1023,Z1023⟩,⟨Z1937,Z5500,Z1937,Z1937⟩,⟨Z2864,(R Z6808 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z453,Z4455,Z453,Z453⟩,⟨(R Z1203 u20 20),Z5056,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2188 u108 108),(R Z5715 u102 102),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3069 u107 107),Z6934,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z679,(R Z4738 u76 76),Z679,Z679⟩,⟨(R u84 Z1425 84),Z5287,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2435,(R Z5809 u107 107),Z2435,Z2435⟩,⟨Z3469,Z7153,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3801,Z7469,(R u1 Z43 1)⟩,⟨(R u84 Z891 84),(R (R Z4875 u76 76) u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1723 36),Z5399,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6726,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z325 71),Z4195,Z7847,(R u71 Z325 71)⟩,⟨(R u30 Z1078 30),Z4985,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1997 7),(R Z5607 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6841 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),Z4561,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1227 84),Z5212,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5741 u102 102),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3255,(R Z6982 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4775 u76 76) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5305,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2482,Z5827,Z2482,Z2482⟩,⟨Z3545,Z7204,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3839,(R Z7596 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z915,(R Z4896 u76 76),Z915,Z915⟩,⟨(R Z1814 u100 100),Z5417,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2758,(R Z6754 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),(R Z4271 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1118,Z5016,Z1118,Z1118⟩,⟨Z2054,(R Z5623 u107 107),Z2054,Z2054⟩,⟨(R u121 Z2949 121),Z6866,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4615 u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u30 Z1305 30),Z5242,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5766,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4793 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1579 u29 29),Z5326,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2535 121),Z5850,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3611,(R Z7252 u28 28),Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3696,Z7313,(R u1 Z12 1)⟩,⟨Z800,(R Z4832 u76 76),Z800,Z800⟩,⟨Z1614,(R Z5371 u102 102),Z1614,Z1614⟩,⟨(R u116 Z2599 116),Z6010,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z268,Z3898,(R Z7741 u28 28),Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4941 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1908,(R Z5478 u107 107),Z1908,Z1908⟩,⟨Z2838,Z6786,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z418 65),Z4359,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),Z5041,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2131 u107 107),Z5645,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3029 57),Z6903,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z647,Z4691,Z647,Z647⟩,⟨Z1373,Z5275,Z1373,Z1373⟩,⟨Z2401,(R Z5796 u107 107),Z2401,Z2401⟩,⟨Z3422,Z7102,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3762,Z7404,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),(R Z4863 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1692 65),(R Z5387 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),Z6642,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u7 Z309 7),Z4060,Z7777,(R u7 Z309 7)⟩,⟨(R Z1047 u29 29),Z4959,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5504,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2869,Z6813,Z2869,Z2869⟩⟩,⟨⟨Z462,Z4464,Z462,Z462⟩,⟨Z1210,Z5198,Z1210,Z1210⟩,⟨(R u44 Z2198 44),(R (R Z5721 u102 102) u107 107),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6940,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z685,(R Z4744 u76 76),Z685,Z685⟩,⟨Z1433,Z5291,Z1433,Z1433⟩,⟨(R Z2448 u107 107),(R Z5814 u107 107),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3491,Z7179,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3808,Z7543,(R u65 Z63 65)⟩,⟨Z897,(R Z4881 u76 76),Z897,Z897⟩,⟨Z1737,Z5403,Z1737,Z1737⟩,⟨Z2719,Z6733,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),(R Z4219 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 Z1084 30),Z4989,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2013 71),Z5611,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z2916 116),(R Z6847 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z499,Z4572,Z499,Z499⟩,⟨(R u57 Z1239 57),Z5216,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2255 44),(R Z5751 u102 102),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6993 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4779 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5309,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2501 u108 108) u128 128),Z5836,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3550,Z7220,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,Z7615,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z940 u20 20),(R Z4903 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u36 Z1819 36),Z5436,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2769 u125 125),Z6758,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z4284,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),Z5020,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R Z2078 u100 100) u102 102),Z5627,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u121 Z2955 121),Z6877,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,Z4627,Z557,Z557⟩,⟨Z1328,Z5246,Z1328,Z1328⟩,⟨Z2325,Z5771,Z2325,Z2325⟩,⟨Z3357,(R Z7043 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z758,(R Z4797 u76 76),Z758,Z758⟩,⟨(R u93 Z1583 93),Z5344,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2544 121),Z5858,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,Z7262,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z7338,(R u1 Z17 1)⟩,⟨(R Z807 u76 76),(R Z4836 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1640,Z5375,Z1640,Z1640⟩,⟨Z2613,Z6054,Z2613,Z2613⟩⟩,⟨⟨Z285,(R Z4010 u76 76),(R Z7747 u28 28),Z285⟩,⟨(R u84 Z1010 84),Z4945,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1919 u102 102),Z5484,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2853,Z6795,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z427 65),Z4431,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),Z5046,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5649,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3033 57),Z6911,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z657,Z4719,Z657,Z657⟩,⟨Z1388,(R Z5279 u107 107),Z1388,Z1388⟩,⟨Z2411,(R Z5800 u107 107),Z2411,Z2411⟩,⟨Z3428,(R Z7130 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3778,Z7437,Z35⟩,⟨Z864,(R Z4867 u76 76),Z864,Z864⟩,⟨(R u65 Z1700 65),Z5391,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2665,Z6715,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),Z4089,Z7800,(R u7 Z316 7)⟩,⟨(R u93 Z1054 93),Z4963,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1984 7),(R Z5598 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2875,Z6830,Z2875,Z2875⟩⟩,⟨⟨Z476,(R Z4527 u102 102),Z476,Z476⟩,⟨(R u84 Z1219 84),Z5202,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u44 Z2243 44),(R Z5726 u102 102),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z6964,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z693,(R Z4748 u76 76),Z693,Z693⟩,⟨(R u93 Z1484 93),Z5295,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2452 u107 107),Z5818,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3503,Z7189,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3827,(R Z7568 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z903 84),(R Z4885 u76 76),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5408,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6741,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),Z4231,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1099 u54 54),(R Z5005 u102 102),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2021 71),Z5615,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2928 u128 128),Z6851,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z519,Z4585,Z519,Z519⟩,⟨(R u121 Z1271 121),Z5220,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5755 u107 107),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3317,Z7002,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z723 7),(R Z4783 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1560,Z5317,Z1560,Z1560⟩,⟨(R (R Z2506 u108 108) u128 128),Z5842,(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3568,(R Z7238 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3862,(R Z7689 u28 28),(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z945 84),(R Z4926 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1825 36),Z5441,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2803 126),Z6766,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4303,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),(R Z5025 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2082 u100 100) u102 102),Z5632,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R u121 Z2962 121),Z6887,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨(R Z1340 u94 94),(R Z5261 u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2336,Z5777,Z2336,Z2336⟩,⟨Z3376,Z7047,Z3376,Z3376⟩⟩,⟨⟨Z774,(R Z4803 u76 76),Z774,Z774⟩,⟨Z1589,Z5348,Z1589,Z1589⟩,⟨(R u121 Z2551 121),Z5864,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3647,Z7273,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7347,(R u65 Z21 65)⟩,⟨Z811,(R (R Z4852 u76 76) u102 102),Z811,Z811⟩,⟨(R (R Z1655 u94 94) u128 128),Z5379,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6142,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4031 u76 76),(R Z7753 u28 28),(R Z295 u102 102)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4949,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1923,Z5492,Z1923,Z1923⟩,⟨Z2859,Z6801,Z2859,Z2859⟩⟩,⟨⟨Z436,Z4439,Z436,Z436⟩,⟨Z1177,Z5050,Z1177,Z1177⟩,⟨(R Z2183 u108 108),(R Z5710 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u121 Z3048 121),Z6924,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4732,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1393,(R Z5283 u107 107),Z1393,Z1393⟩,⟨Z2427,(R Z5805 u107 107),Z2427,Z2427⟩,⟨Z3446,Z7145,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3784,(R Z7447 u28 28),(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R Z4871 u76 76) u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1706,Z5395,Z1706,Z1706⟩,⟨(R u116 Z2697 116),Z6720,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4115,Z7818,(R u71 Z320 71)⟩,⟨(R u93 Z1067 93),Z4981,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1992 7),(R Z5603 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2888,Z6834,Z2888,Z2888⟩⟩,⟨⟨Z486,(R Z4547 u102 102),Z486,Z486⟩,⟨Z1223,Z5206,Z1223,Z1223⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5735 u102 102),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6976,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4769 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5299,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u44 Z2461 44),Z5823,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3519,Z7194,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R Z7590 u28 28),(R u65 Z71 65)⟩,⟨Z907,(R Z4889 u76 76),Z907,Z907⟩,⟨(R (R Z1764 u100 100) u102 102),Z5413,(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2748,Z6748,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),Z4251,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1108,(R Z5010 u102 102),Z1108,Z1108⟩,⟨(R u36 Z2041 36),(R Z5619 u107 107),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2945 57),Z6860,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4599 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5238 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2295,(R Z5759 u107 107),Z2295,Z2295⟩,⟨Z3326,Z7017,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z739 71),(R Z4789 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1572,Z5321,Z1572,Z1572⟩,⟨(R u57 Z2515 57),Z5846,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R Z7248 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,Z7699,(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4931,Z969,Z969⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5464 u107 107),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u126 Z2816 126),Z6773,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4308,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1141 7),Z5030,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2095 57),Z5636,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u93 Z628 93),Z4659,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1358,(R Z5266 u102 102),Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z5786,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7060,Z3385,Z3385⟩⟩,⟨⟨Z782,(R Z4808 u76 76),Z782,Z782⟩,⟨(R u93 Z1594 93),(R Z5363 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5868,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3665,Z7284,Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z7300,(R u1 Z6 1)⟩,⟨Z794,(R (R Z4829 u76 76) u107 107),Z794,Z794⟩,⟨Z1606,(R Z5368 u102 102),Z1606,Z1606⟩,⟨(R u116 Z2589 116),Z5962,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3883,(R Z7733 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4936,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1893,(R Z5473 u107 107),Z1893,Z1893⟩,⟨Z2830,(R Z6783 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z392 1),Z4343,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),Z5037,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z5642,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3020 57),Z6896,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4679,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1368,Z5272,Z1368,Z1368⟩,⟨(R u126 Z2386 126),(R Z5793 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3413,Z7075,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3756,Z7367,(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R (R Z4859 u76 76) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1672 1),(R Z5384 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2645 116),(R Z6410 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4055,Z7769,(R u7 Z304 7)⟩,⟨Z1030,Z4956,Z1030,Z1030⟩,⟨(R (R Z1945 u46 46) u54 54),Z5501,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2865,Z6810,Z2865,Z2865⟩⟩,⟨⟨Z456,Z4459,Z456,Z456⟩,⟨(R Z1205 u20 20),Z5193,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u44 Z2190 44),(R Z5716 u102 102),(R u44 Z2190 44),(R u44 Z2190 44)⟩,⟨Z3071,(R Z6936 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z680,(R (R Z4740 u76 76) u102 102),Z680,Z680⟩,⟨Z1427,Z5288,Z1427,Z1427⟩,⟨Z2437,(R Z5810 u107 107),Z2437,Z2437⟩,⟨Z3471,Z7155,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3803,(R Z7491 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z892 84),(R Z4876 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1724 36),Z5400,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6728,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z326 71),Z4203,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,Z4986,Z1079,Z1079⟩,⟨(R u71 Z2007 71),(R Z5608 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z2905 116),(R Z6842 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z491,Z4563,Z491,Z491⟩,⟨Z1228,(R Z5213 u107 107),Z1228,Z1228⟩,⟨(R u44 Z2252 44),(R Z5742 u102 102),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3256,Z6985,Z3256,Z3256⟩⟩,⟨⟨(R u7 Z710 7),(R Z4776 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5306,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2484,Z5830,Z2484,Z2484⟩,⟨Z3546,Z7208,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3840,Z7605,(R u7 (R u1 Z101 1) 7)⟩,⟨Z917,(R Z4899 u76 76),Z917,Z917⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5432 u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2761,Z6755,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z4275,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1121,Z5017,Z1121,Z1121⟩,⟨Z2064,(R Z5624 u107 107),Z2064,Z2064⟩,⟨(R u121 Z2951 121),Z6868,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z551,(R Z4619 u107 107),Z551,Z551⟩,⟨(R (R Z1312 u28 28) u58 58),Z5243,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5768,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),(R Z4794 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u93 Z1580 93),(R Z5341 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2538 121),Z5851,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7314,(R u1 Z13 1)⟩,⟨Z804,(R Z4833 u76 76),Z804,Z804⟩,⟨(R u30 Z1620 30),(R Z5372 u102 102),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u116 Z2602 116),Z6018,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z269,(R Z3931 u102 102),(R Z7742 u28 28),Z269⟩,⟨(R u84 Z1007 84),Z4942,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1909,(R Z5479 u107 107),Z1909,Z1909⟩,⟨Z2847,Z6788,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z421 65),Z4363,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),Z5042,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2136,Z5646,Z2136,Z2136⟩,⟨(R u57 Z3030 57),Z6905,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,Z4704,Z652,Z652⟩,⟨Z1375,Z5276,Z1375,Z1375⟩,⟨Z2402,(R Z5797 u107 107),Z2402,Z2402⟩,⟨Z3424,(R Z7118 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R Z7413 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),(R Z4864 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1694 65),(R Z5388 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6678,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),Z4070,Z7779,(R u7 Z312 7)⟩,⟨(R Z1049 u29 29),Z4960,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5506,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2872,Z6815,Z2872,Z2872⟩⟩,⟨⟨Z464,Z4467,Z464,Z464⟩,⟨Z1212,(R Z5199 u107 107),Z1212,Z1212⟩,⟨Z2202,(R (R Z5722 u102 102) u107 107),Z2202,Z2202⟩,⟨(R u126 Z3204 126),Z6941,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z687,(R Z4745 u76 76),Z687,Z687⟩,⟨(R u84 Z1435 84),Z5292,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2449 u107 107),(R Z5815 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3498,Z7181,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7546,(R u65 Z64 65)⟩,⟨Z899,(R Z4882 u76 76),Z899,Z899⟩,⟨Z1746,Z5404,Z1746,Z1746⟩,⟨Z2735,(R Z6738 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4223,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u30 Z1087 30),Z4990,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2016 71),Z5612,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2917 116),Z6848,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z503,Z4575,Z503,Z503⟩,⟨(R u121 Z1265 121),Z5217,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5752 u102 102),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6994 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4780 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5310,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2503 u108 108) u128 128),Z5838,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3551,Z7222,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,Z7626,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z942 u20 20),Z4921,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5437,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2770 u125 125),Z6759,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),Z4287,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1127 u94 94),(R Z5021 u107 107),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2079 u100 100) u102 102),Z5628,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u121 Z2956 121),Z6884,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4628,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1336 u94 94),(R Z5258 u102 102),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2330,Z5772,Z2330,Z2330⟩,⟨Z3372,Z7044,Z3372,Z3372⟩⟩,⟨⟨Z759,(R Z4798 u76 76),Z759,Z759⟩,⟨Z1585,Z5345,Z1585,Z1585⟩,⟨(R u121 Z2547 121),Z5859,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3639,Z7265,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7340,(R u1 Z18 1)⟩,⟨Z808,(R Z4837 u76 76),Z808,Z808⟩,⟨Z1649,Z5376,Z1649,Z1649⟩,⟨Z2630,Z6074,Z2630,Z2630⟩⟩,⟨⟨Z287,(R (R Z4014 u76 76) u107 107),(R Z7748 u28 28),Z287⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4946,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1920 u102 102),Z5488,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2854,Z6798,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z428 65),Z4432,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),Z5047,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2167,Z5650,Z2167,Z2167⟩,⟨(R u57 Z3034 57),Z6914,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u30 Z658 30),Z4723,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1389,(R Z5280 u107 107),Z1389,Z1389⟩,⟨Z2413,(R Z5801 u107 107),Z2413,Z2413⟩,⟨Z3441,(R Z7132 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3780,(R Z7444 u28 28),(R u1 Z36 1)⟩,⟨Z869,(R (R Z4868 u76 76) u107 107),Z869,Z869⟩,⟨(R u65 Z1701 65),Z5392,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2693 116),Z6716,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4099,Z7802,(R u7 Z317 7)⟩,⟨Z1056,Z4964,Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2876,Z6831,Z2876,Z2876⟩⟩,⟨⟨Z483,(R Z4531 u102 102),Z483,Z483⟩,⟨(R u84 Z1220 84),Z5203,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u44 (R u36 Z2244 36) 44),(R Z5730 u102 102),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3211,Z6968,Z3211,Z3211⟩⟩,⟨⟨Z696,(R Z4749 u76 76),Z696,Z696⟩,⟨(R u93 Z1485 93),Z5296,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2453 u107 107),Z5819,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3505,Z7191,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3828,(R Z7578 u28 28),(R u65 Z68 65)⟩,⟨(R u84 Z904 84),(R Z4886 u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5409,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6742,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z4239,Z334,Z334⟩,⟨Z1103,(R Z5007 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z5616,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z6855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4587,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5221,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u44 (R u36 Z2260 36) 44),(R Z5756 u107 107),(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3319,Z7003,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),(R Z4784 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1562,(R Z5318 u107 107),Z1562,Z1562⟩,⟨Z2507,Z5843,Z2507,Z2507⟩,⟨Z3569,Z7241,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z194,Z3863,(R Z7690 u28 28),Z194⟩,⟨(R u84 Z947 84),Z4927,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u44 (R u36 Z1827 36) 44),(R (R Z5455 u102 102) u107 107),(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨(R u126 Z2807 126),Z6768,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4304,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5026 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,Z5633,Z2083,Z2083⟩,⟨(R u121 Z2963 121),Z6888,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z620 u29 29),Z4647,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1341,(R Z5263 u102 102),Z1341,Z1341⟩,⟨Z2339,Z5781,Z2339,Z2339⟩,⟨Z3378,Z7048,Z3378,Z3378⟩⟩,⟨⟨Z777,(R (R Z4804 u76 76) u107 107),Z777,Z777⟩,⟨(R u93 Z1590 93),Z5349,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2556,Z5865,Z2556,Z2556⟩,⟨Z3649,Z7275,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7354 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z814 1),(R (R Z4853 u76 76) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5380,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z6206,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4041 u76 76),(R Z7754 u28 28),(R Z296 u102 102)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4950,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1925,Z5493,Z1925,Z1925⟩,⟨Z2860,Z6803,Z2860,Z2860⟩⟩,⟨⟨Z440,Z4440,Z440,Z440⟩,⟨Z1182,Z5052,Z1182,Z1182⟩,⟨(R Z2185 u108 108),(R Z5712 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u121 Z3055 121),Z6925,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4734 u76 76),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1421,(R Z5284 u107 107),Z1421,Z1421⟩,⟨Z2429,(R Z5806 u107 107),Z2429,Z2429⟩,⟨Z3449,Z7146,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3786,Z7454,(R u1 Z40 1)⟩,⟨(R Z886 u20 20),(R (R Z4872 u76 76) u107 107),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1712,Z5396,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6723,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4116,Z7824,(R u71 Z321 71)⟩,⟨Z1072,(R Z4982 u107 107),Z1072,Z1072⟩,⟨(R u7 Z1993 7),(R Z5604 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6838,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4551 u102 102),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1224,Z5207,Z1224,Z1224⟩,⟨(R u44 Z2248 44),(R Z5736 u102 102),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6977,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4771 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5301,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2463,Z5824,Z2463,Z2463⟩,⟨Z3521,Z7195,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3833,(R Z7591 u28 28),Z88⟩,⟨Z908,(R Z4891 u76 76),Z908,Z908⟩,⟨(R u36 Z1773 36),Z5414,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2749,Z6749,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),Z4255,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1109,(R Z5011 u102 102),Z1109,Z1109⟩,⟨(R u36 Z2042 36),(R Z5620 u107 107),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2946 57),Z6862,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4603 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5239,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,(R Z5760 u107 107),Z2310,Z2310⟩,⟨Z3333,Z7019,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4790 u76 76) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1574 u29 29),Z5322,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2516 57),Z5847,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R Z7249 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,Z7702,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z4932,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5466,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R Z2821 u102 102),Z6774,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u71 Z370 71),Z4311,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),Z5031,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2097 57),Z5637,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6892,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z629,Z4663,Z629,Z629⟩,⟨Z1361,(R Z5267 u102 102),Z1361,Z1361⟩,⟨(R Z2346 u125 125),Z5787,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,Z7061,Z3386,Z3386⟩⟩,⟨⟨Z783,(R Z4811 u76 76),Z783,Z783⟩,⟨(R u93 Z1595 93),(R (R Z5364 u102 102) u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5869,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3670,Z7286,Z3670,Z3670⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35597 ok35597)
