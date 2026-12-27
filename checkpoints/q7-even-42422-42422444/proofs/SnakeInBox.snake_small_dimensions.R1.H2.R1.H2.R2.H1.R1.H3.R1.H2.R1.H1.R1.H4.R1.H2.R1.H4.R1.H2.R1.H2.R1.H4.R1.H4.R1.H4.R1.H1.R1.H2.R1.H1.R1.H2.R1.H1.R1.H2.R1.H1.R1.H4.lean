import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s41839 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126454307012619) (lf 936839987327385638) (lf 90117)) (node (lf 1351717) (lf 9371765736944066543656) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 123158994042938) (lf 13624713411) (lf 13624713411)) (node (lf 136355549839528) (lf 1130496976098770982) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 92368171745412) (lf 1080963975456096310) (lf 92368171745412) (lf 92368171745412)) (node (lf 11879653543) (lf 954863188103839788) (lf 11879653543) (lf 11879653543)) (node (lf 112713566560397) (lf 9150666030031676768320) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056419) (lf 7674476113383164837896) (lf 2056419) (lf 2056419))) (node (node (lf 14026940553) (lf 139647037456490) (lf 14026940553) (lf 14026940553)) (node (lf 35737416605737) (lf 1116991671688036404) (lf 35737416605737) (lf 35737416605737)) (node (lf 1098997070629994644) (lf 1117024663211278448) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293463) (lf 909801896486092808) (lf 3293463) (lf 3293463))) (node (node (lf 10404224882845061103626) (lf 10469851208) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 100617260679318) (lf 1026920777310076982) (lf 100617260679318) (lf 100617260679318)) (node (lf 1144036915261587614) (lf 1130514566540247052) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3490135) (lf 7305631311597431685142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1138823) (lf 92368037298216) (lf 936856480001851454) (lf 1138823)) (node (lf 125905692598437) (lf 9150449844055423057960) (lf 125905692598437) (lf 125905692598437)) (node (lf 125908377247941) (lf 8855473085556978401338) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826572574827) (lf 1130522265135022122) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 112710479126669) (lf 116561118552128) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816082665643) (lf 123156845625388) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 126458870415432) (lf 5302214727) (lf 5302214727)) (node (lf 8523800663) (lf 675614715057192968) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013756563) (lf 123156846313516) (lf 12013756563) (lf 12013756563)) (node (lf 106114751766697) (lf 8412679166894570913844) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311441649815) (lf 1144040764222718054) (lf 119311441649815) (lf 119311441649815)) (node (lf 3162411) (lf 8191327221019652587528) (lf 3162411) (lf 3162411))) (node (node (lf 86321998758028) (lf 136353670201464) (lf 86321998758028) (lf 86321998758028)) (node (lf 434217) (lf 123159530881078) (lf 434217) (lf 434217)) (node (lf 15504007363) (lf 1130525562193559572) (lf 15504007363) (lf 15504007363)) (node (lf 3359083) (lf 7674611229068567592982) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1409392645) (lf 116560313278516) (lf 8781560015069509140550) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 1035944473802883112) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 118211393151171) (lf 116561924325440) (lf 118211393151171) (lf 118211393151171)) (node (lf 140203773452463) (lf 138003608223806) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1187979) (lf 136348502523976) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297862) (lf 14228750442) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1720444884563509310) (lf 7231844327605877866504) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1237015) (lf 837769596718497846) (lf 1237015) (lf 1237015)) (node (lf 1466419) (lf 1080962874132480052) (lf 1466419) (lf 1466419)) (node (lf 136903762043093) (lf 1144046255204073578) (lf 136903762043093) (lf 136903762043093)) (node (lf 3277113) (lf 8191020978444014092300) (lf 3277113) (lf 3277113))) (node (node (lf 10671579287) (lf 6715389554328785485864) (lf 10671579287) (lf 10671579287)) (node (lf 137451504287898) (lf 1117015865104990262) (lf 137451504287898) (lf 137451504287898)) (node (lf 1892455) (lf 1130491477735243802) (lf 1892455) (lf 1892455)) (node (lf 3424627) (lf 8781623039076013375510) (lf 3424627) (lf 3424627)))) (node (node (node (lf 188423) (lf 864791188308672523) (lf 188423) (lf 188423)) (node (lf 8486322024707295297670) (lf 9371981909726180720680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 9371909865326282195008) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194289) (lf 1130522267685158992) (lf 16175194289) (lf 16175194289))) (node (node (lf 1140957193) (lf 126458870685798) (lf 1140957193) (lf 1140957193)) (node (lf 4228259887) (lf 954868686198931508) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 1117010369560117334) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3227913) (lf 6272640657369000624136) (lf 3227913) (lf 3227913))) (node (node (lf 5972959255) (lf 123157785837626) (lf 5972959255) (lf 5972959255)) (node (lf 3557072917) (lf 9371783759039157452854) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 1130517864806744072) (lf 1826911) (lf 1826911)) (node (lf 3227975) (lf 5903633724897170210836) (lf 3227975) (lf 3227975))) (node (node (lf 1008911880453079184) (lf 810740299017388072) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 918839889582620730) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 1130500274231050272) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441023) (lf 999887084515213344) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 136349911965816) (lf 7305793449980110340134) (lf 155659)) (node (lf 55528894341157) (lf 1008908582387138600) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 963886880972783674) (lf 14161600707) (lf 14161600707)) (node (lf 1630363545429098538) (lf 1130512369261789222) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 221195) (lf 1144014369366392843) (lf 221195) (lf 221195)) (node (lf 11342749833) (lf 9371765739143089799212) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323533) (lf 117661435084872) (lf 130306155323533) (lf 130306155323533)) (node (lf 1859763) (lf 6272559592575707807752) (lf 1859763) (lf 1859763))) (node (node (lf 1204243) (lf 810740302372831272) (lf 1204243) (lf 1204243)) (node (lf 62126769446953) (lf 112162266497076) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470535) (lf 1035951073959657558) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178785) (lf 1071931485487349768) (lf 3178785) (lf 3178785))) (node (node (lf 6862900449933387776138) (lf 15034056860) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691421737) (lf 1116992771199664182) (lf 3691421737) (lf 3691421737)) (node (lf 123709622460577) (lf 1130534357749841932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3318163) (lf 8781370837496880168982) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204363) (lf 1116985075893731368) (lf 972886377069330494) (lf 1204363)) (node (lf 99517413499013) (lf 123156577189928) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026937276964839618) (lf 1116994970223198266) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 69826438324327) (lf 1130511270421233712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 112711552835717) (lf 1116998270033264704) (lf 112711552835717) (lf 112711552835717)) (node (lf 837765199746654346) (lf 123159530799148) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449731143) (lf 1117018059967332424) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7674521149379438624776) (lf 7986667575) (lf 7986667575))) (node (node (lf 99516339626131) (lf 819754098697355316) (lf 99516339626131) (lf 99516339626131)) (node (lf 132504104607917) (lf 1026943872423198772) (lf 132504104607917) (lf 132504104607917)) (node (lf 122609976533143) (lf 1117024664016584816) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326251) (lf 5682263784414951669772) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 126458870857830) (lf 2214846487) (lf 2214846487)) (node (lf 8120705065) (lf 1080980471016194102) (lf 8120705065) (lf 8120705065)) (node (lf 195719848542276) (lf 1130493676490096662) (lf 195719848542276) (lf 195719848542276)) (node (lf 3244399) (lf 891795194289569814) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630814725) (lf 1026919680415924276) (lf 4630814725) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1144030864859971624) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963883583311200390) (lf 963886881375436864) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1144046262788145326) (lf 1130522266879852612) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1695889) (lf 126457528238091) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 7896026217641687826484) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396716465226540187664) (lf 123159665279062) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 17114808542) (lf 7969714090555602108424) (lf 17114808542) (lf 17114808542))) (node (node (lf 118209782145171) (lf 116560447635510) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282405043) (lf 9372062981116543303732) (lf 12282405043) (lf 12282405043)) (node (lf 123159866687700) (lf 1130484879457419272) (lf 123159866687700) (lf 123159866687700)) (node (lf 3162431) (lf 6272568601973985820684) (lf 3162431) (lf 3162431))) (node (node (lf 1318945) (lf 1008900885805629480) (lf 1318945) (lf 1318945)) (node (lf 35738356244511) (lf 8855464076158700388406) (lf 35738356244511) (lf 35738356244511)) (node (lf 13208400242012121219142) (lf 1130500273828397082) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3252619) (lf 999883785980330010) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1237127) (lf 112162400985142) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 9372026945722454507560) (lf 22542605918217) (lf 22542605918217)) (node (lf 7181295691) (lf 1080987068757049408) (lf 7181295691) (lf 7181295691)) (node (lf 132507057660081) (lf 1130534362850115672) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214731785) (lf 136354475335800) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8486367063997741006900) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 131956429455472) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7305658325498614562824) (lf 3195149) (lf 3195149))) (node (node (lf 2214764553) (lf 1144016570403504186) (lf 2214764553) (lf 2214764553)) (node (lf 134152566751380) (lf 7896071254737473241142) (lf 134152566751380) (lf 134152566751380)) (node (lf 123710025162959) (lf 1103463281961631756) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162443) (lf 7674521155976508391444) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 6863008542915004121128) (lf 2885984291) (lf 2885984291)) (node (lf 4362477601) (lf 8486367067296275890234) (lf 4362477601) (lf 4362477601)) (node (lf 16712081639) (lf 1130514567882424352) (lf 16712081639) (lf 16712081639)) (node (lf 92369446854696) (lf 8781541979780278698016) (lf 92369446854696) (lf 92369446854696))))) (node (node (node (node (lf 548883) (lf 819747500486737960) (lf 7969786166841337839658) (lf 548883)) (node (lf 95119098552483) (lf 918839888374661160) (lf 95119098552483) (lf 95119098552483)) (node (lf 8338874188302428700867) (lf 9371909862027747311674) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16175177933) (lf 1130525563401519142) (lf 16175177933) (lf 16175177933))) (node (node (lf 1269899) (lf 123157785698362) (lf 1269899) (lf 1269899)) (node (lf 58827026571307) (lf 837764095804915756) (lf 58827026571307) (lf 58827026571307)) (node (lf 1062963875027697804) (lf 117661971955784) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2007269) (lf 7305577260705321746440) (lf 2007269) (lf 2007269))) (node (node (lf 82814444134824463330082835) (lf 112161461600296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 91882494649641645491191824) (lf 123159530864692) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 9371981935014948159574) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260709) (lf 7969876220142187741192) (lf 3260709) (lf 3260709))) (node (node (lf 837756402512576650) (lf 131955086819440) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 532535) (lf 123158994010166) (lf 532535) (lf 532535)) (node (lf 123709555343520) (lf 1130493676355878932) (lf 123709555343520) (lf 123709555343520)) (node (lf 3424613) (lf 738672806421889046) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597587) (lf 94567328989228) (lf 1071971067906097214) (lf 1597587)) (node (lf 6641602578041397330052) (lf 1116985074618269736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1026937276964839556) (lf 112163071524928) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 110621361578709332567638062) (lf 1130522265537675312) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 7527046280383705464964) (lf 14228185160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 1144030865128407084) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966989007) (lf 131948912394312) (lf 14966989007) (lf 14966989007)) (node (lf 2089211) (lf 5903651732698609958920) (lf 2089211) (lf 2089211))) (node (node (lf 117108525670533) (lf 116560313417780) (lf 117108525670533) (lf 117108525670533)) (node (lf 132503030800529) (lf 1117015864970772532) (lf 132503030800529) (lf 132503030800529)) (node (lf 999917878962077846) (lf 1117018059967381604) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3178801) (lf 6272559594774731063308) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 139653010391166) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 8412679167994082541622) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 137998776123414) (lf 15906676963) (lf 15906676963)) (node (lf 3342703) (lf 999881586957074454) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 98965375500340) (lf 13221568645) (lf 13221568645)) (node (lf 127005875314855) (lf 123156577468456) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466157489704943750) (lf 116561118314560) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856716849) (lf 1130517868967493702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302663) (lf 126458065109003) (lf 1302663) (lf 1302663)) (node (lf 792728653582860428) (lf 9371765743541136310324) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178595533) (lf 131956429389936) (lf 132505178595533) (lf 132505178595533)) (node (lf 3227907) (lf 6272631650169745866760) (lf 3227907) (lf 3227907))) (node (node (lf 963870385950048390) (lf 100066027978806) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12550856883) (lf 954865387798216758) (lf 12550856883) (lf 12550856883)) (node (lf 136354476007636) (lf 1130493675550572552) (lf 136354476007636) (lf 136354476007636)) (node (lf 3350935) (lf 6125039685380314759180) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454623) (lf 6862999535715749363752) (lf 123708011454623) (lf 123708011454623)) (node (lf 34638576148511) (lf 9371981917422762115126) (lf 34638576148511) (lf 34638576148511)) (node (lf 15504007367) (lf 1130514567479771162) (lf 15504007367) (lf 15504007367)) (node (lf 3449251) (lf 8781415878990712094752) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4899086345) (lf 123157517230134) (lf 4899086345) (lf 4899086345)) (node (lf 3288670245) (lf 1008905284120641580) (lf 3288670245) (lf 3288670245)) (node (lf 927853687049044106) (lf 9371972915721065496640) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974899) (lf 5903588682303826657288) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 1035953265466703883) (lf 5436088337) (lf 5436088337)) (node (lf 11879702699) (lf 9371810779537410097204) (lf 11879702699) (lf 11879702699)) (node (lf 963886882651390098) (lf 1080989269122482276) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3211535) (lf 6494019600652427411464) (lf 3211535) (lf 3211535))) (node (node (lf 729109) (lf 123158188490816) (lf 729109) (lf 729109)) (node (lf 4228309031) (lf 864791191127326774) (lf 4228309031) (lf 4228309031)) (node (lf 140202833862815) (lf 1130491476795719692) (lf 140202833862815) (lf 140202833862815)) (node (lf 3342667) (lf 7674728321559367811092) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 954863187835404328) (lf 12013838499) (lf 12013838499)) (node (lf 12953452704) (lf 9371810782835944980538) (lf 12953452704) (lf 12953452704)) (node (lf 16175112361) (lf 1130534359092019232) (lf 16175112361) (lf 16175112361)) (node (lf 100066028249142) (lf 7453232293481722200100) (lf 100066028249142) (lf 100066028249142))))) (node (node (node (node (lf 1138821) (lf 963862688294420520) (lf 7674737340853250474026) (lf 1138821)) (node (lf 125905692565667) (lf 8412580081105698816040) (lf 125905692565667) (lf 125905692565667)) (node (lf 1459221259480481796) (lf 1117015865373425722) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 15906480301) (lf 1130511270018580522) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887652990688889487364) (lf 102263910383674) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90067113590792198824411146) (lf 864785693569187884) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 136353669906504) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 6051207670890045292552) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161191059) (lf 810742501396086828) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 1080980470881976372) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311441748167) (lf 1117018066946818148) (lf 119311441748167) (lf 119311441748167)) (node (lf 3227943) (lf 7674755336560062316552) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 125358553923684) (lf 88521223348365) (lf 88521223348365)) (node (lf 991287) (lf 1080976072969682998) (lf 991287) (lf 991287)) (node (lf 7181492323) (lf 137998641905684) (lf 7181492323) (lf 7181492323)) (node (lf 3408231) (lf 7674593214670058078230) (lf 3408231) (lf 3408231)))) (node (node (node (lf 872488965) (lf 864790093830291508) (lf 7969885260326791331908) (lf 872488965)) (node (lf 8412526040113556504708) (lf 112161461190696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 105560230395968) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058031) (lf 138001997414462) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 15033491528) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 1117015864433901612) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 16040714443) (lf 117661972922454) (lf 16040714443) (lf 16040714443)) (node (lf 2089087) (lf 6051252706886319079432) (lf 2089087) (lf 2089087))) (node (node (lf 954848892909928580) (lf 98966516351028) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8855234388183685070992) (lf 9371972909123995729972) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5973401673) (lf 9150666050922397696102) (lf 5973401673) (lf 5973401673)) (node (lf 3326257) (lf 7305577262904345001996) (lf 3326257) (lf 3326257))) (node (node (lf 6375858207) (lf 1144040759659315302) (lf 6375858207) (lf 6375858207)) (node (lf 1414164371814629418) (lf 1026943872557416502) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15906676901) (lf 1130517865746268182) (lf 15906676901) (lf 15906676901)) (node (lf 3457393) (lf 7674737329858134196246) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11074183301) (lf 1144013270459334708) (lf 11074183301) (lf 11074183301)) (node (lf 6715398561535624495238) (lf 9150611973642008690728) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933703852103) (lf 1008923977160769600) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317723467824) (lf 1130517869235929162) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695903) (lf 123159664312331) (lf 1695903) (lf 1695903)) (node (lf 1062946280693858444) (lf 837768493851426868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132506252353681) (lf 136353133035626) (lf 132506252353681) (lf 132506252353681)) (node (lf 3350935) (lf 7453223270889304653832) (lf 3350935) (lf 3350935))) (node (node (lf 1543675913) (lf 864793393506025530) (lf 1543675913) (lf 1543675913)) (node (lf 12550824083) (lf 8486340043499488362550) (lf 12550824083) (lf 12550824083)) (node (lf 6376022091) (lf 137997836599304) (lf 6376022091) (lf 6376022091)) (node (lf 3227973) (lf 7969759128750899150860) (lf 3227973) (lf 3227973))) (node (node (lf 123708011454609) (lf 7896017203845363302440) (lf 123708011454609) (lf 123708011454609)) (node (lf 96111964126363120197550110) (lf 9150666024534118629430) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15503777959) (lf 1130534358689366042) (lf 15503777959) (lf 15503777959)) (node (lf 3416479) (lf 7969786161343779700768) (lf 3416479) (lf 3416479)))) (node (node (node (lf 92918464454789) (lf 1035927979182309430) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121824421) (lf 9371756731943835041836) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263322349706) (lf 9371981922920320254016) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056437) (lf 6493884492663606050824) (lf 2056437) (lf 2056437))) (node (node (lf 11879456909) (lf 1117019159478976523) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1026919677798449204) (lf 16040452267) (lf 16040452267)) (node (lf 1098997070630109380) (lf 1144040763417411686) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326223) (lf 8781415865796572561416) (lf 3326223) (lf 3326223))) (node (node (lf 729097) (lf 1144019868938387520) (lf 729097) (lf 729097)) (node (lf 34638307581975) (lf 112162400436278) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008928926440472734) (lf 1130500272888872972) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3342673) (lf 8191048005539336503318) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 8486322021404397453352) (lf 15235080355) (lf 15235080355)) (node (lf 5033730115) (lf 102261695512634) (lf 5033730115) (lf 5033730115)) (node (lf 1117024664420122792) (lf 137999715647524) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 14228357259) (lf 792723698531827748) (lf 14228357259) (lf 14228357259)))))) (node (node (node (node (node (lf 155653) (lf 126454307315814) (lf 972868784883220518) (lf 155653)) (node (lf 29140078370853) (lf 7084387486198430908456) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 1035940076964331578) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 1130500274633703462) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 92368641532038) (lf 1116992772206690358) (lf 92368641532038) (lf 92368641532038)) (node (lf 11342766217) (lf 1008906383632285740) (lf 11342766217) (lf 11342766217)) (node (lf 130305886871693) (lf 9372026958916594040896) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056403) (lf 5534689829625983565832) (lf 2056403) (lf 2056403))) (node (node (lf 11879587985) (lf 139647305891946) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672361) (lf 1144013269854912564) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1144046260975550576) (lf 1761367) (lf 1761367)) (node (lf 3195163) (lf 936823494652968968) (lf 3195163) (lf 3195163))) (node (node (lf 87421711769747) (lf 136349911810120) (lf 87421711769747) (lf 87421711769747)) (node (lf 12282282134) (lf 1035927976699035702) (lf 12282282134) (lf 12282282134)) (node (lf 123710025179345) (lf 1130517865075179532) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391835) (lf 7674566193072293806102) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1204359) (lf 92368305733672) (lf 972885277557686334) (lf 1204359)) (node (lf 99517145063557) (lf 9371810772940340330536) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747289221) (lf 9150620990736868098106) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929871) (lf 1130525563669954602) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 112711552868493) (lf 1026926277485690944) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 116561924161580) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 15033253960) (lf 6375989323) (lf 6375989323)) (node (lf 8523800631) (lf 7231799291609604079624) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161240211) (lf 94568469839916) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 963869283418030132) (lf 97318390276241) (lf 97318390276241)) (node (lf 122609976631495) (lf 131956428636266) (lf 122609976631495) (lf 122609976631495)) (node (lf 3195179) (lf 8781623031379431981064) (lf 3195179) (lf 3195179))) (node (node (lf 87971467526284) (lf 139652205084798) (lf 87971467526284) (lf 87971467526284)) (node (lf 8120606761) (lf 1026937275487649846) (lf 8120606761) (lf 8120606761)) (node (lf 15504007331) (lf 1130534358286712852) (lf 15504007331) (lf 15504007331)) (node (lf 3391851) (lf 8191120063133374562326) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483134469) (lf 963869285632622644) (lf 7969930297422576746566) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 116559507701800) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127007486173379) (lf 123158994092096) (lf 127007486173379) (lf 127007486173379)) (node (lf 1144046262788341966) (lf 138004682096702) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1187975) (lf 136348770959432) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 819754093060210740) (lf 130304007577771) (lf 130304007577771)) (node (lf 1712209) (lf 131955624083568) (lf 1712209) (lf 1712209)) (node (lf 1720444884026638398) (lf 7305631303900850290696) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5838725143) (lf 864791194482769974) (lf 5838725143) (lf 5838725143)) (node (lf 3691421747) (lf 1116991671688314932) (lf 3691421747) (lf 3691421747)) (node (lf 136904298930391) (lf 1144050653250650218) (lf 136904298930391) (lf 136904298930391)) (node (lf 3359035) (lf 8781316788803793485836) (lf 3359035) (lf 3359035))) (node (node (lf 14966579355) (lf 7084324435803647606824) (lf 14966579355) (lf 14966579355)) (node (lf 137451504222362) (lf 1144037462869262390) (lf 137451504222362) (lf 137451504222362)) (node (lf 56631493189671) (lf 1130493676758532122) (lf 56631493189671) (lf 56631493189671)) (node (lf 3473779) (lf 8781650060673777647638) (lf 3473779) (lf 3473779)))) (node (node (node (lf 319495) (lf 864791193341919286) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 1116985074618548264) (lf 1384489) (lf 1384489)) (node (lf 48933166948361) (lf 1026943873228505152) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507191877809) (lf 1130525566220091472) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2214731789) (lf 126458870415371) (lf 2214731789) (lf 2214731789)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 125359359688804) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3293449) (lf 6494001586253917896712) (lf 3293449) (lf 3293449))) (node (node (lf 188425) (lf 102265051234362) (lf 188425) (lf 188425)) (node (lf 1387137825643986964) (lf 864791188845625398) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8523604055) (lf 1130522262853320712) (lf 8523604055) (lf 8523604055)) (node (lf 3260743) (lf 6272568606372032331796) (lf 3260743) (lf 3260743))) (node (node (lf 1008911880453062800) (lf 8855247895680004816936) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362592305) (lf 954868686601584698) (lf 4362592305) (lf 4362592305)) (node (lf 16175128805) (lf 137999447212064) (lf 16175128805) (lf 16175128805)) (node (lf 3473791) (lf 1071944679626883104) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 810740300963545128) (lf 7674728331454972461094) (lf 286731)) (node (lf 88253503491431971867082756) (lf 837761896781660200) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 123159530913850) (lf 15235342531) (lf 15235342531)) (node (lf 1630363545428901930) (lf 1130514568285077542) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 352267) (lf 1144014370239397942) (lf 352267) (lf 352267)) (node (lf 11879653513) (lf 7084387488397454164012) (lf 11879653513) (lf 11879653513)) (node (lf 130305886822541) (lf 15034056776) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 6493920521460625080328) (lf 1728691) (lf 1728691))) (node (node (lf 1543675923) (lf 819747501627588648) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1117004869854494772) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470487) (lf 123159664476246) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277089) (lf 7305793433487435923464) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 125358017052772) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 450613) (lf 1144014369366540342) (lf 450613) (lf 450613)) (node (lf 123709958062288) (lf 1130485979774369812) (lf 123709958062288) (lf 123709958062288)) (node (lf 3514795) (lf 6125057705276382412822) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 837764092583575559) (lf 1071965570347876414) (lf 1335435)) (node (lf 125906229502117) (lf 1026913080728682536) (lf 125906229502117) (lf 125906229502117)) (node (lf 954875284410613892) (lf 1144016568390074426) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076833871) (lf 1130512369932877872) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112711552966797) (lf 1144019866924613643) (lf 112711552966797) (lf 112711552966797)) (node (lf 837764100167843978) (lf 1026937274816561196) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7449862223) (lf 126450951569480) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670547) (lf 864790094971142196) (lf 117108525670547) (lf 117108525670547)) (node (lf 132503030833297) (lf 1035951071677956148) (lf 132503030833297) (lf 132503030833297)) (node (lf 999917878962176198) (lf 1144046261780856944) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3375405) (lf 5903624713299868942348) (lf 3375405) (lf 3375405))) (node (node (lf 4228128799) (lf 15033663594) (lf 4228128799) (lf 4228128799)) (node (lf 991297) (lf 1117009268035223606) (lf 991297) (lf 991297)) (node (lf 195719848542244) (lf 1130494776001740822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3260783) (lf 909809593067487254) (lf 3260783) (lf 3260783)))) (node (node (node (lf 9463472261) (lf 1035926879402246196) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707747) (lf 1008923975550156840) (lf 100616656707747) (lf 100616656707747)) (node (lf 1035941177349128326) (lf 123159530963008) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762097385646) (lf 1130525565414785092) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1302667) (lf 15034122375) (lf 1302667) (lf 1302667)) (node (lf 130304007577765) (lf 1008906384169156660) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513271052884099088) (lf 125359359623268) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3162371) (lf 8191075019440519381000) (lf 3162371) (lf 3162371))) (node (node (lf 118209782210711) (lf 963870386285101110) (lf 118209782210711) (lf 118209782210711)) (node (lf 12550840499) (lf 7084387493895012302902) (lf 12550840499) (lf 12550840499)) (node (lf 1117015867454570708) (lf 1130485978969063432) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3244351) (lf 6493929530858903093260) (lf 3244351) (lf 3244351))) (node (node (lf 1297071879269629968) (lf 774711501998358568) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823350956091) (lf 9371972910223507357750) (lf 69823350956091) (lf 69823350956091)) (node (lf 13208400242012121219110) (lf 137999044558874) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3375481) (lf 6125057710773940551712) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1368199) (lf 116560447463478) (lf 1368199) (lf 1368199)) (node (lf 3288670247) (lf 9372062974519473537064) (lf 3288670247) (lf 3288670247)) (node (lf 7181262915) (lf 1117015865776078912) (lf 7181262915) (lf 7181262915)) (node (lf 16174948529) (lf 1130534363252768862) (lf 16174948529) (lf 16174948529))) (node (node (lf 3288473609) (lf 136354475368568) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 864790091615698996) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 136354475966584) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7453232278088559411208) (lf 3244301) (lf 3244301))) (node (node (lf 270357) (lf 105563585839168) (lf 270357) (lf 270357)) (node (lf 1098977826827436180) (lf 1008911881861595190) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 140202833862871) (lf 1130484879725854732) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195211) (lf 7969669061156398088212) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 7084369471799921393704) (lf 2886000675) (lf 2886000675)) (node (lf 12953452704) (lf 864793390150582330) (lf 12953452704) (lf 12953452704)) (node (lf 16175128745) (lf 1130517866417356832) (lf 16175128745) (lf 16175128745)) (node (lf 94568470110252) (lf 6272640672762163413028) (lf 94568470110252) (lf 94568470110252))))) (node (node (node (node (lf 548899) (lf 864783496760524840) (lf 972870983906476074) (lf 548899)) (node (lf 99517145063587) (lf 954868685393625128) (lf 99517145063587) (lf 99517145063587)) (node (lf 1613893) (lf 1026943872825851962) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 1130534359494672422) (lf 16175177901) (lf 16175177901))) (node (node (lf 1400971) (lf 1035930177937129530) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 9371783753541599313964) (lf 58827831877675) (lf 58827831877675)) (node (lf 1062962225558880396) (lf 15034122312) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007253) (lf 7674512142180183867400) (lf 2007253) (lf 2007253))) (node (node (lf 10134659219) (lf 116559508111400) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 1026937275353432116) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 1035953273654001764) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326245) (lf 8781532959386884407304) (lf 3326245) (lf 3326245))) (node (node (lf 88521223397525) (lf 136353133330552) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120705079) (lf 1026932877441138742) (lf 8120705079) (lf 8120705079)) (node (lf 1859683) (lf 1130494775867523092) (lf 1859683) (lf 1859683)) (node (lf 3457381) (lf 7674584207470803320854) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597603) (lf 1116987274916986924) (lf 999917870841004094) (lf 1597603)) (node (lf 8412526040113757855906) (lf 1144006672785145896) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630279) (lf 116561118036032) (lf 1630279) (lf 1630279)) (node (lf 110621361578709332299202606) (lf 1130525564072607792) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7527046286980775231620) (lf 14228217928) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 1008923975818592300) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 139646433312840) (lf 16040730831) (lf 16040730831)) (node (lf 2056379) (lf 6051225685288554807304) (lf 2056379) (lf 2056379))) (node (node (lf 117110136348821) (lf 963869286773473332) (lf 117110136348821) (lf 117110136348821)) (node (lf 132504104607889) (lf 1144037462735044660) (lf 132504104607889) (lf 132504104607889)) (node (lf 999917328870719638) (lf 1144039658134257764) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3211569) (lf 6493920523659648335884) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1117018062383415396) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115755) (lf 8486466144289054965814) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789605) (lf 1130511268676403222) (lf 15369789605) (lf 15369789605)) (node (lf 3375473) (lf 1071939182068744214) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 1080962875944468532) (lf 10000375941) (lf 10000375941)) (node (lf 127005338427555) (lf 1080987067146436648) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535120453701) (lf 1080980471687282752) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713616) (lf 1130522267014070342) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1433735) (lf 136353670029432) (lf 1433735) (lf 1433735)) (node (lf 1062946280693907620) (lf 7084387492795500675124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353741) (lf 136354475901048) (lf 132506252353741) (lf 132506252353741)) (node (lf 3252619) (lf 6493992579054663139336) (lf 3252619) (lf 3252619))) (node (node (lf 963870386419851398) (lf 1080963976596946998) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12282388643) (lf 7896044233139708969014) (lf 12282388643) (lf 12282388643)) (node (lf 778315) (lf 1130494775062216712) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 738667308863750156) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 7084360464600666636328) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216705591) (lf 1080963973644107830) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504007335) (lf 1130517866014703642) (lf 15504007335) (lf 15504007335)) (node (lf 3473785) (lf 792721499508572192) (lf 3473785) (lf 3473785)))) (node (node (node (lf 40134926016521) (lf 123157517262902) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786647049) (lf 8486313016404165951532) (lf 26940786647049) (lf 26940786647049)) (node (lf 927853687049044106) (lf 1035933474525855808) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 811059) (lf 6051162634893771505672) (lf 811059) (lf 811059))) (node (node (lf 5436219409) (lf 1117018061242564708) (lf 5436219409) (lf 5436219409)) (node (lf 11879702695) (lf 116560312729652) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 1144039663905783908) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 7231889363602151653384) (lf 3244303) (lf 3244303))) (node (node (lf 270345) (lf 1026926278626541632) (lf 270345) (lf 270345)) (node (lf 4228309015) (lf 8855301946572114755638) (lf 4228309015) (lf 4228309015)) (node (lf 140202699579599) (lf 1130493675819008012) (lf 140202699579599) (lf 140202699579599)) (node (lf 3178833) (lf 7674737328758622568468) (lf 3178833) (lf 3178833))) (node (node (lf 15235063971) (lf 7896026211044618059816) (lf 15235063971) (lf 15235063971)) (node (lf 12953452704) (lf 112162668871738) (lf 12953452704) (lf 12953452704)) (node (lf 16711983273) (lf 1130494776941264932) (lf 16711983273) (lf 16711983273)) (node (lf 102265051504698) (lf 8781397866791225835556) (lf 102265051504698) (lf 102265051504698))))) (node (node (node (node (lf 1204357) (lf 123156577706024) (lf 8781541985277836836906) (lf 1204357)) (node (lf 125906229436579) (lf 8486367057400671240232) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747289283) (lf 1144037463137697850) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080994217999302828) (lf 1130512369530224682) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1206973497100812292) (lf 1116994971498381370) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 139652204838984) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 6124994647185017716744) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403111059) (lf 819749700650844204) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783081) (lf 1117009267901005876) (lf 106114751783081) (lf 106114751783081)) (node (lf 119311441748119) (lf 1144039664711090276) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260711) (lf 7969930263337716285448) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 126458065551462) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362510377) (lf 1117004869988712502) (lf 4362510377) (lf 4362510377)) (node (lf 15504023779) (lf 1130512368053829652) (lf 15504023779) (lf 15504023779)) (node (lf 3424615) (lf 7969741119849947774998) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409359877) (lf 98965106786356) (lf 7969930296323065118788) (lf 1409359877)) (node (lf 8412526040113757855876) (lf 963886879764824104) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 1080969471201968192) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203907735759) (lf 138002265882686) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 385035) (lf 15033524296) (lf 385035) (lf 385035)) (node (lf 1351106279510458380) (lf 1144037462198173740) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14966972615) (lf 15034122444) (lf 14966972615) (lf 14966972615)) (node (lf 69826438225983) (lf 6125039683181291503624) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 954862087519248530) (lf 1080962877085319220) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8855301943827497320592) (lf 1035926877456089140) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8120901719) (lf 9372026979807314968678) (lf 8120901719) (lf 8120901719)) (node (lf 3391797) (lf 7453151215494289850380) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 131951865233514) (lf 10805829787) (lf 10805829787)) (node (lf 1414164371814629402) (lf 1035951071812173878) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15369543845) (lf 1130522263792844822) (lf 15369543845) (lf 15369543845)) (node (lf 3482023) (lf 7969885235038023893014) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13221666949) (lf 837769590141796359) (lf 13221666949) (lf 13221666949)) (node (lf 8486285992611741450374) (lf 9371972902526925963304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 8486466149786613104704) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194349) (lf 1130522267282505802) (lf 16175194349) (lf 16175194349))) (node (node (lf 1695919) (lf 1035945568885194763) (lf 1695919) (lf 1695919)) (node (lf 1433647) (lf 9150422829054728552500) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670284) (lf 123159665344598) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3482023) (lf 7674584199774221926408) (lf 3482023) (lf 3482023))) (node (node (lf 188437) (lf 102265050955834) (lf 188437) (lf 188437)) (node (lf 6863008549520194945170) (lf 837769593363054646) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6375956507) (lf 1130511267736879112) (lf 6375956507) (lf 6375956507)) (node (lf 3342661) (lf 792710504392294412) (lf 3342661) (lf 3342661))) (node (node (lf 864779649745649808) (lf 1008905283852206120) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 96114251527134608856825886) (lf 9372026953419035902006) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 131407143526567) (lf 1130493677161185312) (lf 131407143526567) (lf 131407143526567)) (node (lf 3359103) (lf 8781442900588476366880) (lf 3359103) (lf 3359103)))) (node (node (node (lf 756683911430455428) (lf 100064618692662) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 92919941079177) (lf 6863008545114027376684) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724082885) (lf 1080969471202246720) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007267) (lf 630578718783406088) (lf 2007267) (lf 2007267))) (node (node (lf 14026940557) (lf 1144040758250029158) (lf 14026940557) (lf 14026940557)) (node (lf 16040452263) (lf 1035926877187407924) (lf 16040452263) (lf 16040452263)) (node (lf 1098997070630109332) (lf 131955623329898) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522835) (lf 8781442887394336833544) (lf 3522835) (lf 3522835))) (node (node (lf 1269787) (lf 13691486280) (lf 1269787) (lf 1269787)) (node (lf 100617327796375) (lf 116560446947382) (lf 100617327796375) (lf 100617327796375)) (node (lf 1144037465621446814) (lf 137998105034764) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3359063) (lf 6051252714582900473878) (lf 3359063) (lf 3359063))) (node (node (lf 12013887651) (lf 819747498272145448) (lf 12013887651) (lf 12013887651)) (node (lf 5033746499) (lf 1080966172667084858) (lf 5033746499) (lf 5033746499)) (node (lf 131956832239784) (lf 1130514568150859812) (lf 131956832239784) (lf 131956832239784)) (node (lf 117658214293590) (lf 7969786163542802956324) (lf 117658214293590) (lf 117658214293590)))))) (node (node (node (node (node (lf 286725) (lf 10470121578) (lf 999890383050096678) (lf 286725)) (node (lf 55528357437477) (lf 837761894499958824) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 112162669150266) (lf 15235326147) (lf 15235326147)) (node (lf 58830516477995) (lf 137999849865254) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 92368641532036) (lf 1116992772475125814) (lf 92368641532036) (lf 92368641532036)) (node (lf 97318121808009) (lf 8412535047308448284716) (lf 97318121808009) (lf 97318121808009)) (node (lf 130306155323589) (lf 9372062987713613070400) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056371) (lf 5903624711100845686792) (lf 2056371) (lf 2056371))) (node (node (lf 14027071633) (lf 1117024658312331376) (lf 14027071633) (lf 14027071633)) (node (lf 62126769446957) (lf 116561924227124) (lf 62126769446957) (lf 62126769446957)) (node (lf 52232775720983) (lf 1144050659022061688) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244315) (lf 972852292208803848) (lf 3244315) (lf 3244315))) (node (node (lf 102815008792731) (lf 14228750492) (lf 102815008792731) (lf 102815008792731)) (node (lf 100617260679318) (lf 100062672257078) (lf 100617260679318) (lf 100617260679318)) (node (lf 123710025179297) (lf 1130522263121756172) (lf 123710025179297) (lf 123710025179297)) (node (lf 3473755) (lf 7969714098252183502870) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1335431) (lf 1080956278874701864) (lf 1071964470836232254) (lf 1335431)) (node (lf 125906229469349) (lf 112161460912168) (lf 125906229469349) (lf 125906229469349)) (node (lf 125907840311429) (lf 9371981919621785370682) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929839) (lf 1130534359763107882) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 95118293049477) (lf 105560230330375) (lf 95118293049477) (lf 95118293049477)) (node (lf 6862972516324592599178) (lf 123158993928236) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731147) (lf 136354475212872) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 7305586267904576503816) (lf 7986798679) (lf 7986798679))) (node (node (lf 7748434236364146507923) (lf 1080958479038808108) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 9150548929844295155764) (lf 132503030833321) (lf 132503030833321)) (node (lf 122609976631447) (lf 136354475212906) (lf 122609976631447) (lf 122609976631447)) (node (lf 3244331) (lf 8781650052977196253192) (lf 3244331) (lf 3244331))) (node (node (lf 1302559) (lf 1117010365802020950) (lf 1302559) (lf 1302559)) (node (lf 991285) (lf 1035944474742407222) (lf 991285) (lf 991285)) (node (lf 1035953273856082082) (lf 1130488178931875862) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3441003) (lf 792716001950433302) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 123157383012404) (lf 8781623065464292442182) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 1080980470076669992) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127008023044291) (lf 1080976073640771648) (lf 127008023044291) (lf 127008023044291)) (node (lf 1144046262788341934) (lf 1130512371275055172) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1302673) (lf 14228750471) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 918834391621746740) (lf 95119232770189) (lf 95119232770189)) (node (lf 1513271052884099144) (lf 136353670594680) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 140204511707358) (lf 7453205256490795139080) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 5838921751) (lf 100066027700278) (lf 5838921751) (lf 5838921751)) (node (lf 3959857203) (lf 1144013269855191092) (lf 3959857203) (lf 3959857203)) (node (lf 136904298930389) (lf 9372063014101892137072) (lf 136904298930389) (lf 136904298930389)) (node (lf 3391803) (lf 5903633720499123699724) (lf 3391803) (lf 3391803))) (node (node (lf 14966579351) (lf 918828893258219560) (lf 14966579351) (lf 14966579351)) (node (lf 1126002723126591642) (lf 8486529194683838267446) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 61029808136231) (lf 1130494776270176282) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506547) (lf 720660606935629850) (lf 3506547) (lf 3506547)))) (node (node (node (lf 581639) (lf 100064618414134) (lf 581639) (lf 581639)) (node (lf 26940786663461) (lf 1144006672785424424) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 1035951072483262528) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177937) (lf 1130534362313244752) (lf 16175177937) (lf 16175177937))) (node (node (lf 3288473613) (lf 15033524330) (lf 3288473613) (lf 3288473613)) (node (lf 3154468903) (lf 1008911881727377460) (lf 3154468903) (lf 3154468903)) (node (lf 712787) (lf 126458871316582) (lf 712787) (lf 712787)) (node (lf 3326217) (lf 747672309095251976) (lf 3326217) (lf 3326217))) (node (node (lf 5972877321) (lf 1080966175620202554) (lf 5972877321) (lf 5972877321)) (node (lf 99517816152213) (lf 918839889314185270) (lf 99517816152213) (lf 99517816152213)) (node (lf 8523603999) (lf 1130525561388253192) (lf 8523603999) (lf 8523603999)) (node (lf 3293511) (lf 675621312126959636) (lf 3293511) (lf 3293511))) (node (node (lf 1335331) (lf 9150395800859894513704) (lf 1335331) (lf 1335331)) (node (lf 4362592289) (lf 1008911882130030650) (lf 4362592289) (lf 4362592289)) (node (lf 16711999717) (lf 1130511269347491872) (lf 16711999717) (lf 16711999717)) (node (lf 3506559) (lf 8781532972581023940640) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 810740301231980584) (lf 7674737338654227218470) (lf 548875)) (node (lf 88255274378863047984037892) (lf 9371783751342576058408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1080980471284629562) (lf 14161633475) (lf 14161633475)) (node (lf 1630361895557480490) (lf 1130517866820010022) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 614411) (lf 864793387331960839) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 837764093523214380) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1062963875027697860) (lf 136353133035592) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1126034062429536434) (lf 666607515802435592) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 1812111379) (lf 864783497901375528) (lf 1812111379) (lf 1812111379)) (node (lf 91882494649641645491191848) (lf 1144026467618766900) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 65427317907527) (lf 1080987070233444438) (lf 65427317907527) (lf 65427317907527)) (node (lf 3178789) (lf 7453367386077380771848) (lf 3178789) (lf 3178789))) (node (node (lf 837756402579759242) (lf 126457528680550) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 8120623157) (lf 116561924243510) (lf 8120623157) (lf 8120623157)) (node (lf 123709958062240) (lf 1130488178797658132) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375461) (lf 6272631657866327261206) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1597579) (lf 864785690750451719) (lf 972888576092618814) (lf 1597579)) (node (lf 125905692565637) (lf 92366090862632) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026932878448541828) (lf 9372026955618059157562) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 69826438324303) (lf 1130514568956166192) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 6346382602072256233604) (lf 1144019867797536832) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837765199679471754) (lf 1080980470345105452) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448523) (lf 1080990361923141704) (lf 14027448523) (lf 14027448523)) (node (lf 206716307161176) (lf 8191029983444245594120) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 117110136283283) (lf 98966516072500) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751733905) (lf 123157382774836) (lf 106114751733905) (lf 106114751733905)) (node (lf 999917878962176150) (lf 1144050659827368056) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3391789) (lf 6051198665889813790732) (lf 3391789) (lf 3391789))) (node (node (lf 6375612447) (lf 131956428996720) (lf 6375612447) (lf 6375612447)) (node (lf 991273) (lf 1144030865799495734) (lf 991273) (lf 991273)) (node (lf 1603336999258325028) (lf 1130496975025029142) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3285391) (lf 936831191234363414) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 1035926877187244043) (lf 10000343173) (lf 10000343173)) (node (lf 100617059377319) (lf 8412679160297501147176) (lf 100617059377319) (lf 100617059377319)) (node (lf 1035945575395639430) (lf 1026937276158738496) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1144045712428351662) (lf 1130534361507938372) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1433739) (lf 15034122379) (lf 1433739) (lf 1433739)) (node (lf 130304007577741) (lf 819754095341912116) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396716465226540187664) (lf 126458871251046) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3187075) (lf 8781370829800298774536) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 123157517402166) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12148170915) (lf 837769591081353270) (lf 12148170915) (lf 12148170915)) (node (lf 136354006221012) (lf 1130488177992351752) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277119) (lf 7674521151578461880332) (lf 3277119) (lf 3277119))) (node (node (lf 106113677910173) (lf 9150359772062875484200) (lf 106113677910173) (lf 106113677910173)) (node (lf 69823350956087) (lf 1035927976967716918) (lf 69823350956087) (lf 69823350956087)) (node (lf 13208400242012120989734) (lf 1130511268944838682) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408249) (lf 8781388857392947822624) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1630343) (lf 116560447496246) (lf 1630343) (lf 1630343)) (node (lf 26940786663433) (lf 7084360466799689891884) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328513094792527882) (lf 1144037463540351040) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1085498367919390896) (lf 5460866824533992112136) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5435957257) (lf 139653010219134) (lf 5435957257) (lf 5435957257)) (node (lf 7449468967) (lf 8855301945472603127860) (lf 7449468967) (lf 7449468967)) (node (lf 14430134467) (lf 139653010849918) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 7674593206973476683784) (lf 3293453) (lf 3293453))) (node (node (lf 172041) (lf 112163072213056) (lf 172041) (lf 172041)) (node (lf 134152566636692) (lf 8412580088802280210486) (lf 134152566636692) (lf 134152566636692)) (node (lf 123710025162911) (lf 1130485979237498892) (lf 123710025162911) (lf 123710025162911)) (node (lf 3244363) (lf 720657308400746516) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 819747495990444072) (lf 11208532131) (lf 11208532131)) (node (lf 1581232) (lf 8855301948771138011194) (lf 1581232) (lf 1581232)) (node (lf 16711999657) (lf 1130522264463933472) (lf 16711999657) (lf 16711999657)) (node (lf 98966516621364) (lf 6494001601647080685604) (lf 98966516621364) (lf 98966516621364))))) (node (node (node (node (lf 77978150488493595035746308) (lf 92363808899083) (lf 1071950177185021994) (lf 77978150488493595035746308)) (node (lf 125905424130211) (lf 7896071247040891846696) (lf 125905424130211) (lf 125905424130211)) (node (lf 1459205866317692932) (lf 123157785428026) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 15906676941) (lf 1130500274902138922) (lf 15906676941) (lf 15906676941))) (node (node (lf 1663115) (lf 1035930178205564986) (lf 1663115) (lf 1663115)) (node (lf 32438747488291) (lf 954868685662060588) (lf 32438747488291) (lf 32438747488291)) (node (lf 1062963875027648652) (lf 14227947592) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2007221) (lf 7969660047360073564168) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 123156577878056) (lf 10403094675) (lf 10403094675)) (node (lf 97318524526761) (lf 1035944474608189492) (lf 97318524526761) (lf 97318524526761)) (node (lf 103367511405016791359471638) (lf 125359358820452) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162407) (lf 7674737322161552801800) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 139651668213886) (lf 88521223397517) (lf 88521223397517)) (node (lf 450601) (lf 1035940076695896118) (lf 450601) (lf 450601)) (node (lf 6913040483) (lf 1130496974890811412) (lf 6913040483) (lf 6913040483)) (node (lf 3539301) (lf 8191093041535610290198) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 819754097288069172) (lf 1071975465952673854) (lf 7158066364012550996100)) (node (lf 8412490009117514285188) (lf 116561924128808) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687899719) (lf 123158187802688) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 1130534360165761072) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253969) (lf 117656804573256) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 1026943871886327852) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 1144046255204073544) (lf 13893198023) (lf 13893198023)) (node (lf 2056429) (lf 693629113566707720) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 123157383184436) (lf 117110136283269) (lf 117110136283269)) (node (lf 7084346957107568115856) (lf 1026919678201331764) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1777753) (lf 9372063007504822370404) (lf 1777753) (lf 1777753)) (node (lf 3244337) (lf 666609714825691148) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 126454307045478) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 963870382929657910) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 1130512368188047382) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408241) (lf 7305793441184017317910) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 1116991672695062580) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 1117015864165466152) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 1117009268706312256) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723713584) (lf 1130525565549002822) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1695879) (lf 136353670062200) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907596) (lf 954865387663999028) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 123709085556881) (lf 139653010784382) (lf 123709085556881) (lf 123709085556881)) (node (lf 3293443) (lf 7231862342004387381256) (lf 3293443) (lf 3293443))) (node (node (lf 7896026205551422750854) (lf 1116992773615976502) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12282388627) (lf 1008908583326662710) (lf 12282388627) (lf 12282388627)) (node (lf 778267) (lf 1130496974085505032) (lf 778267) (lf 778267)) (node (lf 3178821) (lf 7969732107153134878732) (lf 3178821) (lf 3178821))) (node (node (lf 123705863938193) (lf 810740296735686696) (lf 123705863938193) (lf 123705863938193)) (node (lf 69823216705583) (lf 1116992771199942710) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911047) (lf 1130522264061280282) (lf 16040911047) (lf 16040911047)) (node (lf 3187075) (lf 7231916398394055458848) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4899282953) (lf 1026920779927552054) (lf 4899282953) (lf 4899282953)) (node (lf 2751766537) (lf 810742498040643628) (lf 2751766537) (lf 2751766537)) (node (lf 113263389532298) (lf 8855473088855513284672) (lf 113263389532298) (lf 113263389532298)) (node (lf 679987) (lf 6124949611188743929864) (lf 679987) (lf 679987))) (node (node (lf 9731940489) (lf 126450951569419) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 963869282075738164) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530389) (lf 126458065141862) (lf 119311307530389) (lf 119311307530389)) (node (lf 3260687) (lf 7305676339897124077576) (lf 3260687) (lf 3260687))) (node (node (lf 5972959241) (lf 105563586117696) (lf 5972959241) (lf 5972959241)) (node (lf 3691307031) (lf 9150449851752004452406) (lf 3691307031) (lf 3691307031)) (node (lf 140202699579551) (lf 1130494775330652172) (lf 140202699579551) (lf 140202699579551)) (node (lf 3211601) (lf 5903651740395191353366) (lf 3211601) (lf 3211601))) (node (node (lf 11476983971) (lf 1008906383363850280) (lf 11476983971) (lf 11476983971)) (node (lf 1597507) (lf 116560715382842) (lf 1597507) (lf 1597507)) (node (lf 16712081577) (lf 1130496975964553252) (lf 16712081577) (lf 16712081577)) (node (lf 10470121544) (lf 765702100767555620) (lf 10470121544) (lf 10470121544))))) (node (node (node (node (lf 1335429) (lf 123156577738792) (lf 972874282441359408) (lf 1335429)) (node (lf 99517413531813) (lf 864783494545932328) (lf 99517413531813) (lf 99517413531813)) (node (lf 125907840311491) (lf 9371972912422530613306) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 105557948629003) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 90068884532267570048622602) (lf 9371810775139363586092) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 123159664312392) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 6272568599774962565128) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 837764099160358956) (lf 12013723795) (lf 12013723795)) (node (lf 132503030849705) (lf 1144030865665278004) (lf 132503030849705) (lf 132503030849705)) (node (lf 122610110881991) (lf 1080990369439416422) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309863) (lf 8191291192222633558024) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575444) (lf 14228357226) (lf 87971467575444) (lf 87971467575444)) (node (lf 532533) (lf 1144026467752984630) (lf 532533) (lf 532533)) (node (lf 15369789635) (lf 1130514567077117972) (lf 15369789635) (lf 15369789635)) (node (lf 3457383) (lf 8191102048734865047574) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 98965375221812) (lf 8191327254005001420868) (lf 2483101701)) (node (lf 1368103) (lf 123159530766376) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768226848774) (lf 1116998268757803072) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203907735727) (lf 138002668585022) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 647199) (lf 126450682888203) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 1144008871808679980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 16040714439) (lf 125358554316900) (lf 16040714439) (lf 16040714439)) (node (lf 1720444884563640414) (lf 6493974564656153624584) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 954862087049461892) (lf 1116991674104348724) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8855301943827497287824) (lf 9150620987438333214772) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 8120901705) (lf 9372063008604333998182) (lf 8120901705) (lf 8120901705)) (node (lf 3473717) (lf 7674512144379207122956) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 136349911810154) (lf 10805829783) (lf 10805829783)) (node (lf 1414162721943142426) (lf 123157516992566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 130307497435301) (lf 1130525562327777302) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359091) (lf 8191291199919214952470) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 864791188308672519) (lf 13221798021) (lf 13221798021)) (node (lf 8486322021408760414342) (lf 1035920280386322472) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933166964745) (lf 963875880487796800) (lf 48933166964745) (lf 48933166964745)) (node (lf 132507192107185) (lf 1130525565817438282) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600842271574581133446) (lf 1117010364392734806) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719403) (lf 864790089333997620) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 117661972119638) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3178761) (lf 8191093033839028895752) (lf 3178761) (lf 3178761))) (node (node (lf 2214780937) (lf 112162669559866) (lf 2214780937) (lf 2214780937)) (node (lf 1482805) (lf 8855274924974350483510) (lf 1482805) (lf 1482805)) (node (lf 5570650139) (lf 1130512367248523272) (lf 5570650139) (lf 5570650139)) (node (lf 3162439) (lf 7969786150348663422988) (lf 3162439) (lf 3162439))) (node (node (lf 1008894837821505680) (lf 8412526037910170271784) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 96114251527134608588390430) (lf 9372062982216054931510) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 127008828350631) (lf 1130494776672829472) (lf 127008828350631) (lf 127008828350631)) (node (lf 3383707) (lf 936836688792502304) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79174032212100) (lf 100064887128118) (lf 79174032212100) (lf 79174032212100)) (node (lf 11342766245) (lf 7084369473998944649260) (lf 11342766245) (lf 11342766245)) (node (lf 130306155323595) (lf 1116998268758081600) (lf 130306155323595) (lf 130306155323595)) (node (lf 2007251) (lf 7231754255613330292744) (lf 2007251) (lf 2007251))) (node (node (lf 10805715081) (lf 1144040757645852683) (lf 10805715081) (lf 10805715081)) (node (lf 1071953480082866342) (lf 98963160629300) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9002984002601856041108) (lf 136353669906538) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 882780298319216648) (lf 3227927) (lf 3227927))) (node (node (lf 3959676955) (lf 14228357192) (lf 3959676955) (lf 3959676955)) (node (lf 12282380454) (lf 963870381587365942) (lf 12282380454) (lf 12282380454)) (node (lf 1144037465621381278) (lf 1130511268005314572) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3408215) (lf 720658407912374294) (lf 3408215) (lf 3408215))) (node (node (lf 15235113123) (lf 8855256902879259574312) (lf 15235113123) (lf 15235113123)) (node (lf 6644359235) (lf 1116994970222919738) (lf 6644359235) (lf 6644359235)) (node (lf 136354878750888) (lf 1130525563267301412) (lf 136354878750888) (lf 136354878750888)) (node (lf 15033663627) (lf 1071946878650138660) (lf 15033663627) (lf 15033663627)))))) (node (node (node (node (node (lf 548869) (lf 131951865454704) (lf 1071947978161766438) (lf 548869)) (node (lf 55528894308389) (lf 954865386858692648) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1144026468021420090) (lf 13624729795) (lf 13624729795)) (node (lf 1630363545429098570) (lf 1130511269750145062) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 106507) (lf 1144014369970962486) (lf 106507) (lf 106507)) (node (lf 11879653541) (lf 819749697295401004) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 14228750408) (lf 114912724033677) (lf 114912724033677)) (node (lf 1859795) (lf 6124985639985762959368) (lf 1859795) (lf 1859795))) (node (node (lf 14027202705) (lf 1144050654123114616) (lf 14027202705) (lf 14027202705)) (node (lf 62125695672337) (lf 123158993993780) (lf 62125695672337) (lf 62125695672337)) (node (lf 48934106488855) (lf 1026943874704900182) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293467) (lf 999873890375680008) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 117661435658326) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362526773) (lf 1080963973643829302) (lf 4362526773) (lf 4362526773)) (node (lf 123710025113761) (lf 1130525561656688652) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277151) (lf 8191075027137100775446) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1597575) (lf 1116985075625295912) (lf 936857579513495614) (lf 1597575)) (node (lf 125905424130181) (lf 116559507423272) (lf 125905424130181) (lf 125905424130181)) (node (lf 125908377182341) (lf 1080966172667363386) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826572574823) (lf 138000520953904) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112710479093893) (lf 1116998269764829248) (lf 112710479093893) (lf 112710479093893)) (node (lf 783720904639398026) (lf 963886880033259564) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989319) (lf 139653010145352) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 7453160220494521352200) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 1116987276057837612) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 9371909858729212428340) (lf 106114751766673) (lf 106114751766673)) (node (lf 118211661586583) (lf 139653010145386) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309867) (lf 5534689831825006821388) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 125359359230052) (lf 2214846491) (lf 2214846491)) (node (lf 532521) (lf 116560447225910) (lf 532521) (lf 532521)) (node (lf 1876069) (lf 1130491477466808342) (lf 1876069) (lf 1876069)) (node (lf 3457387) (lf 8781442895090918227990) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 123157383045172) (lf 8781650087062056714310) (lf 2483200005)) (node (lf 88859811120685952419553286) (lf 1117009267095699496) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 1117004870659801152) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080995317645164718) (lf 1130517868833275972) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 15034056843) (lf 1433745) (lf 1433745)) (node (lf 130303739125925) (lf 954863188640710708) (lf 130303739125925) (lf 130303739125925)) (node (lf 1513254010252492816) (lf 139652205478014) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 17114808558) (lf 7674566185375712411656) (lf 17114808558) (lf 17114808558))) (node (node (lf 84023517546408279781031942) (lf 112162401124406) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3959873587) (lf 9150666023434607001652) (lf 3959873587) (lf 3959873587)) (node (lf 1117015867454570708) (lf 1130480481410842632) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3473723) (lf 6051207673089068548108) (lf 3473723) (lf 3473723))) (node (node (lf 999887088878043286) (lf 954857690277183528) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 35738356244535) (lf 1026920777712959542) (lf 35738356244535) (lf 35738356244535)) (node (lf 65427854647335) (lf 1130496975293464602) (lf 65427854647335) (lf 65427854647335)) (node (lf 3539315) (lf 8191102050933888303130) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1122439) (lf 100060390408203) (lf 1122439) (lf 1122439)) (node (lf 2751782949) (lf 9150666016837537234984) (lf 2751782949) (lf 2751782949)) (node (lf 1663051) (lf 123158188081216) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 1130525566756962392) (lf 16175177905) (lf 16175177905))) (node (node (lf 5435957261) (lf 131956428824688) (lf 5435957261) (lf 5435957261)) (node (lf 4228243499) (lf 8412580087702768582708) (lf 4228243499) (lf 4228243499)) (node (lf 14430150867) (lf 15034122346) (lf 14430150867) (lf 14430150867)) (node (lf 3178765) (lf 7231871349203642138632) (lf 3178765) (lf 3178765))) (node (node (lf 729111) (lf 1116994972639232058) (lf 729111) (lf 729111)) (node (lf 134152566751396) (lf 954868686333149238) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913288357382309134366) (lf 1130534357481406472) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3342663) (lf 7305586274501646270484) (lf 3342663) (lf 3342663))) (node (node (lf 2617548835) (lf 9371756729744811786280) (lf 2617548835) (lf 2617548835)) (node (lf 35738356162593) (lf 8412580091001303466042) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504023721) (lf 1130512368859136032) (lf 15504023721) (lf 15504023721)) (node (lf 9060286475) (lf 7969885240535582031904) (lf 9060286475) (lf 9060286475))))) (node (node (node (node (lf 286739) (lf 819747500218302504) (lf 792726997066711082) (lf 286739)) (node (lf 88255274414891845003001860) (lf 864783492264230952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15235375299) (lf 1144030866067931194) (lf 15235375299) (lf 15235375299)) (node (lf 16175177957) (lf 1130522264866586662) (lf 16175177957) (lf 16175177957))) (node (node (lf 1155211) (lf 864793387331960843) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 918836590108164140) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 139651667968072) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2040053) (lf 7231790284410349322248) (lf 2040053) (lf 2040053))) (node (node (lf 1812127763) (lf 92369446305832) (lf 1812127763) (lf 1812127763)) (node (lf 91882494582086001678942224) (lf 963886880570130484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 1117015867252473942) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195173) (lf 7674728314962298044424) (lf 3195173) (lf 3195173))) (node (node (lf 837755303000948874) (lf 13691486314) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 4362526761) (lf 963882482657837110) (lf 4362526761) (lf 4362526761)) (node (lf 123709957996704) (lf 1130491477332590612) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391845) (lf 6493992586751244533782) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1335443) (lf 1026915282369413164) (lf 972891874627551294) (lf 1335443)) (node (lf 125906229436549) (lf 1080956277062434856) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276495052932) (lf 9372062984415078187066) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 110620845065368920025317422) (lf 1130517867491098672) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7526974222789667537028) (lf 13691347016) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 1117009267364134956) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 1144040757645852744) (lf 14027448519) (lf 14027448519)) (node (lf 16712106200) (lf 8781325793804024987656) (lf 16712106200) (lf 16712106200))) (node (node (lf 99516339626117) (lf 112162266906676) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607913) (lf 1080987067951743028) (lf 132504104607913) (lf 132504104607913)) (node (lf 972895731106496662) (lf 9150621013826612281444) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3522861) (lf 6124985642184786214924) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 136354475507832) (lf 2080595991) (lf 2080595991)) (node (lf 11511308769138041061416) (lf 1008923976489680950) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 195719848296484) (lf 1130500273559961622) (lf 195719848296484) (lf 195719848296484)) (node (lf 3309935) (lf 972859988790198294) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 98965107064884) (lf 11074084997) (lf 11074084997)) (node (lf 127005338443943) (lf 1026943871617892392) (lf 127005338443943) (lf 127005338443943)) (node (lf 1035945575865442438) (lf 1035944475413495872) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1974385) (lf 1130514570432561222) (lf 1974385) (lf 1974385))) (node (node (lf 1695883) (lf 125358553784420) (lf 1695883) (lf 1695883)) (node (lf 130303739076749) (lf 9150404814656219037748) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085573325) (lf 15034056810) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 6125057697579801018376) (lf 3195139) (lf 3195139))) (node (node (lf 963857191810515078) (lf 1026920781068402742) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 918836590779252790) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007638) (lf 1130491476527284232) (lf 136354476007638) (lf 136354476007638)) (node (lf 3309887) (lf 6272586616372495335436) (lf 3309887) (lf 3309887))) (node (node (lf 123705863954589) (lf 6715425583125804515368) (lf 123705863954589) (lf 123705863954589)) (node (lf 69823350956063) (lf 8855473083357955145782) (lf 69823350956063) (lf 69823350956063)) (node (lf 16040911075) (lf 1130512368456482842) (lf 16040911075) (lf 16040911075)) (node (lf 3424633) (lf 6272640670563140157472) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122313) (lf 963870384875814966) (lf 1122313) (lf 1122313)) (node (lf 2751782921) (lf 954862088592195628) (lf 2751782921) (lf 2751782921)) (node (lf 113813212455107) (lf 9150611986836148224064) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 5534653800828964536328) (lf 974947) (lf 974947))) (node (node (lf 3288604689) (lf 139653010251902) (lf 3288604689) (lf 3288604689)) (node (lf 7449600047) (lf 9150449850652492824628) (lf 7449600047) (lf 7449600047)) (node (lf 14430134419) (lf 125358553514084) (lf 14430134419) (lf 14430134419)) (node (lf 3162383) (lf 8781397851398063046664) (lf 3162383) (lf 3162383))) (node (node (lf 5972860937) (lf 116561118724160) (lf 5972860937) (lf 5972860937)) (node (lf 1499191) (lf 8486367065097252634678) (lf 1499191) (lf 1499191)) (node (lf 140202833862863) (lf 1130488178260787212) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293515) (lf 7305793440084505690132) (lf 3293515) (lf 3293515))) (node (node (lf 11476967587) (lf 918834390816440360) (lf 11476967587) (lf 11476967587)) (node (lf 1581216) (lf 9150449853951027707962) (lf 1581216) (lf 1581216)) (node (lf 16712081637) (lf 1130525562998865952) (lf 16712081637) (lf 16712081637)) (node (lf 100066028216374) (lf 747687702258040868) (lf 100066028216374) (lf 100066028216374))))) (node (node (node (node (lf 1106053) (lf 92368305455144) (lf 7674728333653995716650) (lf 1106053)) (node (lf 99517413499043) (lf 1008911880922071080) (lf 99517413499043) (lf 99517413499043)) (node (lf 11953940559313576148996) (lf 1080987068354396218) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 138000118300714) (lf 15906676909) (lf 15906676909))) (node (node (lf 1155085) (lf 102263641948218) (lf 1155085) (lf 1155085)) (node (lf 58827831894059) (lf 8486367059599694495788) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695823) (lf 131955623329864) (lf 1695823) (lf 1695823)) (node (lf 8523817079) (lf 5903633718300100444168) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013707411) (lf 1116985077034582056) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 116560313008180) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215052822) (lf 1080989269927788644) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211559) (lf 7969885227341442498568) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 15034122396) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120623145) (lf 112162400714806) (lf 8120623145) (lf 8120623145)) (node (lf 7181475939) (lf 1130500273425743892) (lf 7181475939) (lf 7181475939)) (node (lf 3359079) (lf 7305658333195195957270) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 819754097556504628) (lf 7674737355146901635140) (lf 1089541)) (node (lf 8412526037914533249156) (lf 123158993895464) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 1026926274868215872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735783) (lf 138001863180350) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 385041) (lf 117657073008712) (lf 385041) (lf 385041)) (node (lf 26941055082509) (lf 1080987067414872108) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 1144050653250650184) (lf 14966972619) (lf 14966972619)) (node (lf 16779215084) (lf 7674539163777948139528) (lf 16779215084) (lf 16779215084))) (node (node (lf 810733704834072708) (lf 1026919681556774964) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8855301943827497320616) (lf 9150611980239078457396) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 66526426882121) (lf 1117019159479009382) (lf 66526426882121) (lf 66526426882121)) (node (lf 3309873) (lf 7231790286609372577804) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 1117019161895043174) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 9371909859828724056118) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 1130514567211335702) (lf 15906676933) (lf 15906676933)) (node (lf 3441009) (lf 7674728322658879438870) (lf 3441009) (lf 3441009)))) (node (node (node (lf 13221601413) (lf 1116991672963498036) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 1144037461929738280) (lf 127005875364007) (lf 127005875364007)) (node (lf 40136939708425) (lf 1144030866470584384) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792661942320) (lf 1130534361642156102) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 1433759) (lf 123159664713814) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 1008908583192444980) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 132505178579089) (lf 1144040762880540774) (lf 132505178579089) (lf 132505178579089)) (node (lf 3318163) (lf 7305649318299359805448) (lf 3318163) (lf 3318163))) (node (node (lf 2214780949) (lf 1144014371380248630) (lf 2214780949) (lf 2214780949)) (node (lf 12550824099) (lf 8412553067204515938358) (lf 12550824099) (lf 12550824099)) (node (lf 614427) (lf 1130500272620437512) (lf 614427) (lf 614427)) (node (lf 3195205) (lf 765688906628022284) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454621) (lf 954862088323760168) (lf 123708011454621) (lf 123708011454621)) (node (lf 69823216705567) (lf 1144014369366818870) (lf 69823216705567) (lf 69823216705567)) (node (lf 16040911015) (lf 1130525562596212762) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 7305703374689027883040) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605864921497911300) (lf 1035927978913873974) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288670217) (lf 9150395803058917769260) (lf 3288670217) (lf 3288670217)) (node (lf 112163810721930) (lf 9150620994035402981440) (lf 112163810721930) (lf 112163810721930)) (node (lf 1666396739890462770) (lf 6272523563778688778248) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10805715085) (lf 1080990361923141643) (lf 10805715085) (lf 10805715085)) (node (lf 11745452199) (lf 123157382496308) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 1080990368634110054) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455))) (node (node (lf 729121) (lf 1116998271174115392) (lf 729121) (lf 729121)) (node (lf 7986405415) (lf 9371810780636921724982) (lf 7986405415) (lf 7986405415)) (node (lf 1144037465621446862) (lf 1130496974353940492) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3244369) (lf 693636810148102166) (lf 3244369) (lf 3244369))) (node (node (lf 12013854883) (lf 8412535045109425029160) (lf 12013854883) (lf 12013854883)) (node (lf 4765294659) (lf 1035930175722291258) (lf 4765294659) (lf 4765294659)) (node (lf 136355549855972) (lf 1130500274499485732) (lf 136355549855972) (lf 136355549855972)) (node (lf 14228357255) (lf 7969759141945038684196) (lf 14228357255) (lf 14228357255))))) (node (node (node (node (lf 1597573) (lf 1026913083346157608) (lf 891820483057057854) (lf 1597573)) (node (lf 95119098552453) (lf 8855301938875533361192) (lf 95119098552453) (lf 95119098552453)) (node (lf 125908377182403) (lf 1035930175990972474) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 1130517867088445482) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 95118293082253) (lf 105562444988480) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 116559775858732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 125359358771272) (lf 7449747535) (lf 7449747535)) (node (lf 8523800679) (lf 6493929528659879837704) (lf 8523800679) (lf 8523800679))) (node (node (lf 14161207443) (lf 116559776546860) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 1008923976355463220) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610110881943) (lf 1117019166458445926) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326247) (lf 8781587002582412951560) (lf 3326247) (lf 3326247))) (node (node (lf 87971467575436) (lf 131955623690352) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120705077) (lf 963886880704348214) (lf 8120705077) (lf 8120705077)) (node (lf 15369789603) (lf 1130517865612050452) (lf 15369789603) (lf 15369789603)) (node (lf 3506535) (lf 6494019608349008805910) (lf 3506535) (lf 3506535)))) (node (node (node (lf 4630585349) (lf 116560313245748) (lf 8781623064364780814404) (lf 4630585349)) (node (lf 56628540153895) (lf 1026937274548125736) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821735768159698950) (lf 1144019866924679232) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773452495) (lf 138003205521470) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81605370723245044590002182) (lf 9329000520) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 9150666019036560490540) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040845519) (lf 126458065944678) (lf 16040845519) (lf 16040845519)) (node (lf 1720444884563640382) (lf 720650711330979848) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 954862087519248516) (lf 1144013271868620852) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 8855301943827363070096) (lf 9371981916323250487348) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 123709622509781) (lf 1117024657037197418) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227961) (lf 7969660049559096819724) (lf 3227961) (lf 3227961))) (node (node (lf 14966595743) (lf 1144046257217454192) (lf 14966595743) (lf 14966595743)) (node (lf 137451504287914) (lf 1080987068085960758) (lf 137451504287914) (lf 137451504287914)) (node (lf 9003074083391570215076) (lf 1130534358420930582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391859) (lf 8781587010278994346006) (lf 3391859) (lf 3391859)))) (node (node (node (lf 73735) (lf 864791193073483830) (lf 73735) (lf 73735)) (node (lf 8486322024707362447494) (lf 8855473075661373751336) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852101) (lf 9150548936441364922432) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194321) (lf 1130534361910591562) (lf 16175194321) (lf 16175194321))) (node (node (lf 1187857) (lf 125359359058020) (lf 1187857) (lf 1187857)) (node (lf 3288719399) (lf 918839889179967540) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360118928) (lf 1080981572541087830) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3211529) (lf 8781388844198808289288) (lf 3211529) (lf 3211529))) (node (node (lf 270359) (lf 116560716070970) (lf 270359) (lf 270359)) (node (lf 3557187621) (lf 9150422830154240180278) (lf 3557187621) (lf 3557187621)) (node (lf 1558297153620230170) (lf 1130514566271811592) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3211591) (lf 1071933684510605324) (lf 3211591) (lf 3211591))) (node (node (lf 1008911880453079196) (lf 8486313014205142695976) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 96114251522628260181950494) (lf 864793387868880954) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 131407143297191) (lf 1130496975696117792) (lf 131407143297191) (lf 131407143297191)) (node (lf 3408255) (lf 972865486348337184) (lf 3408255) (lf 3408255)))) (node (node (node (lf 756683911430455428) (lf 1080963975187660854) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 97318121824393) (lf 819749695013699628) (lf 97318121824393) (lf 97318121824393)) (node (lf 114912724082829) (lf 1144019866924957760) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7305541231908302716936) (lf 2007219) (lf 2007219))) (node (node (lf 11879456905) (lf 136348770959466) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 1080962874132201524) (lf 1450033) (lf 1450033)) (node (lf 1098995421161226388) (lf 139652204839018) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 891787497708175368) (lf 3277079) (lf 3277079))) (node (node (lf 3959644179) (lf 15033663560) (lf 3959644179) (lf 3959644179)) (node (lf 12282380438) (lf 123157516714038) (lf 12282380438) (lf 12282380438)) (node (lf 9371954918370892693662) (lf 1130512367516958732) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3424599) (lf 7231844335302459260950) (lf 3424599) (lf 3424599))) (node (node (lf 8338730055520019054755) (lf 9150404808059149271080) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 1144016568389795898) (lf 13356277955) (lf 13356277955)) (node (lf 136355549855912) (lf 1130534359360454692) (lf 136355549855912) (lf 136355549855912)) (node (lf 125354795688036) (lf 891803990382592038) (lf 125354795688036) (lf 125354795688036)))))))
set_option maxRecDepth 524288 in
private def p41839 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x382a905c26b1b8941c68388d4ca41309ac7085207809e01f2902c6b10c9a17ac324520389660372900c4bf0af947fe1fd8014a3fb013404051e1894e128c8f05101818a032c8804d919b22055c6d451fb8d621914326864f092e45728fcc0bf22561c8a8f3c7d50e41471e8f391c71aed42d602790b4a3ef05746da51f59c3a42cc70d51f3a3a647c601c809aa3df07ac2e28248a3db1f2438c51eb81d603946a351e984ca09b46a851e7856e0acc6fa46e18f921b828f2cd5f216635728f1c6031c15478670590b31c11458603080bf22c2051a8efc0f3017d1d0e3ee8742a3bb04148edc58903c147662008494a3af03ac07291512232351a8eac3751799474e04a90b308ea35fc23f8e50a3a303bc0758d4ea39f1ac46398c750c4e31fa8e6c1e70485472e39191c9a2d20c3a8e3c2b11ae5471670585c51c9d45ae8b5809ca3871f5c37451c1a20e0c3a8dfd1190cd946f66e28dd10b8a42cc6e751bba33a42328dcd0530f1946de72891791cc546d66bf91791b0d44762d58677223a1e328d9c055015946c602590f6a35f022c03181eb23060a6c38b91ad8fae1c8a8afd15f0e3146ae0eb83f2a353018c8c15179897645e28d3c17d184146960d380bf0136468e37787d50dcd4686047804b0159467e35986b1184a188460f519d80d2466e03e9199809601340d046cd80721b5c03b82430dba004c366875d087144662569118a32f12942548e4ea2af1d9c36cc0bf0db21be236bc7150e3a1b3436b86dd0eca455a8cac6f3017d464e8a882e30d66454c6e38e1b1c3e35542548651184205f4369c0bf0dde1bcc36686d30dba1d848abd15700ed464605f84390de6463e3e48760a31b0b14154518b8e3a1e243b2518980c601947045187896e16028c2c1e50559460e0f58242a3030fec21f5119811e44628bfc3fb0a1e10fa8bcc6b122f145f601782aca2f7451c6f051798a5216028bbc4a5095245d671690b31c5508ee048823aa2e701348455171a16639528b7cdcf216637428b6c0fd22d941f6027907ca2bb457405f516d809e01fa8b5c6e922d31f5c3995167812a12b406e4c758d62320c63d862918e9459607783e92211458e035807ea2c31bf48afc7c90de5457637b83110e6f1b5c39b515b84ee35328acc1af036636f28abc007087145563018db6a2a702240458dc6a2a303cc0758d6094e718a4539514f811e0664880514d8d6607d4156514b8b8210fa8a4d0ad0615447e88f8714a28f0654893514584f601fa8a1c3e9061545063ea8714a27f019c03d513d85b244ee0f782aca27303dc1f951378d6242cc240847f1cae3934732806509360fdc22991331cd612dc2c0850320f144d63ea875ca267126c03281b3226302fc897c6ef0d9a44b63b984c6a2571f5c3785117a22e1bda881c0bf22061c22894c04b00fd449e359912581220632891c1130299448637f87ad0e35447e3ea86dca23b1f743de511b809601f288cc47f08e9426604a9098a22f090488ac6d70e39444e0eb858ea2231f7c3d1c7d90f45442e38e80bf0dae1bda11dc6b3221508ce119801d0475443e048910aa21b07ac120510b82360642884c30b220f02fc882c73122071f54377510180a602b287fc4a7094643f672b90b31cbd43e687c807ea1f707b412c44e389c61afa040c06701011ee627b813c8db71b6c3dc50f98d6a1a0433c804f00a216fa87bc0f500f943d634b86bf20ab415435650f381ea01fa878c0fd00f543be261848ca1db089485850eb8d6643a60488190a1cf12ec2c546c78c6e1b1a872c6930a821aba871c1f703f21a32870c6930d6d437e34c86ac8d831a5c360473b8fb21cea86dc69521b5437635284350a21436e1a48368a1b307c401a50d58d1e139c2a090d4a1af1a8c36050d5826613ea3e0c7c10ced434e35886c6a1a3016411a50cf83ae16423bdc7dd0ef5433635983c107860d5c15350cb87e24326199831f01b9431e32d86b6a18b00bc01885a4a18702840ea819ea18307f417c82a6a17f1a0433d86b6a17b0bdc15350bb8c2a108424644e38ca61f6c3ee87b289b7136c06484e2a1731a4427c50b78a52148c09250b580ce0a2404050b3812a12d42038478a1631a541b350af822604da856c71521571f5439843c58d660f123a4c7d50e9142a635886b6a14f032406c81dca14b1d8c851c7ad0dfd174622585d10d1942861a58366a13f033c06a803483e307c40f9868ca13b01b425a8448a13702546b29099896e11e284bc067020a01f284ac0fd037a076a849c11909e14246343852ca11f06fc2bc508d81fa06f40ee508b81fa4226033807c83c7044c09c41df83c603140ef50878d1e1aba842c587210712c427050818d621acc615507f8d5e1802142c06701fe0a1403f507d80ce0a2403f507b82060cea83cc437098e41de3ae90758faa1dca839c4b109c203142be50719abe156c6b24471812a1004238506f895e15ee03683ff089515de2bd80d90aed41b6033810100fd41ae0df858720d312c42be506780ce040403e447188f612b42385065895e112233ec4ed09de1a2c33e836720c708bc10d8034a0c30be4154505f83ea0a9282ec7cd0f1f1f643c7505b8d0619f482cc6190d6d415e08c8123033941563e590538fba1f6a828c4e909d600d2827c6230c4a02fa826c347078e0ee2825c1f505ee0982824c3050571) (ReplayFast.packedGroup 6 0x1a143598361104620c44108a1d0f9e06ec0c8811506ce27ec1c3836913c10d9e1b381412475208641087cf8f9e372a410c83106c2208c35981bb031a075c52847cf86ce0504359836114161ac4532868507a629d2357c7d10f9d0d9e41886b306c2282c3588a65104219e434286af13c20da41b3805915320f8453183d313f635041bf81bd022643c40a78d4d02f2375452881d70a7e078a685c6f7017d2a661b086b314161ac45328a1d0796298e6e5823b1b611abe1b08679074a298c3578a4306c2151452848318d660d8450586b114ca20c41e58a988fcb1e043c587e4906320c46f14a9987de2872418cdcb047620c253ac37f13f520c60af8db086c31acc1b0876f106248ac11d90ab1c4e36c40308a751bc606a454c80d701b2070c7208d0b1c2e0ab48a680331c0a11e416f8e3b011a128c8b24d0b81de1ac404582dd1a16390c324864d0c9e17048e091af094e38142ef8e389a1712ac8e44a99847642ac6d88a751bc606a40308e2710621acc0c8818d005e00c408a81a3247a385c54c8d0b1c86472424b84a508f238ea8e4c2dd01164592685cdb10d06481425984bf097a39042c78e390a66143c6854a999c4e385c16e808b01de20c435880db08f238ec54c82fb1c0a46bc0f585c10536190c391864f23912a667138e1705ba022c54c8e42a47b08ec6d881a900c21acc91182ad0156036c16d82f908ea390c71d808d153312948b24a75906242ac91e823b1b62018471386b10d6606ec0c89147005e00c408a8d7b1b32021c072804101321ba43eb86f10e6629d415680db05b60be423c830f1c8638ec32884a51c7a02fc83581b71c8129d633c86850d6a0b5454c837f06d22a1c1c38a74a47b389c35983e107e206ec0c89147005e04546bd8d99010e039402080990dd21f5c399830b05b60b7491cc2ad1c2d42ae11d9239215648ee342837ea4731a141bf8d3387c21acc699522b8d66372c915923907c234ce5668d33210148e66e5922b0ede42ae1f6922e8e431c84855830aa45f1acc917522ba4561a1491bc24d06f948d63288c26957b1ac43598a91157a0f2c54c522b8ede0d8491a922b1b8948d66e588310d621acc8a6923515222af41e583ed153148d635a827d05a548be5668beaa4571dbc11e83ed245520c635a8093011e0b54418522b8ede37246e586b3246a372c342837d1599240e03186b3221a09048c28dc68edf0d843b786851206372c9158321245e2b32916c25106f948ae4818dcb0ede1a143588abd07a648bc5434acd8d622b341e383d318fd2b363588bd707962dc2481c23b01221dbc34286b10d660dfc481832107de2af454381bb07a648b40c849038d0a0dfc3b786b1159a2dc463f83d3120636c2566c68506fe1dbc3588acd07960f1c5eb4acd8d0a0dfc6d88903050e19e43428367073a2b32481c375050238123b7c6790d0a1acc8408a9106422fac3b7823b06fe2d6c1e68db106ea0e1c7028ad904f20d9a3b7d2391b950d86481876f246e0d82699c3cd16b50d866e586b311320abc91c8beb06360aa46e3836124560dc46e18d331b890d8615786b31132372c91c8beb06360aa46e3868516b60d8413c837ca473420434286b3079a48bc5ad5237a10219e434286b304760dfc5ad923717d60f346d8838706ea2b64702827d06cd48de359868504760dfc5ad88990cf20fbc0dd8191022a0da41c58ad892071dbc91b82af244608ec84086850d660fb41bf8beb16b60f347138e1707d20acc4818de2a46f1dbc3598dcb1b920fb491ac3e317d548ce35a84d30cd934ce15882811b911dbe3b78dcb047636c4699876f1b9608ec916cdb1022a056c6cc52259c761294721522381221acc9124d33a1d606ec0af8de2920706ec8a38d7a8edf0abc35886b31a661dbc1e983c7120631fc9118dc705520bc41f652238d62240c15786b30476488c912c2ab055200bc06b90eaa4470dcc6d6476f9a660abc34286b324460f2c3b7809104760dfc5b883ef07da06ec18d8191055204546d6815b1b291dbe15786b31b8e1dbc0499224a44734cc15786b10d66240c911823b1b8e1dbc912c1e50555350611d80910cf21a14359837f16e22b341f78369037604540c8476f855e1ac435a86b31b8e024c15582a9003a00cc0f781f5018e036c16d82f105f211e46e18dc51b9237646e882b700c6090404684a51ade1c7405887890dee1dbc23683f91b9a121c6e9866d01e6194405f83d71a8134ce9128d33245a0f2c1b08685050e0fb45b8923184fa0df21b0c2af0cf21a146e182b1056a37246b78367245e2dc456683ef06c2453c6c6522d8d622f5c9168dc305623724342922f85020df2916c6850d620df413c8dc907da0f8c63f4d33a44a1ac41e983c718fe34cc915c3ed04f248a61b88dc49a671a143588dc321622d141048d330be60e346a152258d0a1ac491283d3078e31fc91390b107162d12913c28707d9489611d9223079608ec04886850d660dfc5b883ef037606340eb8bbca4471a14358837f17ad48868a783f2a43f0ac46e1521d809603d484452198d66372c048823b1b6248646f181bb2437064408a81591b31486611d921782ba36c211dc1c10475485604886b3022a065c0c75213868e0f4c1dd514f81ee453a3edc15d02b2363c8a38d6a8d831f743ed86c0a423371c3018dd0a41f013c040520d84d6)) (q (ReplayFast.packedGroup 6 0x17c1f88daf04da0f9c4308896911306ec03788891a8203a48e88de09a8322240dd8d4104da05746f04d41911e06ec0e1823b034a036402f927505d635040ae8d8f1bde48546b8808724c61c743c4915aa4c7035c06586b3221a09048c28dde911306ec0e19263111205746f75263837603a40708d71242a05646c751f1895643fa444d1f124ea0bac447823b0d0a08f41c2817b0f5206ec0d280d901ae017c358815d24c62804444926d064a19245ed8df10c3e413c8afd15f048d49b635886b316c2488c54482931bbd498e0dd80d901ae1ac493951f182f61ea4131826924c649b48f88df8a4db035c062826324c60cf40dd8269250e223c11d8685047a0e140bd87a9038649b404581eb252e180c948928f220637f294bc1bb02ba4a563308df0a52306ec1318269250e05ec3d480d701b2070c447823b0d0a08f41c280c524c60cf493681eb0116032c35a8603251e397423a84790cd64762947c2eb111e06ec0d2805f095602fc37987c90e3209242e2815d251b37a48598de6a4db1ac4936924b2522388a936c6b11bfa1984335928f1bfd498e0dd826304d24a1c447823b0d0a08f41c281c3034a036406b80cb00be1ac435983e124ea0bac936928d1bea37f491182c1055a0ca46b981e50c92021c9318dff25271aec1ee528d8376070c358924b1c464a34948c6610cd63894947c58f0d762f0a946d24b034a036406280d70d620ce432482c91c4a35dc25586bb010e02fc1ee928b8dea4a263d6874ca50f031406b80e901c203b46ed8d711bd60b24942c66b067149b6175888f02f61ea40dd81c3034a036406b805f0d6249b43d6874d07ba05746f792738d76495c6f8488fa4e6223a8f8d24b1c2e036406280d701961ad419e91030cc219ac72186031c7611d48ec8478911f05ec3d481bb0476017c35886b31b4e36c407482eb23e20fc4937826d07ce225c44783d31155225e11d81bb1b4e36c41f381c31b7a49dc0d280d70d621acc05f91090dde0abc3ea92230e6236b418982930c9e225c5f851f18476070c6de92771b620bac0dd8da701d2069406b805f24f602fc37787d50dce49f48f88d6ca50736e453a8dbea5030f8493fc2af066949f611d81bb1b4e48540b48d8aa4f7022c0438dad24f30b046b652778946129c6db90b31b6949ce0dd837924e549d60dd927382ba378a938c4a3017d49be71383791b5d49b617281eb01161ac437a871b017e09242e0862b0c9a43fc735526b9a662faa895c015017e44ac36752698dee0a64393c7890e4d499e3308644a4cb1acc6fb8e15012644ea931c6b10e961d3c3e487890e321bdc12480bf0b8212ac87f82f50c99496e92d8dd8a49707bc92552618ec210da92fc5210bc1497603481c50a3e053a92dc3b51c491c1e0d880890e0d1d663e487588ecf1d443b352598cc20cf2160c08f0d660b0415452578cc21922383c3d903021d3c3c48706a4ab468c05f52538de202fa928c0bf099a41d4377524f9c2a0ed4713524d81264202925c6b301260afc1554d4182b23502924c3b50301491e0628334a48b1b843755243876a0a62920c06b104148fe045829895332a6405f418d81221acc1798335018a03e40c6923da1d604540d1523b82de05946c551c98d6a1acc16c82d723670bc415650818d6642028adc6f70dda02fc24e84a3094e47cc6f447458fb21d123edc0910d66063487581150346025c11d87db1b1635060b48da68f530d9c11d923b0f9d0d9e1b387a91b92456c6a08d8d06ce098c8fe47a99a8236341b382630f52019c02680ff00fd1ea63d48d4c98731d8421c47a98f9e1a141bf87cf0d0a46cc61c87cf0d0a0df41b380751a82363408980691b96017c13183ef04ea05e40de8dc31baa053c0f685030a3e148412d8dd71b9e17042eb84a7087a37643b082ef0d761f243d486349873472461c522b8d0a0df261cc367074e30e28e4c07506cd46ce179837ca29b1e24376510381f20b2419a50fb8bb2113a855c08f01f20b248d946d98db21de2840c1f505ee0ab26a0c1270cf20d9c1d0836704c6213c0b6816b1a9a370407e80828cf319e43428368943b1c9c00a89018f121b5244bc23b0d6203640e186491b7a1aec6df483185e609623e7c90110621f3c1e9889706ce19e434286b106d20e245a24901943a240444b8d411b1a08ec0b18d8a9a8305b4480c901112e35346a4823b02b6352a480c89710621f3c1b380fd1202098c33c868300f6014427f8ba6943b28743e74d278036012c0d1818e912f1f3c3598897012204540c781931439305688181ca95331eb437a4a1d9a660fbc91749018d6224041e9887a912f1f3c699922f06ce098c44b8da502c63534033804d00f603fc4b1c0fd07e1225e41887cf0d6201a4089814d018a06f40e288971a4e0f4c5de48979bae1f3c699922f06ce098c3588a991bb2020c35d8d4d00ea32ca418c7cf1a6648bc3599081112e20c44b18da5143a044c0a681bd038a375c35d8dd9182a2a6635883f10b1e0bd42598a758cc619224b1c6b312c608ec41886b321021f3c699922f0d62287408a819321d60fc406b80d9038636f435d8dbf182a1924331858e943b1acc33c8685143a0da456c4a1d8d662d6c1c4836690631acc5ad83730f9d208617990fa8f9f20843e783671b960e846a04821872a0d9a3c1c7d90f051f3e1d383678cf2) (q (ReplayFast.packedGroup 6 0x12942549171a2e2397293dd1cf1c4607ac4448dd70112069406c80cb00be02fc37886f30fae1f243918761053e180c72e90b308f239541fa84010b8a499693d8e4aa39f22246eb8089034a036406b80d10196017c35982ad006607940f784791bfa397413484a5221617042e2844b1ca922ae93b86ed034a017c25592bb257a22ac04480bf0de61f243b092b5239e156c70551cf81ae4b048e7826d04d24992960c0d701961acc0f282ad256d473e0d281bd07e249e482791cf07ce4afa8e7c0890956473c95fc55b1c5922ae37681bd07e212ac44481a501ae032c35886b31b8a372c6e08dc91b8e1aec13683e7055a22ac0f291cea57b1bb40de92bb07e212ac44481a5011615546e28dcb1b8237240f5826d07ce473a95dc4ab24ee22240d280d90196017c2aa87a91b8a4aec8a98dc7242202fc30190b308f21bcc8de8dcf07ea10043e48dcd0ec249ea95dc889034a036406b80d10196017c35982ad0582492c01981e51ade370c0438269221617042e2844b1b9d4ae633584e0a56f156c70e52b581b2035c065805f0d66119c23c803307ea10041568e191c0247d42e2927aa507116c26352798ab638ea93bc6ed037a18ac44480e901c203b46e08def1ae237ac88c904f8ab637a2376c62b02c622240d280d70196017c3598da51b5636f4044904f24ee1bb46d682ad006607bc6d48269250636fc17692b5221603ac07092791b5d4ad606c80d10b8217142258db4a507058c4448da50c5636f406580d90d66035c3768dad055a36ac0f78da904d249dc8278089034a017c358864d0c92170495a910b05d636c2885d10b04851bb60b1862b1b7a49dc6d5904f1112369404481a501b2035c02f86b105ca1bb46df864d0c92170494182430e3a1e2437b80bf256b03ac0768daf0cc636e2941c26d22b636ba376c1631b560b943158dbd24ee22246d286ed1873156c6db46eda09e0364065805f216611e46da83f5080217146d9845708721d943c4871d04de090a315c16311121a1435886b3038a0e146d88da51b5618ac13682691b5e36a49258dad076a456c6df86ed047e2d843148b5a8ddb058c0e28dab0c5609b46d7915b111236946d882691b52492c6d683b5209e022417581bf1b4e03a40d2805f0d621acc94186ed18723092941cdbf0d021acc14f8c1f0e4617843eb90b30de236dc25280be987307140b18dab0c5609b46d7915b1b7e22246d28db104d236a49258dad076a022417581bf1b4e03a40d280d90196017c35986ed0c0618843168c211b6e02fc33590b308f21bcc6dc8db507ea1f2422d8c38a2b7036406b86b124ad1bb63408dbf0bc2180c8598db68c57058c0e28db1037e369c1f28163038a36ac82788891b4a02246d882eb037e369c0748685070a069406c80d700be1ac437682430b8218ac3268daf1b7e17146da90b31b6e129405f86ef0de21f543eb86e70e464a0c6d683b50c060a7a315d04f111236940448da701d236c40d2805f05fe0fc491790ad1b7e18ac8e7504f81ae032c35981e503d60ab46d646ed80be058c0e28db1111236946d581bf1b4e03a48ad808905d61a141c281a501b2035c358871d0e2a1e243ea86f70e621bb493783f1062648bc327904f0c9236fa376c1c502c606fc6d380e9111236940448dab1b620bac0d2805f0e3a1e2437b80bf0e321f243a587250dda036406b86b1250636b40f583b507b60a7c31692571b7d4a0e44481c51b4a02240df8da701d2035c06586b305520b0415792a31ad9456e04482eb034a036406b80cb0d621acc8ad871d0e2a1c643c487d50f921bdc398874b017e0f641da8dad055a0aa401982af08f20c2c6db8daf094a126494152b3894a12a4946528ba51602fa8e7c2ed00be03ac05f86ef0de61f543e487310e320c4c121864f0c3e17048e750ad85be036406b86b10c9a19242e0864f048642b418952b1855a377a957c1bf1bc51efe3ec87bf0ced453604c914d0e394ab61e589e8a55719ac19e52a99bae06fc6e052a7876a0f62952c0d901ae1ac432685e90c9148e606b80cb0d6607940f59238a54700e404c52a18b82193294fce25249637fa46cc6830116021c0468d771c3a47d485991190a1e14cc2c788d89113058c444529d85ce0b74713529b9ae248546c7529981b2035c35884a1094a395473585df8bbe193294bc6031cb94a461778e24a51f0f9c189528786e638ea8a5c0d901ae03440658e3b216611e471c803307ea143c8a58260a4fb143c608527586e6390a936c15d1be12226444817b0f5206ec0e1823b034a017c6d58da71b6236f492680e924ee36b404582e7017e1bcc3e4876124ea0dbc93e8db70c0649b293ec0d901ae0344065805f216611e46da803307ea10041308db30b8249ee22b8438a4eb08ec0e18dbd24ee36c44448dab249a36b417381bb1b4e03a40d2805f011602fc37a87ad0e9a35046df86bb07ca0f72939c5c104b549b66a08dbea30b0f8419e4d4181b2035c358888f8bae1932444c17b0f5206ec0e1823b034a036406b805f0d0a1ac4359823d070a223c4448da71b6236f407482eb24ee350493d927d017e35b437786f300721f543e486e70e32456c1348da9249636b40f582490b82193404c8dbf05261aec5b0515b81ae032c359910d048246146d64d41847622246d882eb0376369c074888f0d0a08f41c2817b0f52) (ReplayFast.packedGroup 6 0x3732001d1851afa2224315924d22a64acc0d2805f1a8236cc05f86f50f5a1d3437887d70e461c0c87f80c501ae03441da928103020044007810f05320abc001845d08b60a047308db91c8e4b5419c81c50bd2163c963810d1b3d4b1e27b8550a30b35f4444862b249a454c95981a500be35046d980bf0dde1f543b992831c3d35f6315924d1a8235f496892c71a8235f496888890c5649348a992b3034a017c6d980bf0de21f5c39183b5230a0a6415792d6a30b35046be92d1076a2224315924d22a64acc0d2805f1b6602fc37a87ad0e9a43fc06280d701a20794140924d1b6609641b7866b230a0f6296bc62b21fe031406b82812509000e444862b249a454c95981a500be35046d980bf0dea1eb43a686f30f921d8437887d70e061bbc3ea86dd21fe031406b80d10872170496a826300ee000c0c052d584be0cd41b783e107b14a0602f80bf0dea1eb43a686f30f921d8437887d70e461bbc3ea86dd007e115c1fb843900ee1704131825b04be07941b7829925020f62969c6830ac210cc29986b10d6630442ad850f1b6d4b46315924d11124b3e3d492111bb14b1e70e927d1bbe4994948c62b249a4b1a93ec1bf24cb156c7114db385ce4a426bed2b31a822224315924d22a6069406c80d701a2032c02f846708ea11e423d91191afa389470c82ef259602fa6bec3f500664acc6a088890c5649348a981a501ae034402f82e7017e49949658e4d1b9a35f435d83b5007236cc8d281bd1bc936ce2b084330d621acc341853324fa36ca965c6f30f921d8437787d50dba0fd4019805f007e115c03b843924e7098c9395265911218ac92691532566069402f82e7017e1bcc3e487610dde1f5436e80d701a24b2c0df8e4b24ca00fc22b85c100ee098c12d52cb911218ac92691532566069402f82e7017e1bbc3ea87552596379401f845708294b2e17392b3111218ac926915300be4b3c0e28dd71c964b2c6c352cf85ce4acc444862b249a454c02f815d1b6635b46d292cb807e4692959cd410952129c73581bf038a37c40ae8dbe9a833504315525b88f238728bbd2af1c8143fe87f8e270c5643fc92d91771a8238d292dd0ff1112372492d8e2b2166155c71645df8d62177a954c2e7076a004c235829ea4b72224315924d22a643fc70a82e7034a017c05f86f50f5a1d3444490ff1b9218ac9268e15076a06946a08e3524b637849548e33038a05746d752a9a49a385417383b50d760f941ed525b88661ac43598683037a06fc6d785331c66452e28786bb182143fe3158d4121fd1b4e02f86d2a1ff05cc444862b249a454c02f86ed22964b2c315924d0dda05cc4449153034a017c35886b321fe49d405f925b0de637046ef83f10f920ed45f88beb0ec2180c9675275894a4aca92dc1bf037a05cc315924d0dda4b2c87f888922a6069402f80bf0dea1eb43a6925b0d764aa47118dbd076a0dcc1ec525b911218ac92691530dda069402f80bf0dea1eb43a681bd25960f6c92d8dad076a369292dc8890c5649348a986ed034a017c05f86f50f5a1d34965837307b943fe444862b249a454c0d2805f1be2496c0de81bf1b7e39ac87f80bf0dea1eb43a6927507b14b2e02f88890c5605cc92686ed07c64b2a967d2b301b2032c02f86bb0c5249940df8de9216611e46f383f5080210e422b8de4a4cb0364065805f1cba42cc23c8e5507ea100493252b3a56612ac25481bf22e14b368598e5ca59749348a9914ba55e378c6e58e41037a36c4087855b034a4aec05f86f30f921d8471d914b21660dbc71c92c98a1e4582963c1c5256b05746d6528d82ba49ea8cbd1971cae128472f527b9c8207146d851e18dde02fa882d1191c7522ae1f383b515151bb694e82e11c2d18ae44481a501b2035c065805f0d621acc31586ed037a22ac324864f24f644146e28ddd1c0a38448f0808901d24a341f88e0307ce457415782a90cbe38042c79295876a2f92946d15b1155441606b88ab0dda06f431580cb00be1acc95a91051bde03a494a915b1c660f9c85681e503d64a3294ad105115618ac136915b1c654a361568e22a20b49ec06c80d70d6222ac32685c10dda06f444481a50196017c3599295220a3704074916f251a0ab401981e508f2442c0468dd0a51b454c6e381eb221545be25184a722dd441694a927b01b2035c35888ab0c9a170432486ed037a069402f8089220a4ac4960910b0946129c94652c181d603b46f086631bd54ac606b80cb0d6607940f592b0a20b03a40449295256a49ec06c86b101ae22ac324864f034a017c8ad92c7258202fc1f3910506254b1e06c80d70d62193406586b30946129c96283e7215a07940f582ad23e94b162ea8e2aa52b036435880d71156192430e86ed037a09b494a915b01d2197c960849d1c5d4b0644488ab2586022493d81a500be1b6496052c3a2b6372294ad2951bc14b0606c86b101ae22ac324864f0c9a456c2ea865f1c5638bc95ec45b09994ad693d80d901ae1ac4455864d0b821bb40de862b02c6069402f8a631bc648e4720808901d24aec885826d25694aee25184a71c7642cc71c527b915649ec17582df256b456c713527b91563814170915b1c0522ae4559277a4ee0bb41778e04a4ef384c1758e4291571bb40de88ab02e637c28e7c32f07e122ae93b862b111222ac7088e411bae473c71183b524f6)))) (q (q (ReplayFast.packedGroup 6 0xa5e01380dc852b071c04486b51302025425c847508f2100424a8097052a0b6c8828d411c6d0a5635a8981012a12e423a8479080212540139133038e0a5400180dd01ee028490b82971c6d260693c81c78ab61acc1da81c7004a008401380d301aa0ab492d429582fe05f4034829511133904368c08900061ac435a86b3076a388c049908105f20aa489982ad1c2239740f281ef05d637f4134803d0da2398c259914a8da3017c35880ed0932442c05f85c10de219343eb84bd0d9e47fc72a429580d2071c71b8069038e156c0bf817d0112017c25388891302130c25991051c76038401c809508f20fd404d86eb0dd21f243eb86d10de2005414a80be9303156c03481c711121ad471d8095097211d423c8401092a025c4c082db1cce44124c0c6b50ab638ec04a84b908ea11e4200849500d2000c06e80a1052f38f422d8e67052e260288bd117017d304626b80dc911338ec8998e16838f156c0be808900061ac435a86b3076a22240e3809321020be415482ad03ca07bc8998e4f182212bc8a5c64901ba198c07d82d8a2671acc87fc09305f20ab401984b908f1304602f86b11c9e39647058dfb097a03b424e82eb04d219342e0910a91130ed42ad817d0112000c02f84a71112304426181050966413c70e91f7012a038401c80dd01360b6c92a4c11894e156c04480030d6a18ac04a84b908ea11e40198401092a304407b8e6701ba0be470f462b80be1acc70e8e590126420417c80ed0c552226253808900be1ac444484c30966413c6ef91f701d200e48d282db05c243fc324504f89661ac417c865f0c912226253855b0112000c35a86b31112025425c847508f200cc2008495012e304473391f705f20ab2733c0891a8303b422d913298231acc16d82e101ba0ab407c8e149113017c3598de91c3a3964074809321020be4315c2ad08b6382c0f782eb1bf6141605f8269007a02de37986e100ed000e35880d701b2222400180eb01c203b405b8dc91ade374c88c8a7525a102de00180e101da036405b91d3209e06fc0de80eb0c56493406b86b10d661a0c71b81c724ea0ed46a092491cce397435d914b0a5a396c2828c10a29702dc82780d9000603ac07080ed23a6399c72c914b1c59399e82781bf0006038407681bd24ea156c8f881651ccd47c600180ed037e398c0758e3301b2452e06285892571350635886490bbe47c47284a1d9cd6143c6df40b79a821a0c82781bf037a10cc299800301da0384075862b249a47dc93a9105076a452c50e855b016e38ca8a5d28122964a366c391191cc5452e35886b322954a066c491191cc9287672f8e5d0d764b4a05bc62b249a000c07080ed209e06fc8fb9105076a06f493a810f1a8202dc444915301ae0fec2ad8e6b1b0e180c50e8dfd04f242ac0e69102a20b390471e8d7b0ab6441293acc391ada44646dc51f79c4635dc70f855b223238728f8c6631af238cc88c92bea1ff38543318e1ea09f000c07480e11ae203b46f591191bd218ac9268ddf21fe37c430186b31bc6413c1da83f91bca121c602504f800603a40708d7101da37ac88c8de90c5649346ef90ff1be2180c0758de1016e22248a980d10d0a378c82783b51bde07146d3810f143a4a046ed4a1d80be00f40f48a1d053d43fe00180e901b2035c35892c10c91000e315888901b2035c00190ff1b9e42cc2ef92d0a30b1be405f50ff800643fc444862b249a454c0d280d901ae017c8f881bd037e38dc94681c7230a0ed405f86f10dea1f5c3d687030e9a35048fb90b31872043c0c04c39987236f2924ce6b0ab643f28fbd24d038e0ed472b8e551b6a1aec1b983dea3e3000c31580d901ae47c40e2928d249247dc85985df2522057493a52919b7e12946db51f7838a000c8fb528da51a0b9c1748e390bbe390a946d24d1c2e386c2ef8db2a49347c40e28003111218ac9269153034a036406b805f017e1bc43eb87030e46492485985df25224a340c0800f021e0a7c8aa8dbea51b47c49488561076a4a346f152918c5649349488ddea49336d470d8e39021e492293ad2751be14a5e3e486d0a3ef47dc6f3527d9b6649f290bd2b51bbd47c631590ff0006461492681c71112454c0d2805f1c6e0ed417380bf0de21f5c38187231a8206040078299053e0abc8f88e551cd642cc94b51f1911218ac9269153034a017c05f86f50f5a1d3400190ff018a035c2ad90fd0d760f6c1f092daa30b036406b918523e2395494c92cca30b1ac432485df0cc6395424e8e509c6f38e46bece41216649e20e3d26523e9000e444862b249a454c0d2805f1a824acc0018dd91b8e461417480be800738dc00181c7242e4aba0e3c1c7000607246be9176a4fb385c1748e42838f38dc44481c69c6f000c0a0927b1afb49e4444862b249a454c95981a500be000c6a08e431c2e0ba405f80d901ae034406584792596100471b4003a566350487f88890c5649348a981a501a2017c6d980bf0de21bcc3eb87c90e061c8c3b08d7d230a000c0de81bf24fa060496c800f021a043c14c8d8b055e4b5c8a78da9056a35b293ec1bf037a18ac92680d90196017c1da927d1c3e36b47118e1d08b6143c23c83f5086d4b6e1408334a5b31a0c21985330d621acc7128dad2296388a96bc685250309e41bf8820a30b4acc6a0862b1112036406b80d101964b4423c92cb0802) (q (ReplayFast.packedGroup 6 0x1bbc37986f50faa1f243d687730ec21d346bf924d1c3a463470d9179097636b42c0851d02ca38828c6d24d07f6485c258918d1c3e3854936c6512579485e001805f0d6216042be8503086e117422d9216a31b0bcc926806b05de03242588e1f08b647c42e0828104be13341b7864f0c4e0cf41f083dc9aff37fc17780890362008400186b124da35cc6bf8e0f0aae393c8bc84bb231a36da707c0030d6238248bc84bb1b56160428e81651c1d4b5e04986f30f921c6437787d50e620bbc001805f0d6638ac1368df3055e0aac01781e504820dbc1bc814d1b6937ce17786b106160c3c1f386511bce41ac7284d7f81260bbc04481b100be02fc37987c90e321d8400186b308661c3470591c51c5a09b4121824703ca004c1b78379055a10fc6db80d30a06054a386c08900be02fc37987c90ec2000c35883fb1afe380c38680db0b0215f4281843708ba116c3dcce0f0b063832386c0930de21f5c36786ef0faa1c3436e808900be1acc15482ad055e007401781e503de37cc01e8273002a082c03b810d06ba117422b8d931c1e1ee47034d7f87f6024c02f80bf0de61f243b080030d621acc2e291f1087e140c2c080db09620ab471781e5130135ce049808900be02fc01080030d660bc492582c105520ab4157802503ca35cc6bf92a38d6212ec2c0857d01ba147408381030b2135fe37787d50dce02249518d7e9ae7022402f80bf0dde1f543738d73007a4a8404c8d74a543017c2e28269221535ce37787d50dce02249518d72a4db0bbc04481b100be02fc37987c90ec2000c3588e1d1c0249b470d9179097646346d6526d8006017c35883fb0b8a10fc8f885031c3e12c42c04dff804218ac00186b11cbe37fc8cb849922f239946df906b24d937fe71280932102384c93b81b10112000c02f86b1017e1bbc37987d50f921b743b092a11c6a09b46ff8e5722f212ec6df918d8b02043c1bc850322c137fe00186b107f637fc22e845b1cd2399425885830af937fe049800300be1ac4359843700ee140c01c803d0b0236246ff80db23194a8637987c90e32389404990811c2649dc001805f0d664a7c178826903ce0ab41208025005e0dbc1bc814d1b7d18ae35884bf0c56223e17d888e8c571ac400184bf0b02392c939862b209e45e428e928d1c4205946d6504fa542393c70d8499209e3942950c4a1093638748278e58a4e70b841758e028c57000c72584bf0362022402f86b1017e1bcc3e487610e3218ac9608e1b24e60be495052c18d6212fc2c08503036202248bc928d1c0214146d6528d8d620be493ac5d50c9949ce02f86b31c12386c715809305f20ab413681e5048518ae3588003097e1604281857d00be18ac1fd843f086e170422e845b0c9a0be490bce1f0b063882315ce1d209e18aa725c6b1185b12fc449c2f524ad1416087837922c100860108555242e14147208c2d011206c41da8892985b0384076928c912739ac17492d721663954254805f017e1bbc37987d50f921b9c3b08719112649cc7198e4b184e398c88c92c11b0d309e35886b50d66130c328866d185a18a46134e4b80be02fc37987c90ec21bc43eb87230da610e4131827300260fdc6fe82991c9607b42dd805d055e08d2939d0b325ae39ac72a84a905d2017c05f86ef0faa1bcc3e487610e32224c03586f50f5a1d3437887d70e461dcc00182f3255e398c93991ff0b820a0412d825f03ca0dbc14f862907bd49ce1748013053e49d431084c8912739ac1748e550952000c02f86810d6638442f081eb0b8a0924449843d06de0de428181531b79141601085551cd6485c8598e55095202540448e232102384417685c524e639040d88504a4e71554711921701d649cc1788e328a0b02548408e1125ae42cc72a85050da609b471952d7a166395422b845b1c9611c47314505a166395404a800305e21414957845b1cc54b4e7088e6b0d021acc72a92d18bc24b362e28c1e85830bc416052cb85de0f4c3138246a5830acc95152bf8d624aee30f8cb2a573032419e52af812a4aba6a0c4ad1a814ad620092b381f21252957c4ad020e0a5e14b8478a533188431389b4a4f3017c7098e571c6a3934136803f08ae01da93ac6b30d622ffa939c09500061acc06f80eb01c203b48fb82ad004a03742568e2f0582360a92dce5f0d021ac435985e1238a309260dc6b10d66163c60d525586e2382a010c0890006017c0108555242e025485984b9226611e472a8e2307ea1004725803f08ae495473191191b0e038414a82db05ea0bec7198e11056607ac136829900ee1b843924295812a12e423c80270d620a5432452558112017c076849b24920b6c17a82fb1c663844720826d036202da924c49b01da1ac4324864d0c9e1704264907723fd485e2aa85571cb947c624c805f07f647c28ffc05f23e3116c21c450580be1acc84082ad1c2207bc17585051bf9452e07580e11af102de05b80bea20b1dcc2644c1183d62606136910a9113360416a86d1856622aa14ac095182211d20e3c4370a06053a0bfc05f03ca004c00281eb087201dc9398e0a804305f40bf81c70042034c44440219c821acc1da86d11c46009401082ac838f05f4044805f038e0a54261898105b60bd417c91051c2e4aec71380e100720acc733d2550131260614a84b300061ac432489811a83025423a847909ae) (ReplayFast.packedGroup 6 0x1cc14a8bfb23a634cc8358de91bce37748bc8893070a369c6f88d7f86f2180c5ad4d33852a158434286b31cb246dc8408e0d070a0de44498b5b0c06399214ac4b109763942039c021002203a407080ed151a023c075895b123a0ed406f80030d021ac4359843300e615f45fd8893052a4a042f0911908ea37ac70684810b0a17147238bf697f701ac17980dc80e7008425b8072951b1ac46c1906b1ae10a5621986810d621acc44985e1052a41ac6f48df11bba180c96642959cb23994301829492b71ac46f0906b1c5d2476358888f20d6377c1608d70911f360c1608e1e8eaf38941608d8880e7004407680e101d6008435984b1097e18ac72c8e2f1b060b0470f83b50c060a545fc80eb01da38bc35980730502282a14ac4330d021acc9688e0c8023008400186b10d6a1acc14a828f076a00442338095216612dc23a857d1a66256c3ab8e5b1c56223c8e98d7f248a025c15990fd0c5a0b54549488f8d62127c44790fc8eaf025401084b708f210048598e450d62000c2be83f5051e05ec35a86b31c122a344498e2b0eae474c7288097056641ac16a819f12391d5e136803f00be118403b86df0fae1d5c20a4a8d812a12dc23a90b308ce05ec34086b10d6643f42f0849f23a6394404b906b09a6067c4b2929912d1256e69980210d62004425b8295076a0b9c254849b1c1e223c04a84b708f2100435880030afa11d41da828f0d6a1acc4498e07223241ac2c184d305aa0fc44ad8e4717f62a341828bde9c8f117422b8e4892b705ec0cf86b31c52115c4ad4e0785ce017c7068e2f1c8e09b401f845700ee1b743ea87151c0d383e04a8021096e11e420086b1000611d4044817b0d66393489b8e6508ae41ac0cf895a9a6700843588003002212dc2be85810a06025423c840107ea42cc14a82e70362022402f80bf0dde1bcc3ea87c90dce1dcc3b08d331c8a00fc7298e0f1cb638ac73091d305660272730c461098d396e04a84790802009c23a86b505e64abc95980dc9ca7004404a8021096e11e420090b30d62000c2be83f50b02140c14a82e7011206c402f80bf0dde1f543b986f30f921d8469986e70a0a36d428f91f31ca611942634d3380be4a0c21b845d08ae39242c18e468023008400186b10022125c2c08e5b1a66393c8bc851d231a36da2efc2fb0bbd34ce01082950022396c3588003092e15f41da86b3094a12642348c051a6639a46bfc2fb242d34ce35986b10006125c2c086851a66224c8cb8d7f1c2645e41bc838516b534ce2b080030d0a1ac4359924522f214741c28d3317d60fc4835908102ca3982922c6b10d663944715906b1bce0fc41f38beaa42f1ac4324864d09a6175472848938d62224a72dc6b10006125c2be84a10936396483585831bd205d472d40118042000c35880110aae393c8bc84bb1b6e160428e918d82ca396a8b5c6b1111d39a6358800302fe160472b8d7f0a3a05947345081a36e36e26f9c05f0b82442c13692c49aff395c8bc8dbe8a0b06c4044850482ff12ec25f8e5680230a5417380890362017c05f86f30f921d8437887d7076a008400186b10aae05fc2c0857d0a0630b40088436985b117422d8e5b0b063962008c703002105fe14a82e7011206c402f80bf0de21f5c3918c2d0aae35fc03586f30f921d8437787d50ee61b741da802101b612c472c845b02fe0a641578df31c5a37fe32884c89be7032406d806b011206c402f80bf0dea1eb43a686f30f921d8437887d70e0600448ff85c105024b52008c089002206026bfcc2d08660a5417380890362017c2ab8e0b238a07ac137910a985b00843588c2d1afe397c25f888e9aff0a5417380890362017c05f86f30f921d8437887d70e46008400186b1255237fc06d82fb0b0215f4281843708ba116c6bf4c2d985a0a5417380890362017c05f86f30f921c646f98e0b1c5a09b4703c371221937ce14a82e7011206c402f80bf0de61f243b086f10fae1c8c37787d50ee61cc4147802100061ac495492830c5637cc2c0857d05fa140c21b843f08ba1704321864f0cbe38347178e6104da16149478dea9bff0a5417380890362017c05f86f30f921d8437887d70e461bbc3ea877300424aa49418df2985b00843588dff185a397a6ffc29505ce02240d8805f017e1bcc3e487610de21f5c39186ef0faa1dcc01080030d624aa4941862b1be616042be82f50a06399421b858308ba39a26f9c00300be1ac431585810afa140c21b843f08ba17043268d7f9cca160c734462b896212fc73242958362008404486b30c56119c04a90b3096e11e401984011afe0a548409133055a0aac17882af1bfe43f47048e2b1c8a127c136803f23a645ac6f94dffa16612a424d8e4d250249e401f924501390a5604a84b708f21004358800308ce05ec8fa8e190952126c22b8e251c3e446414a906b033e0bd46ef83f11c2a0f9c4b54d7f8d62000c25b85810a06025423c840107ea009c01990b300be1acc6bf908122660ab493b82f1017e1bbc37987d50f921b743b092791bfe4b5c7044dff80be10dc21f84570b8a381a6bfc003096e025423c840107ea119c02f91f51c32485c22b875d0ec21f543e487730de6131c05f8e1f05b60a546d9462b8042000c358862b1bfe35fc8cb849f094a45e472c929120d605746f44d7f9bfe0bbc0d880210112000c02f86b1017e))) (q (ReplayFast.packedGroup 6 0x376485992111ba2492c16082a9011a370c6b782af017e00f48d1809c8d9b1a1444786cd047637c406a86b3019e000c0c8802f25930a0483cc37f106137c635980db019e000c0c8802f055a045411d80110f5237c425b9079036a36fc6db92918c0636b283ccdb300221ea494892b320f2171495fcdbf1b4705646d1529181da125c8979217a42e36da6f8c23b0d0a0e1435980db019e000c0c8802f055a045424b8011226e4a446de4d899be2451c6c44dbd9b7a05646d052919b66116c076805f25224acc0459130a56738942e28e00a52310cc34085e11b6603b402f92a901164a42954c6b11c4a38046d686bb06f22f42366c0ed092e00443d4805f1bb20bbc366924d22a6484425b913725211b360088dd905de116c07684970f5237142e286cd242212dc94c46cd8022017c92582c11b8635bc13486cca53300446ec8dc50b8a10cc34085e105de03b424b805f0d6244dc6eb86bb11fa4a4605f86ef0faa1dcc941528da32636b2940c68506fe098293cc2eb1c01223e44780112431478e04891270322008c08a91e301b9223e53a9245111e224a922c011000603a407080ed1bd6360c8a38dd2911f004425f9137097a12e424b80cf111e0b9c53a82f500061acc93c92451ba608ec0c88db9022a367e0ac8d9ea4f3004400186b324cf373c11d81911b6a04546cdc1591b35491600880030d6644146e8823b032236dc08a921782b236728f9c011097e44dc25c8497019e000c35991051ba23974705823b032236dc08491d386f24b22447ca75111e49348e951e381f2040c0d151d38022371c8dbc23b1b5a1acc0488003032204548c9c1591b29463621b917da26a1b7253ac4b314e9223e449888f05ea004406784b9097e12f48c6915f22fa44dc1759192911f0384076888ea327023424b82f50022017c05f86f30f921d848828dd31c9201bc11d917f1b71457e00880030d66373c8af8e1aa31b004400186b31b8a457c700517d8022000c3598dd11c3a457e8be8190a26f06d40dc8dbd0476375a882c08d08b6017c358912f017e170437786450faa193c882512f80be02348ab91f0a1f7125c899928d209d420603590faa0f3478c7094e6985560abc8e04e61a51a385a72dc65f0c85394e2e48e4d8f7e1e62699ce330a1e36ba610c1b11a66308471f4e49897e12cc7314e459c4612ec70d4e3f836206cc7204e2b85e61ac42eb92669c1f457c05f4e0985ca443253ac6b105ea29d2703c329055101be358806e9ae71d7c3b5c7d70ed530b604982f101b9301604a847492b7017c22d895a97f3127424c9170951b0dc41244a6180be02fc37787d50dba01dc002910a94bf1acc04982a906570cac06e4a5d820607724adc433086e10f41fa83fb180e471472f491d923a35ea037c5c124cd0086342837d02a50046010801100de03a40768c2c8cc7177c71c406f8cc60084358800300de16040088e3922f214746d881651c7d198e01086b1000601bc2be80110cc61be40ba8c2c8df338f42c18e3e8cc7198c01086b1000601bc2c085030022022402f849b08b6256c9268a5d1c86385c71382e90ca213343bb87790f921d443b086f9087a02fc0be8c2694bb0bec3dc495b88b6126c33180210d62000c03785810a060044044805f12b6390c5468a5d02fa297c05f4a5d88661a042f08c0517f1256e22d849b00be1ee416d82f91c2e381471381eb04da1c3421b83f507f6301c71d470d8d621d743b287d50f121dcc38e84cd0486193c2e086428cc710cc010800300de0044044805f0e1a396c52e8c210cc6390c8cb895b05d234cc05f8e3b0c062982699c1a71bc529861fd86f10fae1dac236466385e61ac432486631c792976386800300de396c0088e3b00be01bc01086b100061604281845b093629723dcc49b0d621924326864f0b822982386c06f00220084044805f1126390c254870d24ee1ee43b087c90de602fc0d38c2d9bc63086358906b1c791ee625484330d62000c2c085030afa017c3dc83f507f6301c8e28c2d0879301e04a84788f7312a435880030b02140c2be805f086e10fc22e85c50f711c36008806f1126390c38685c51c091c3602f806f00421ac400185810a06004421988931c86116c52f84a90d021784044870d17f312a48cf8a61887a41dc2664a5f895244ba52ec3fb20f11c360be80bf05da3812037c011004212ec71c8011004212c40378e3c80e7297452f862114c101be0088021096e38ec3868011004212fc721806f08b601ca386c021096e004471d84970112004401084bf1c8601bc174805f02fa02fc37987c90ec21bbc3ea877308b647c42668627257d01ce359860317f101be008895b004212fc25886b500e619b422d80111c8612dc25d849701b6033c0bd86810d66178403782a9055e1c340be8c03180b17146138e0298071acc8cf8c208e1b2a34044805f0e1a38b4705826d0ca24702546c2e305da380a037c05f00de3854700826d0b8a464a039c01100e6256e9268e1680e7004401084bf1c8612dc25d84b10d0217840398295123a00446bd42958d6a025c24886b10d6630146038629180501ce0088497011205f40398295123b0b0470b42958022008425f8e43092e35dc6ba82ed1ae501ce01c809b0dd21f5c3ba92828023008400186850d621acc00880df01d203ac07080ed12b624741da8a8d011e) (q (ReplayFast.packedGroup 6 0x4a82366c4330d0217848cb80110d621ad46ec8dc91ba237142e286cd035644dc6e0906b0cda374c601865107ae34ea366c5c5011a00446e4826d01d6017c1b88e0e88eb11d48b586cd08ea004400186b10d664414048823b032204546cd81b5226e367c6ddc5810a3a48ec6dd4d9b88ea1b3488280910476000c3598191022a256c23a80030d9a4414048823b0d6606440118115006236f42258d9a9b7b11d435880031b7a160428184150d9a4414048823b18221acc0c8811522960be4084927300be17048bd826d251a460c04581eb0e3a37cc3c48701236e36dc1bc8146a36f004423487a8a2f710540accdaf02b2365a6dec4750d9a4414048823b00061acc0c8811512b6105423a86cd220a024411d800318221acc0c88023022a452c17c803124e64a346cd844b242e07ac0458df3094636f28a5c6b10c9a17546cd51058022000c3588dd11b9e44142c085290a3a36940b28dd4a20b00443edc5531bad1b3623a916b08ea10cc366823b1b3e105460886b30122000c0c881150d0a0e143ed82f90076485a6cfc01100061ac434181b5035644dc6d385810afa364e2c2852e9823000c07480eb22f6452a01dc3fb0942023493986b30122000c0c881150476017c05f86f10de61f5c3e486cf0e3246dc01d895b9b5605646c9403b8d6602440018191022a042411d805f03d6005401d8d971b1609b41bc910c8fb71acc04880030322008c017912704761ac43268649240a037415685c101be197c4ad857d03aa1f6a4add2730866004434191370a66256c7168e0b1b6e3974136850f06f227ca4adc05f011a12848978e1f1c1a304471746cd88ea00446e8916b07f6128420a80111b920b8407580030d0a1ac46e2826d0d9a0be46e381eb12b616042be8d9f1baa147c2c185851b4a0e146e983f11b820de422d83e716c5367e35880030b02140c008805f08ba10dc3868dd320d605d46e0495b8022371413686cd05f2371c0f584a1011a0b84075805f0d6244dc05f910b0dde17043ea86430ee6193c32f92bd1ba51b361fd80110d62192432f8dd308b6492223ac41500061acc06784bd08ea08ec0c881151b36105435980db019e000c23a8191005e08ec06a86cd0bae4a02376d29d0dda3852366c6b3019e000c20a84750322045411d84b30d9a223e6cf8db88d9b105493984b3248a1acc06d80cf000611d40c8802f055a08ec08a928d011647ca23ac011097e44dc2599245097a125c06d8dc91ba2374c6e782e12209105600880030d6610546e58a630122486a20ac88f00061ad43668415249a0bcc8f1921122be130c04a847508f24ad45fd44158d9a004400186b3082a256c04a90b308f2373c018819092b7105444792770d9a000c4ad91e305e2455635980910006064408a823b14d2485c709c6b30122000c0c88115047600443d48603251929a635980910006064408a823b257d256e00887a90006017c35886b31b9e37646e28dd122be01b404684a50126492c16082f10552297c9518dc31ade037489b8dd703ce09a407083230d76442c47dc61f14d1105644786cd0022000c02f86b111f61604281895b08ce025423c803107ea10048758dcd1bb246f401f8457095210fc3ae87d50eaa10524adc6cd0d62000c47d85810a0615f4219888f24ee1a0c4ad823b1b1314bc2c287da92b710cc8cb801100be37646e28dd122be17141fd924b087e370c3b281e704d21e2438e824291f7223c34084330bc249dc36680110006017c358913711f6119c04a847900620fd420090eb1b9a37646eb91bd08ae12a435d843911fa1d843e486f3017e038492291191add23ee44786810866178493b86cd00221ea400186850d621a0c8cb895b11f608ec8f183850a660bc48d1808b143a180c8e28e5d1b6e1aec9544a1d8d6602440018191021208ec00891371b7e2874709837922c203a40708d8891f71a0421985e10022000c3588dd31bb237146eb915f020e1aec2e2809305e223ec06e495b911e10cc8cb8011226e49dc36687a90006017c34286b301da4abc048823b0322478c1c2811505e2468c6de808b017e1bcc3e4876112b64afc2879154a55f03b42199197002237646e28dd10b8a44ba8f1c6b323c5457e00892ce8d9b1b348af80db01aa223c926921104761acc0678003032200bc34292c8a42300443d480031ba637649579210a2bf0044366862b01b6033c44780030d66457c96b823b032200bc08a82ad25a242cc9578e50a5af374c2578dce8c57036c06780110f52000c35984b10c5612dc6e98e590322180c01782ad1c3d457e44786810866178436680db0022000c358868322be4abc7328dd31c1a398c2e2823b0d7636e429992a98a1e34428afc011226e223c93b80db019e000c359915f04760644017811525430ab496851a38d0210cc2f08e2325664aa28afc49701b6033c00887a90d6637646e28dd12422023492582c1055a370c6b781e501c24a82366c0db01aa033c447801100061acc366915f226e4b649268db3234608ec0c8802f022a4a0496b84c30bb2130296cc0110d9a457c89b888f24ee4b628afc0db01aa033c00887a9000605fc95184b722be180c72752d981b6033c00186b3234608ec0c8802f022a0ab496892d7a166366e6cd8db4a5a300443d4928d257e180c90b51a381da125c06d80cf00221ea402f86b31b9e) (ReplayFast.packedGroup 6 0x223e26087a9851619ac87c85fa8e0f000c34086b31aa635646af8d67076a180c83891790bc24b346ae41c79126071c03480030d0a1c1c6a6837d029a006c38ac28b21e11c1e25e84bf038e040c0ac806908ea000c34287150ab639047088d65076a1d741f0837d029a0dc408487068e2b4624081806900061a146af8e3b1c161d7438a837d24aa1d2c0a687c900361c64878826322191d768ce90948e2b0f8492a92a6804301a401046e78096422a0e3ca7508ea1b9c6e98dc101e2071c44946e7912629d423a84bf038e198c2ad8def01e23922331ce5901e237a223cc0031a9e03c46b0415980d211d48a980030d62355470e8dc71c02018c3318e25094a1b9c23c8715017e05648bc906b0b02386c70f850307f64acc073843f1aee1d9402590f30f120a14131871d239a37d238ace1d1c4a129470080630d621bcc3e487610e2a1d7471147159c3a156c6e344798006355470e8e25094a3804031806908ea1ac43d480bf0e2a41ac23c8e1e8f53000c6aa8e25094a380403180ff00d21bcc3e487610ab639141fd92b3087e140c03e801b029d1b9e70e86631c4a129470080630006355407f8dc700d211d48a98ddf0dce1ea405f80e31aee023c06e804b01fe01a48ce807f062a46823d4ce25094a380403186b10de61f243b092650ebb45e42c08e1b0a060fec959843e8dcf377c70e8e25094a380403184750dce02fc0788e1f09621c5695b8e228dcf38942528e0100c6000c6aa80ff0de61f243b0855b1c46391425883fb2566387c21c84531c320216028828b0109198e0018d5501fe01a417a866301ba006403e4663897e056223cc0e71aee012c14590f288eb11d417382e51c0911d693c8e16838f12fc8a9815907de11d40e392291b95071e25f8003038e11e41458d5888f349542ad83711c2111d624b84bd231202fc37987c90e32032406782f508ea3714481826324b111d624b84bd231202fc37987c90e3212fc0e38263221a382c20ac55b1c21071e064816985ea49620acce1d24ca371a008c4bf22d5000e0088003243100ee24b84a10cc5000e20a80110006017c358803b216605a4035924d0dda05bc0ac80b5017a06ac89b84b70b0215f46038d9f0a060fd4200823b0a3e37246e78dd91b82391c2c384371ba61d7483a926c82b342cc04a84670022000c02f86b302b243f48ba8dcf23ea03ac0c8808b006211e424b84ad017e394437786510faa1dcc2654159812a000c02f86b3038e11d40c88c110062045423c8497095a12dc0ac92bf0dce02fc04580871b5a388c6bb914711b11b9e37787d50ee649b444744758022000c02f86b11b9236948a98dd901d612a405f86ef0de61f543e487730ec211d460383f50802373422b84370a06143c2c08dd6838f0044001805f047637248a98dd901d612a405f86ef0de61f543e487730ec211d4603803107ea10046e68457038d11d60088dd90952372407584ad2506374a0b7c4b922d505a601d90b3082a0044001805f0d6205a405a80bd226e12dc2c08c071b3e140c1fa84010476147c6e68dc91b9e3714723803f04da463403b4169807642cc04a801100061acc9338415007649cc0b490b3012a000c34286b10d661a0c0b7823b03220e1401884791be212b425b8db91c1a3994731853306f21aec2878bb682df49cc0b484670022017c6ec8dc91b8a46f425480eb04da05bc60384011b9a115c53086d70016090a0b7c011095a12dc94c8dd282d342cc008800300be1ac425c9133180e00c420090eb1b9a37246e78dc522a6371c01f845701d609b403b86dd0faa1bbc38a80bf2306126c2e08e5b1ba500ee23a803b249a457c35980910006064408a823b242e11d401d924d22be1acc04880030322045411d80110f5249344c0403b807611d420a801100061ac4359927702d2024411d8191022a05bc0da91371b6a12ec6dd416f882a11d401d927702d21acc04880030322045411d921708ea49dc20a803b02d200443d4816f08d2488c35980910006064408a8c1104764afc0ac895b011a017c05f86f30f921c6437787d50e621b9c15780110f5209b4187861f2216091c00281e706f202746d482c51ad905be35980910006064408a823b1c264afa0b4c011000637648af8dc91ba2373c6e2808d094a05a40da913722f236920b4c26d01d6024c00887a900be1acc05f86ef0de61bd43ea87c90f5a1cc438c878702d236941bc8e0f0482187c0f28e6882d309b407580930022000c35991791bae1aec50e802f02260aac1568d8d055e031c187830b02d205bc32883e11b8237548ed8dd2943b004400191791bae01b40a785030acd00ee23a803b249a45548af49818d9a464c3018da28d9b4a446df462b9c5a38543018e34807710cc23a8415002249dc366823b007644dc6cf8df10c5500ee20a847524ee1b3435980910006064408a802f047610cc35886831a7600ec2c08d890af900ee23a9277082a1b34048823b0d66000c0c8811512b611d420a92770d9a08ec53486b30122000c0c881090d0a0e146088433232e00ec4c09223055e2872534c683086614cc34085e1011a397c6db8e5d238a143c46d4a1d84da10cc34085e100be287488491c10b8a467c1e38e0e930338b49378daf1a6602348b0403b8d9a08ec6088433232e017c01d91a314d238b404581eb238a260269dc6b301b6))))) (q (q (q (ReplayFast.packedGroup 6 0x38c6e990971b810a5617f92c2813b008406b80cb00061acc37f8d59013a0a5470b409d8dfe1c1472180211c0a38ec0018d59013a10cc06280d10d0a180c44983851b6238dc0df87db033e0dd44a848958d6a12440cf898e912707146be488f803a01fa37fc02101ae032c00186850d661c1493b85571abe382c37f83851b6e0de44478e1d052b0a54156488f9c16018c72f8089034a1ac435983b503d62d845ad86bb0c5a18843148e5d16ba09240df871d0cd61e243318d0a8dff1c142ab8e5f004206f40e2922b1cba1aec44783b51c3a0b040cf925507de1bfa447c6b10d6649545b0485b81c646923abc60324d51c168ad80208e030de408782eb00c61ac435983b503d62d8412485630e021c72367c1bf0112069406280d10006355470f8ddf1c0236b4025849901e2018c1bc87051c1d0c7635a8491033e0c740bec3b502f90c767008dad06f2251a0bec6b312b905663598b4e813b022401081a501b24624449919724ee027471d8e051c8638e491c83fb0b8a05646d8810f02fa180c70b891d249637e402180150d9e1f5c378875f017e45fc071917682fb05646d88685070a381406c88931c8638e42e286810bc247520acc1410ab649ea04ec02101b2224c34085e101ae032c34286b10d66155c7058e5f238a027406c88931cbe471434085e10d6206f40e28e5d0d76496c1da8e1d13720b040cf409d870a36dc1bc8b59179a2f441da83cb0c4238745b78e07179d008600186b30042024c17882ad013a0a546a6409d8d66008404982f1055a000c04e82951ab1027604481590d66008404982f1055a009415482af0582492c0d8809d02fe05f414ac0ff004a007418e417d800605f46af417f820e12bc06e417d8006359c2528d5300c605f204ec1590d66008404982f1055a009416086850d021ad42f0817f070a216c23a8491013a382c6db8e5f238a0de45ca409d8d6a0b04248809305e21acc15482af055a1a042f0918903ca0a3c04e8757143a1ad424886b106f235b46da82950b8a0f4c66b47578d622e545cb8629173902760448dbf1cca1d5c94f8e57021e027242dc6b30042024c17882ad004a492c16082a9055e056404481b110b603fc34085e1111e037242dd197231205f423a81c68dff1ac4359895712820f2c4a14475820e12c406e417f8d66008404982f102fe0ab20acc6b30042024c17882ad05821a1435a868314ea124423a84bf097a05646eb8dcf1b9637140bf83851b4a14cc1bc850f171d05660108475097a12fc0ac87a888eb1acc04982f1055a00943588a5f0c910566044815914ea008404982f10d660ab4160828f1c96413c0bf84751c1636dc7278e591b0239741758379021e143c073916088eb392c8c48089058229d4359809305e20ab40f282a9055e492c61c810f0ab6398c72a8dfd1b0e02761fd804301ce027400a92970dd505fe01780250d0a0df40a6417d8006354c6b08d511a8e0bac02180e71ccd008634086b30042056496781b1035e38fc71d8e051c2e390c6d891790c06178471c85c502fa307a0acc1591b96392c89b41599c9638fa010c47522a6000c3428021070a0564967889511b205fc6ac8e3b1c0a390c6d880ff0c060dd4087806300063564219806d0d6238dc4a884bb0b02466428181470dfe1eb438d910d0e0b098c03f417f8d0a0e1423a86b10d660ed40bf8e0b1b6e397c03181eb021e0de45b08b5b0d7618a472e82490976160438e85030e031e24380814682ff1a141c2843302fe1bf61b88a1c82ff0ed435886b310b62d6c2ad86cd0c06043c735817f0b02140c0a386fd0f921c140c048d9912a05643428021070a1a042f088d91c76381471c8e431b62171430191d491b3056434085e1112a4b3c3428021070a1acc1da88d91c1636dc72f91c506f22d6246cc89502b24b3c1da868500420e1446c895b14d212c44c04a6981fe019c35886b30d0615f42c0852f0b0a01f48cc83ef12d226d64a083cd12b126061da895b13021a042f089b5143b0dcc6d549b58d660de46da8dbf0d9a4b324c0c0c901aa1ad43598b4f0fb612424adc0030d66354c6a58d7f1acd22560ac92cf0aae38723edc04b063b0a2c03f415982b2374472587da82b30bd401086b102b20c7425e9274863b1a141c2847522a6392c0e3831d0f5338ec383c55b1c810c763418e4b0a66224c53a86b3076a0c7461c87071c16393c72e83790a1e2d4a383c6b50d6630e42ad8e1106f22d3c3738490863b125c2c78c39063a043c7058e4f1cba198c8e9431d8d66156c61c8e1106f22d520e3c00320e1056670e8e4b24c900860ac81c7259e008418e917908664b3c2ab855522e10c7638380ff063a1d7407f80690d0a0df40a680290036037418d90f0863b1a042f0870701fe0c744c08e3a863b1a042f080ff00d21acc1da87a91c16393c72f85c51806225406e831d01051ea634085e101fe01a435888d90afa160428f87a90b2123661da86b10d6623643018c2b0d764b4a46cc55b1cd5008606481c702b21c1c4ad802111b212ec25785210b1646ea46cc707004201a446c8569211a466438a495b82b2071c383849700d211d48a9895b22f212c48c485571c76382c72786631cbe02fc37987c90e3249548f749819c0a38e472185c50c0646744da495b91b212bc2ab8e3b1cba397c1da86bb1835236606486810bc2) (q (ReplayFast.packedGroup 6 0x2760108003053202740df85571abe1c2e1f680fd00ce466c0ed470187c61c1432887011c191c1635886b317da320c1e98b728e0348bc35886210dff0dc45bb41598d6205641e58b9c8da31acc1da87568d9f000c3598d551ac20ed43019234813b027401086850d621b3c2ab8e2d1cbe397435d837d24aa0f8c5bb46cf80420fb220ac6b30c56493c935431d8d662fac2ad86031cd50a6601083f1013a49cc0d880030aae357c7058e2d1cbe37a403183e7243a38b46f480ef01121ac40cf897912ea18b460a417d82fa012c07a8298852b018c546410d81261ad4359913d0551027601092730362022435a86b3013a0a3c04982f905520ab4157802503de0b6408680f7082a43ec06e831d096612f47058e2d1bf639648c482650529105635a8021013a024c17c86b305520ab40f782d9021a03dc01286b101b21934324888d037e071a18ec6b50042027404982f90d660aa415681ef05b2043407b8025055e0a3c93981b1011243ec06e84bf097a462437f855b1c92482414ac0f307c64422086c09d0d660be404982ad03de0aa4157828f004249cc0d88089021a382c7168dfb1bd2018c13283e701de43ec884410d8042027404982f90d660ab40f781e5004a0074358810d018a03643268649052a22240018d531a9e47448f4806307ce42b214ac025003a000c03e8d56821b1ad404982f90d660aa415681ef05b2079401282af051e49cc0d88089000643ec14a84bf01ba03d40868d56852b49cc0d880890dfe043407a80dd096612f48c48415011206c493982950de61f2438c86ef0faa1cc43588a8d0b821914327855b1bde37f40778265251d04360018d531a9e47448f4806307ce442204ec1b100421a14358809d01ae036432685c1021a382c70e831d037a06fc1c28db70e02397218ec0031abe1ac406c80d70c92193406280d107e237a4446817c821b027406280d1021a06fc18e911b038d0c7601092650e161b44382410d8d62027406c80d70c92193406280d100421a141f8810d038a0e1418e86cf076a446c00186b31aa6355c6a78d4b07ce0de45a546cf838a036435880d70c9a170432492730cbe1b3a18ec685013a034406280d90d62035c3268649021a07141c2865f0639043601083f1038e0434446c04b111317ac03f409d80421a14359809d1c5a38741da837d07da4954415c3e316951f6e079849d017d0a6600190891abd05f670e8e2d0d6a1acc444409d80421ac404e817d20d60a64368870b0fb6012c84b47db8d6241ac0e3470b876a008493981b101121ad435982d50fb60acc072882b1522156c2348e11017e07ac93446d18d6241ac37f42998d6241ac932417d804249cc0d880890d660fc40be8e011c0637741da83e701de22345f58469182905f601083f1013a12cc93981b101121ac4031817d0afa16042c18503053203ec36883b503d61c2c455804b11b237b41f184b30d621acc5f0848709a637943218bdf08aa17546f348d980ce018c25986b10d660f9c0778beb08d22f84269864300fe1704131910a9157160c00186b31a9e358c8e883e717d611a45f08505090e352c6ad8bdf22f211546ae470b80420274031817d24e60fc425986b10afa0a6436883b50b06378471883e509661ac43598be1090e134c714864317be115496246d189661ac42be858307e249cc3598e151bbe38841f380ef0da22fac2348be12582121c70d8e1908aa2f7a368c1b101121a140e5870b0f5a1bd405f8469209e2b348bc83848533018c0d880890d6a1acc16a819f11b20ed40f5891d0da235c415980e515220a6423491f88da31b4435988ab238e250602790668da3000c3598d4f0da2351a48ec3b50d6637841f2895891b306c40448e151aee377c07283e7039625d4385846915311c0e37a80be82fb018c01083f124e606c404486b3021a05f41da86ff0ab637bc1f380ef17d611a405f86f50f5a1d3448e417d812e130c8fb410d8d6a1acc16a92650dfe156c6f786d11b0d0276010809d021a38041da817d0dce380c70086b50d660b5424888d91ae90436010809d02fa04343738702923b0dc495348938932477a381c4bf0d621604281857d0b0a158403192730d6a1acc16a849111260ed43818e2f1b0623661598a8e8e07018c0d88089093223646bc8d8501e602fc28286f31ada1f2438191b491b30ed407e80670d662a3c15982b5240e37da449c4bf0d62160428192730362022470a8d771c3e38840728499017e4b043798e1b0f921c0e1fd845924c10436031927303621c1493283b503d6156c7318499011238cc07980bf0de21f5c381872305320abc8a7810d1b411c1635a82d5092249941da87050fb7156c6c347058d662a3c15986ff8ab638ca0bec021013a019c8d8817c852b06047178deb1cc603bc9384181893202fc07980f11bc105f601083f10d0a1ac435a8491033e05f425f857d0b02164428f8385063905f60be858f1c2a377c1f38c42813b49cc0d880890006354c6b08d551aae018c0798499076a07ac05f86f10dea1f5c3d687030e461d3414c82af0566351c04e914f1a9204360868180813b06c400186b11a9e071c1f384bf0afa1604953859106f2147c6a5402180061acc01080cb01ae069404e8dcb1ba235346e2808d00c60bac14a92cf1bb2492c16082a9055a12946e18d6f055e00740218e6701ce) (ReplayFast.packedGroup 6 0x860bd87cf047602440018d531abe353c6a5806305d602340d583790042359c25286031aaa488c92582c1055e35446a380e300df010c7334021811a018c00186b305ea29d46b08479093202fc37987c90e32008412481e503d60ab46aa402185ea01ba008c003004249340088dd11a9a4b3c17d809d1b9e128403d817d050637240018d4d1b9601ac34283ed0dde0f8c6d2837f06e609644f581ed04e2370a0becdc9013a373c0328dcb249a371c17380031a9a454c6e081ab01de0f9c0be826304f6487c884417da49a372c6e081ab1b8e0b9c6e480ef07ce000c6a6920f1b9202746e7806505f649346e391531b860ac42eb91fa80f70044010924d1c564b3a008c021000600446ac82830022008403d81c71c4e493470b8e3b0006356403586850d6a0fb4377837f06ce390c301817d1bf20b4c1588271139505f6001817d1ab10d9e0018d5901fa01ac17d888f04b1071e00185df1ab1004601081c7050600420e3c663076a0d9c03d8021249a01ac34286b30022071c377837f0dce105437a86d10d9e36da37ac6b31b7e0f8c1b98b4a8ddf42548cc90f08dcf0bec035868506fe175c12f46cfa50e20aa0e3c36707d900461b3807b004249340e38003002241c20e3c0031aae357c35886b51ace071c835866d0d9d198e010924d06ce1bb40d8807b22a6000c35a8d551c2a3874331826304f60fb416983e30dce35dc8e380e5157a20b423491088cc701ec0018021249a355407e806b2252008492683671c2a01ec1f183ed1c3a1ac435a86631c4a156c711906b0cda387c24886511889198e1b3802100d6493403d83ed0006355434282fb0cc600748cc8259212a0dfa331c003249a355407e916286cf008403d83670bbf09fc081806b01050d9e00185571abd0c760de80dc82fb01ac8b6407b8042493403580030d6a01ec0be8d591c76389c70b831d1c86180c1b381010bbe01fc027804b23320b4c8e389228bbf000c1418d5886cf05f471d8021249a385c03d831d1c86180c6f18e2707e21ad43368e3d0ca20fa463d431da2d612fc383417d80f60fc4010924d0006155c6af817d1bd101f6035807c853307b411a418181de038c6bc407b8042000c03d8d5906ce01ec71d8021249a385c0c08e430c06000c6ac80ff04fe01ac894889480f7008400185571abe0d9c03d85570dde000c6af80ff004209fc0c08e5f249a38740d8927d05e6454c14c8e590cc6127c05f85df06391bbe03080651b6e1c24727431d81fe09fc17986f10dea1f5c3d687230e9a490c18e927e8bbf493470e80031abe01ac0f281e904b637ec027888886cf19ac14c431d876a03fc13f81b105e601ac1f08329254e4b541b78889003a20c214cc0ff04fe0bcc1f7833c830301ec01082f30d6212fc92b407b8f52008492686b10d6606046f48e5d1c3a0ed403d8e5f0d760fbc1f28bf080f7000c6af80ff04fe01ac3598a750b1e01ec8cc896083030084926818107de156c6f78e23076a0f9418e418180420bcc0e380ff04fe0fbc92c409d897a177a010c6850d621ad4010809d1b9637446e4818106ce41ac14c8dd90cda0df41f6870085333724358906b1ba603cc24c81bf0006353407e8dc500c6019c0468dcb24e612fc2be85810b0a140c6ea83ed0532224c0da8da522f242546e7919907f6116403d87b9086e098c17c870d03d6371a14cc6f30f921c6414c4367830202746e28dd1011a00846e58dc90d0a1ac46eb83671bb21aec1f6837d07c61bfa1b3cdd70006353407e8dc91b8a372c34286b10d060d9c1f6837d07c60dc45bb856316d22dac2c4875d0a590d9e6eb8dcb226e371403192731b92374c3ed86f30f921c641f682999b8a018c6e5868506fa482c1f1837110c6240c88682f91b8d060604e8dc500c6374404680211b9649cc6e483670d660fc46e081ab07ce03bc14c86f9259e376404984a5017e1bbc3ea87310e0a0604884928f055e187c15581e522151c166ec8dc91b961a1434086b50cda374c3288c750e0a17841c28709838a45e237ccdcb1b8a0d9c23480ef0356018c04680bf0de61f243b086f901de06ac03180bf0dea1eb43a686ef0faa1cc41f386b3251e457415787091b8e1c2e04990608e13000c6a6806706ce1acc14982b307b22fb46b7823f01ea22345f446f9897e1ac432786490c86035c2e085d50b021d5c6e74299804202746e48dc101de372c1f381ab07e237140318dd1011a49cc34286b10d66375c8b780bf0dde1bcc3ea87c90e621c641be920b06e24a3c5a58b7710c6240c707864f2596036c2e086431bb106060018d4d0202099483e8dc2813b0084001809d1ab238ec0c08707037e1c2a0e5c05120cd060604e8e050042389c16f80631c7602243588de3034e03bc0c08e43244a02fc37787d50e621ea41f4826b0626193c3288e3d20e605dc37c41819c4e378c07781a71c0a0b7c031808907d209ac2ad8e41097e06040e580bf094238e414c81eb1cc10a6625f80ef00c642b414c41cb897e03bc16f86b10dde1f5439883130c9e072c32482f91c2d06067138de301de060437786f30faa1f24398876111560c4a14cc6b10afa1be48bc81611b61072e37987c90e321bbc3ea8709097e03bc0d38299039522ae24c84bf0d62193c324864301ae17042ea85811c721d5e281918085330b7c03186b10c9e0c2432185c12305))) (q (ReplayFast.packedGroup 6 0x1a4c27c44ff8d2613fa1b4c69506d10db634a836c87871acc1e143bf8d660efa0c5c091031506260488188831f02440c7444d80da1132227c06d089d112603684488e1b119c00845df8126177a384c49b17f11c1e0d891368e0b000c8f247018d2a428237fc40721391bf6028908a8df301ac82546f78006359a37ac0031ac91bce0018d628de3000c6b046ef8006357a376c0031ab91ba60018d5a8dcf000c6ab46d580063552368c0031aa51b3e0018d508d9b000c6a7462b8006352a235c0031a9111a60018d4688a3000c6a64415800635620c6c19903190d9e390829a86c3185435b42c1837a0a1603491228323122435b418d81ee023c05790590159060603481bd029905f630c82d280770dc401d4159a2d21c8a085c04f211502fe30c848c813b008c018844a80ff1624270406f837e16140ee404780da1142020c7890e9d00ee175806303624a9c88687190f921d2a010c7510ee1004600186850d6a1acc008817b047600841f6837f0f9e00ec6af8e3b1c5a36dc943806707c62d2c020924d1c3a0a4c0be82d505a6012c07a91448083004411d803b1b6e01046f481bb224e064c0ad8d9c808300ec0108e2d241a382c1f68685002208ec1bf86b11b6e4a1c71d83e316ee1acc5a58861036a0184170817b0f9e03bc0208e1d24460abc8b2862d21f6397a020d10d0526452201dc01102f61a1411d837f0f9e008404880030d66023402381bb228e449c0c88193005e008c0378a631ab2389c6bd8d9900c203f4072804100fe493470b86030566390c04c82fb013a00ec37580dd04c238e43e484bf0b821d848bf8e4080ff004402381bb228e01bc6bd912703263664020817b14c601840108e27000635643598091032200bc0468e0506ea09ac03f80bf1c2e488c14491c8817f0b7c072910d0566453203fc06f0042389c135801102f6298c1ba80031ab21acc04880470376064400d91470d0a08ec1bf810b13dd01be02380110376449c0c9914702f61a1411d837f0f9e00841f686b50d9e11a4037924d0dda0b5403f80bf02b209ec8e3837302fb1ac43598a7d14f60f2c5444159802208ec01083ed008e06ec8a39127032605ec342837f0f9e11a4037924d0dda01fc36786b30122064400d810b050902fe008823b00420fb402381bb228e449c0c9817b0d0a0dfc3e7846900de4934376807f0d9e03f435980910322008c35a862b06e60bec0ac80dd0966124203fc6b5249a0b5404686b10d6636bc6c58d6d1b5a0f8c02080e505661b3454e8a8b07ae399a037c0110d0a08ec1bf802107da011c36781bb228e1ad437e836702b1011e046801102f61a1411d837f0f9e00841f6818d00fe098c0238a631bc6389c03081a900de3814926827b0dda385c6fc86030562390c01d916480df0fa40bd8a630352018404687cf0d660dd416f8b4b08d2459415782932446385a023c07f04c60044010818d011a05ec342823b06fe1f3c1f686b508d2011c926827b0dda0b4c05f817d21d6035c160806f1bb6377c1f18373056229f2037c1b500c21bb40bd868504760dfc3e783ed00de48540c042c18d66378470a8373058105f6376817b0d0a08ec1bf87cf07da04540be86d5030306d4030837308d505f60ad8d96817f023411d8da71b5e1b441f386cc808f00440bd868504760dfc3e7802107da11a403f8263031a023404886b300f61bf4939817d008e02fc06b81a5038606041b084150daa44ec23546d582b6363a235c6b301de0f9c8848b4b0526055c6ca441580221ad490a83678922072c24943618aa638ca0c0c23b1b4e36bc0778896817f0d9c03380910d66449c0c8811521ee068a03fc011031a00441b38067017e031403f410b8d6a41b424840bf80220d9c03380910d66449c0c8811521e6068a023c23b00f60234131817b06c249cc234846b0da206d402380d7030237846ee8ddb06f24ac4931871d0f121bdc36a80bf01ca4a6c0858414830306d4939823b00f601bc90a86e680df0604086806f07ce471c884406f9af237dc70a82b500dd011e11d807b24e61b4404886b30322042408a86e91bba376c6c7837903ce011c120801512021c72374c6b30122064408a81b524e608ec03d86e78dce03bc1f39109055e488c0ab8d9105623652373c1571b2d1b4611d8da71b5e36a40d580ef07ce442415782b1244636b2367c08d0376449c0c991470476000c3588d571a9647ac6a38d4905c201840da80410d9e026437487d70de2224c05f8d61094641ac6b246cf80060abc15992231aa91b369268065114a36d404e86cc831b08ec0018d4b1a9e06340ab8d48831b000c08a90eb0386154c6b24021802205ec010818d04c61dbc13f86ce831b008403580110476024434286b3031a06ec0c8802f20f10636010924d00d6004411d817b0d0a1ad41f7837f031a1f3c410883105ae1b3c00e80f900fd1b3e010924d0006357c6aa8e2b0c06359a20ac0470029008600884150041198e018801b085d105611d81bb01221acc0c891270326105400d80230e29177e35991b2882b000c6a5815b1a9100860088003004235641458003082a3562010c01104761a141c2802101fe0d9c844441586ce03fc89f4367809a02443598d2685830f945a5829314f905f60be828586e605660ac8b64838f013c142417d9b56369c1f2837116c901ee03080631b55) (q (ReplayFast.packedGroup 6 0x14c26e5c53f1aaf139c6ab45ad8b2e16b26e4c05d12b1370e32a86db0fa5059679f81651e4d14c603685309b8312f43624dbf820a03dc79e4d3b8936116c69d843c9b7b016409e4dbb8c0618c26dcc12121d136de75786031d4d36d602e80349b631684346415985ba0c2c0ac923e9b5f16fc30a8617016536b616e81e905620a6a6d5c0db019236a612d801d227d369e32883129b4b070408d81549b4714746d0c4bb089d360e25a8d829b3f18246cec28f077d0b36166833f81f202c219bc33f018e0cda6cdc2930c4240526ccc351077d365605581a29b130dcc7cd48f98b2a16aa471c5cb11a31de43c6413f8b2a447209dc13f003604ea400c6210d7d1e1640088e30f0a23e42a288d09b07101c22548fd8b521e2c3d248f5820a0782218c201216110a6214801f0861236e07d80b09193015c2408401085522f634485be90031e1484388f88f0b200446887850a6a13ec27388bd0a6e236a3c2c8c90f9a1e1447e88f18d2e1ab2464c8c911e21e8c47a48f786960f12464c8011b121f344648d830f4623dc6b24d839b2a108446848f78f0a23f4046808b0c1e360c47b4d9784560daa6cac68309fe23426c8c34b06d5363e1a583689b1b108427f4d8b844a0db26c4c78511fa1a5c45e853d0d59361e27384fa8e571e1c3954d5d884216fa47acd5d11e9200640088d09b0b1a5435b4d8391ea182e310860a909b075c1f74801900204cc1d2884c9b0308745a94d7f8d220d826bec13109fd35be2cf859d00691e166b787850f2e1ac447a8d5d11e21a4435b861511910cae18c832a9af735d42c74d798c7a18ec06e8d7509b2163a6bbc63d01b935d60ea81cf01b935c6099836a9adf238c3648089011a15842b588db09ca157a6b6c53b0d59359e19483f09acb1a4435b4d6386960efa6b0c3290cd9357e0f782a69abb0234045860c9ab704cc1b646af8d5e1e926acc32107d918362cb860c9aaf04cc27d4d5580c61d948c79115232a002c1214d53811a12943b44d519c9a172a6a7c057015d0f7e1da83de9a9b30148ec8c069a9735340d78d4a9a9b35347bb81b71f9135360da81b103723de26a5c1b303623ec26a4d1c30ebd351e21c8d3ba2fa01da699c2e107ce0f62693c6950d2208da0c0c11b0301335e30c849299070a1c9424c7b8cc20cea622c12106960622042c0ff010930e608a81bb03260622615c233046a0d341b44c2781ce011404c47db856207a43ed4c1f8672036c26f4c1b8dba01da60ac08900c60bac0d89116982316943464bf9a29e066402982cd059243844dc4bed8ad6162a204c40b08121a325f0c767086d2f3e07f87b8972b12bc2254b8f89ce13e25b0c63b0d892d7625e844a96a70d248584b4f820e4aaa566c6670d6d2af62b586c895331b943b884cc952307140a64a8f803244fa546c2f50cc20ce2534c263227d298e1b880f4863b01a418e4a5f8206137c33486b6943b0b2c35b49b9827204fc08b90b093030fdc21b49758a06053a4aec6110d6d256e0a7803108912566202842e9247006c844491d87fe1122481c4bb0a52113a480c4bb089123663a0871a9157193c2fd48a5885e185424848978a5211223e2c0f70f89225633286b691271474224488d8ed2461436e87671119223e0f88234911b01dc003843691131a3c35b48318a1e051a415c3ff008d208637080768fbb0fdc21c47db85ba472c14d47d9805e04741b482388faf16ec217475d8f021d721b3c08b056207a41b347d5809e44fa202c40508061a32167c055059e122c05847d1859e1ada3e7c56b0d891f262dc86b68f8f47b407a47c58322137a0c6c05303191f0e8c5843886cf0b741b347c1810e399a3dec06322151eee0318e0e8ba301b42e847b9809a42223d8c4a1225d1b5e03286d68f5f022c92147ad85fe309a282c2eb0a091ea603291ee8f4f128c8bf417f80da05fa3d0c49b23fd1e7617291ae80ef017c03b424180c6090214dc08b053510ee032843a8873019421c4099810e0262236c08d08d910de0328436887f019421f443d80ca10f2122c0630489092603182488487018c121424780c6091a0a3c061028d026e043809a853f022c14f429d81160a723cdc7d10f811e463e8879a8eff1f443bf478b8fa21e42396c7d90e591cfe3e4873e8ed31f548f040158faa00523a9c7d50ed104463a981108e5f1d4c39747818f161e023cbc7bb0f4d1e4e3dd879c8f131eec3c946cb8fba1b2a3c3c7dd0f411de63ee87968ea31d443d847718ea21de23adc7510eb51dbe3c487ae8ec31eb43c347418f5a1d02387c7d70e1d19de3e386768ebb1f1433b46fb8f8619da365c7bd0ced044637d8110802b1b2c00a4757876a06c417383d881eb018c704404b81ea012c89f474f895e42023a6c06b10611b1e35886c68e47024c8604721812642f238ec06d20c91c6608290848167023c05940b1811e02c21b5c69506d50966035825888e702542394477812a11da130c06b04c10976035825c84b701ac12d425f80d6097a156c09305590a9604982a4854f024c15342a981260aa238ac09320bd0aae04982aa87831acc1e046c58d621b12364c6b10d9113ee34984fa889701b4225414d80d205320a9c06902a5055603481548107019c04140af811e02ba056c08f015905460348150829f01a40a745bf8d2216fa280c6930a0113f634984fc89f3) (ReplayFast.packedGroup 6 0x19d6044885a8ce3009c00b87d68a2319d433885109ec3139c6c64e918d2e1af2747c61901561252743c027002e1844307842c9d0b08242d7477d8f1e1df245ac013000a351a332c06b00d20e0c332486580da219422d84611edd219603680671d22114c747483b80d2019c7424665a10e19940368069119620ec45c845b08c205b40b18f6709ee3ed241dd0871196199406880c300da01ac034806710ca3ba474d815b02be3a1c75d84f703ba3b9c09984531075219684388cb0a823d844328fbd11693d8684388cb0a823d827dec14500d2019c7d1c3711d413d86036806900ce21c446b8145072a3a9440d84350bda23827adc06900ce0dc41ba8ea09ea7009c00b85b7085d20ee432838b10753c76408823690ef01b403484e70a5d202e0b38e968ccb202c43b86649d0b399c742816b1d4f057c7414e8580d2399c0338e6b9d2e056c7424e6782e605b40b18f60828f0924890814690ef0354068857c8ccb019c37a868f10ee1adc06a80c30cc921de03480671f7a058c78e484b802e009430a86190471202e358868f01aa030c7ad884b1cd61a3c358880b1d4e03440618027002e077409986b706da0da42dc868b185613fc30c842c909743942f685f501aa030c27080d100da01a40338ea703ba399443b884b1f72058c78a48779cce21ba425c06900ce3d4c21a8877028a0e2c754884b02da04cc7b44f5b9f46035406880c31eb617bc2708fc903c23a9a7e4c80b018617bc35880d3004e005c7bc842b1f8e0ce41f64fc78c2e08ac45ec8bd21613de630a8d84901739944054f5b8d621a3c7bc88951eb5202e7e3838b072a202a7e3c80f074220d27b1c06b00d20d241c04f5b80d601a41c18027002e10bc7ad806b00d2019c7b14f79804e005c21780d5018601ac034806709c23de27d1c0d5018601ac0348067004e005c2fa85f309c210bc7bcce651eb63d8e7548eed06ea21aa7adc06d00d2058c7dc8fb708ae3d4e73388649d4f01a40338ea71d52057c7634ea782e6058c7c14e6b912a1382734c06b1cd209dc13a8fec9cd301ac0338ee304e23b3a3aec6a50eba4372733c06b1cce0dcc1ba90009ccf01ac0348f9906e23eb2732c06b00d20e0a731c28b010534ce0d58d329cc30f8c13583129cbf0b7c3de4e5d8dae090a72dc2ad1cb30d441e04e558a42053a728c1e71c9f0bb41214e4d89f204f2725c4c7104320843bb476d80a202023acc7590ed9392684f844a9c8f17646f34e4581b203240f04e4383ea0b0c3904e41a1c6096271fc1af021e051a71ec061036e342a71dc4ed1c73103c3464e37822e00741a681369c6b0b941244e33874e0e744f24e318d2a4162714c1d91c5138be0cf81a3022a43a2716c25506f938ae0bd83ba9c5313542c74e2580d2053c01480dc9c4701ac12d802b01b9388635986b68c6f18dc3624e1f89ce1a3247ec5970b5121e631088758b2e23f4303486d869e04b41b548698b2e1e343c38606904b187c2cc8606900b186405582d48bf317e4402835b0d1e222c70188251022207a412c5a70bf520161ad85f9072a21e44128875100a023c04988f904020b5c30c8868900b0d6c402839510f221b4442c78f11031ed4429c3ed05fe1952412c35b0d1e380c408c6170d6d20164458881104a201444585fa900b1fec1c488528bf30d6c44585f90ff620444428805105123363c587b690db187c43e48058712215a3fdc08f0126185c11582d68fe7023c04983210fe30874168435b86b6224470087f28fd70dcc7f7435b90da0d6c70087f10fd6384c70088370ff620141499087018200a400c80930a8a04e484481451ec605b474e48a5812a023c0168019114a123a421c5850d911fc61ad87f10ffb3804404435b8fe223ac436835b0ffa2334047809121ca0684099838b108516c633383ec86b7140c3fe85b10ac23894362908706b615222d8c7fd0a0621b406780cb1c3e421c2bc86c506b6140c2a4435b8d1e380c04a808f005200ac04881a10d6e388427a84f70266196c247835b0d1a16c430d4e1f8a06387c41b80cf019615fc04980911c46389c1da81451f45389e7d88375200938962b188ee9c473de41ba8fc69c43033c060865f09c1387e066802b04b217b413046658cca138270ec33907e521b643688729c371524843486d8fe222144368e198a8a421a709c543210d1fc670983990fe1385e82986be9c2b0f4c6cd4e139c020e644394e078c22381a708c7890e79222e04780930652222a700c08f01223802707c53f1b0d3836319876f1a15382e15a82b11eb538267a982b31ff1381e04a808f09a61242702c5970b55380e04a80109c03075c0cf4dfd85261822456c5cf0d19222e30982d48e8f1e5c3a34863915a222c1e58862915b0f1c1e988ac906f00a4065814c902337f441b83a3102137f61c68397101937ee0e383f29bf313842484df7811e02440cf4df38f361f826f8c2f703ea096a6f7c10304f207b41798235067237b630786b69bd70bcc0f6827904b507f602b80b083f707ec0fe868c9bd3022c16e8d0a9bcf07b413e825a802b018c0f380149bcb12941fd85c5087d378e04684a30ed1378617581b92329082e13481e70415377e34f86be9bbb040c0df80dc9bb712f42274dd78cd612bc26f4dd585e20afc0f782a49ba700c46d890510271373607e87d48d831b043e5453180d2)))) (q (q (ReplayFast.packedGroup 6 0x11dc25684b91ac2488a41fd26b24de184441f82a1231a33ac30882a1231a45fe53c9244854318448bf83290c220a8241fd26f0c2249ac41f918d162120fe30883e1012a0ca48bd883f162149be9358c0508ee036c25684b9006649b41538cc5095a3664937838d171949c62728aa6a4df24c48898b10a4db184c6b0526ba4d649b41d28c54a4db0e74935c6c916362c74588925708ce162c29a86af162a2b842f591de8d5f1abc91452698c222222933c6131c4135963078d64a417482c932c5e10bd60962931c3ab15d5463692b91132319495e2569256a4c30eac578525b8c521a7c35e5181871a2a0a150c8050542460292cc3a913cd495e2698c04a31b02548c68e2101b6036433f90cd077e062c01782a6a4ab03dc056518d980e007c8c68e290159493e1c98a94a497143c7a052499ede3cba917c5990c5232c241fc4d30b1e20fc9178ae0a48b0e345d05243865e0fb2920c24d070548ee08183352473035c0ed4a7994f23662917ce211c5219fc0e890c901ba48bc336523589a6163a917c2f9077d4846269858aa29748445784a798e42452a539ca7314f148ae5d3838718a138e62068e38a44700cc00f9222a45316643148606a44b1a3c7105223881e10042df85f10461487e21585bea43701540575209a412315290ccced079a2e82708ce1106c5485e1d18a16a40f0e7c903521584420b4a908c62915d1318634d8c60a41b103c2d2515fa2be2c5a8bdc4ad22f511ce2568472a4171acc1a88db0a4130e1c5d5520787362952902c10707e147fe25684e0a3f719b419285fca3f31a4c85451f7812a414427c84fb080204ac01a50478c52411a412c6af104947d61cc8ad0a3e7301c2568494a2a7025401a813722a547be1ce8c7c9afb108c6be478b8f4a1e2c47e51e981b205328f2c2f10559478e0178031055a036c60351c581ae03648e251e18062007c09e51df8752275a8edc39f0746288a8eccdbd21d206828eac39d1909472e01391caa3a70c8416c518389da00d28c0d1810652460c8be8027180d47463c387b2a39b1a8c1e686bea36b46d457251818d66025425c8c07004e100474784d701ba1adc0c29180a39703546034d658d6635928e4c4e1020a067a8c1c095065235848be84d72306061406e51c785f21b128e2c2ad0066301a8dec37f2377070408d818aa36f041427051b587262b2a8d9c4b90c9146c63d191af8f6a194a8d4c32104420b62823c563208d469634f86270d7945262cb9148a343468467d51a3820e0cf2823c435208d46863138cf4995b18843148cac9a3b18843148d1ca33f18843148cf6a33b1034018868f0d6614cc71d83510299466e849868ca33313bc3464d098ac634228cbc0f324a1464e1cf8c50a31b134c6a6517f865245f4603803122fe460e35986b7230319fc1e0517f831606ec1f8517d89a245ee25c866ca2f30e1c44151778c3e33e2658c4350b912c9e47886ad0d362c9a655ccab196145d622485e0a2e314d4843516f8c4243d28b6c7970fc61afa8b4c425045a16fa8afd15f18a1377e3138ddea2cb109424a51639a4a0e345de515f873e33f2357c6af21bd450e19483eca20b07d417b82aca09f0be43244e4b81da392a3ecc1130fb1398634f904e9c170b847304e099c1638226d3c0f31b4d37860318de0a1af12742b34d3b81da34ea84dc0ef22850f7e17383de9c6704043dc47b181da1ec270fc3ab1c6537663498e1e841700f4105409b81ce026a6ebc1071bad320e0838c828f5f0b9c3d747ad8c3a1eb23d4c2e90f511e9e03287a69ba301748824dcf837a053a6e3c3cd21ad3716001909a8f0b02240468dd12166373c0458dc7249a37148998dd90d021e12892c6b3031e00c4892915b81b245566038010a1bb070c86e467b8ba619ea80cc54110ed1c5617b8714a02f406480b84571ded454e20084fea29b171472e47858b8a17843c2514b86a20df28a4c2070b55451e17f83eca28b1a6c356513d8d421af289dc20511f144de017801b046d44be0f6825ca2531a2c1c0512786960f02891c2792481448625c82f90c8d397645a8e5ca23b079c13382409c6b07ac71a4e838d4a1a6c3508d3c82e305c4741511b99564aec6574cab8c4e1884655511787560e9456e510d8b5e23364668654a217079c1758240a20b0a1c15f85bb21fb07bc11a50fb81ce127c3e050f98d1a101487bc5a30069415634b90550d7943ce2ea8b5c8e4307d439050f185d60dc43dd50dd824643a2860c0fd010542f608190ad866a3fe419e4645812a01a41bd90e30d1a103c01a46438c86036c32248e38b2a23e431388e28cf719ec34086870502438c179825aa143079c120820f213b1c3c38b4f6b80ae02b274ace9502c63daa84bc53b19d542560289088a11b03fc731508581060204064801f0891393e2e28e4ea0cb01a4832845708b63eda7b7c1e71edd420691f87271bd141e6278868ca0eb1a1c27f50738aa241c62a784e709fd41b67608ec708a63b0a832c06900ce3a8c830c4531d51417e30a85f6a09b0a4c826504f8c4e1722825c68b0a6540160f587bca0030b948d44e8781aa030c2428e8709bd3fe630986b69edf099472f4f5389ee3dbc27b8f529fdf035403380271f93301c377c70d0ddd3ef6343852e9edf008c00b8d850279216e30085ff0b3616fa3ebc0d30186199c30086170671) (q (ReplayFast.packedGroup 6 0x4a445834359a50e29e42cb86b324d21b0c3cd8359156629c21acca790d860d645d7838b163d0d6653c86b324d21b0c943879b0aee33243508563157608241ac93250c42344c7ca8bbe957729e494386c30f361acc93485630aee2b2c5978abb0c4208141ac89db028a17b43218fc295672acc5418df3156d2aee58f8b2f263e158c993479b97860e2c59946c3a3ea29e43618c430d86433453c86b324d2165c90c913d14e22aec5598ab71506188427291cd0f361f8289ed32d060a4cbc3108d1d0412195c8e6913d175d195e2cb87df0fc61e3c39687a30db616b415e86072612195a997cbc3070e2cca90ccc6d18b22b946348b6b1be71a8427285631be51b0e1a592bb19760d2c95d8a79219a1acc9348c4b1ac60a3c90c8cdb19da158c3614c4398862c1c1c38b90a65b2efc1c38b2e8d971b2c3c68e04a19b43340c29283a5061b2268ec39115950a5e04a82969a2734746898d2a8d8733a467686210d854cae5d0839118954ca61c58ba09f2b05142f682331f291e6e1a186a90f3537ce1a18df2a3eb0d2c89391f506d10d666d2815106b20f026f9cdf325c54c9e31093258d7a4c8e8dc8e048d874c7488886c2a643016414c5317873a2c4a984c0970826119c98b5049a5e64c24824531f8d421a8c564516da2da4c7294fc39d253d4c762cb8608a6371cbc3ca53199afa106c95353178986123a98ac5990d4e187c11f85caa627434c988c4bf0d914c3e5708391158d4c3601984f0a617434c17c8d62a61308043805307989a0e9c51f5305880a10b2981c68f0d664c062fa92fe945730dc1d38a2aa5ff186c35b47238d661c8a97ec0c90afd4bee2b08512a5f313b483142a79ac64a3c15381ef0e014bde08f8150a5eb0e9c62852f3851e358a877c46721dd4bc625b8c04a5df0c0c32a52ed89da1a32975c4ad18094ba6233841309194b9e097822f06d54b9696e80570341367e18286549b3b1de43d94d138c3e3482664ccc91a2632ea337c7b50f661e8c82986bd0cde367a305c7b50f46367430552e38c421a8c35e52e18fbe1af296fc7d30f26172a96ec19d034203dc058442b803a00cc21552db8d22166c34652d98b3e08542df52d7a16614aa8b2c615014e459296ac2c10a594b4e88b8b01073a30f2905c0cb24154b461cf83a3142537e604780950182033c6fc5097a12e336a967c53719254b3604883c0a56f4adc24a52cb829e0e0a957c847108a4aba964c53d15ed4a1e36490d3097e15e40659286a58b04ac27f52c387322b2a960c5990c3e182295fcacf07222bba664ccc9257b0d2c95dc13306d133266898cc9160d4ade23784e0a4b3496457852b58a9e13e21e1c09101260f0a959c4bf211d332666486910d6616dc35b52b18182032c0f08df6a55f4a9c01a92ab830e0f02946ce59030e4a32954c53b0a7a3272946ce59251a06140a752a786ae0d6401a52a38122023c0d052a18b3e07fa94fc38b074227aa94ec1e1033d4a6e8fa90cd8786024c8665299873a4a628f4d0b3180a47a42995299874a0e2c5ba5281833a068407b81e0a3e747cc2494cc9a502332427c84ff025649749468d1325214a5e17882a6a5230e2c5c852878386482a664d2811992139c94350cda19a0f0c947c2f921a54a361a8927ba4f60e12943c68b07824a160e192838af212fc8694723877e1c8c34652818d9233226f6c6911bd9221e1c68886a4ff0e2c441527987162f0293ac5990c52367a937c193078148a60e983f099933324914526b8c1e2222914cd1319a9332666483a508421acc66985b7111133462cf859b1c91332693583a51aca344c6648cd0a27b158c89e4cc98c42334c9148cc90ac61a8427286bd0fc229e45c883430f3616642f28ccca4db12cc2704e918ac63a42935cd13199d48a6273854109f1482e06b90cca3970ac432a4d138d22344a87cc6b3006a0d5c87c519d886a39828a9c40108ed411e27391529a2718547104d07854e366264fc0530159322e1c58bbc881f1acc93742a18542103c645854524ae162a645c2a1081e48a46028477081a12e42f790b30bd2454c5b08467193e322c66a4c9f9a36327c68390471a25322e6648ccd233a322a4e4c209040e27228a9c5410a55103e15086930d6602548e5840f24ae163c9148c0508ee036c0198031003e1034200927522a5103e207926b19a519ce3398362a3eb064c1f745a38b461a328afc053161b03e405646af8ac6343a207d26b180a12e4362926b08ee103c206801f006200cc60284b9095a036c1d291cb21660a842338b0d24da49e41538d99126a47dc29a91f50d5e49945954b0da4d611dc200840d180a12b406d82a10d261acc04a915f074a49ac23b840f081a007c0198c050972036c8e590b305421a4c233893523ee14d458686af241649f61d58ae8a4f71c841df5279a226454a8afc58f22be49d627f81930d6e184c8665273a0ba1ab2937c3511bb1457e06c915ea4d70a84914c693244b1844710519d8d42165c3149229086a1e943c885c8a3270eac573518d87322b028afc0c9095a076c2c7483f8826049c27f42a1a33a1844912883f233a1844150915f231a339a8afc83f22bd0a8641f8cfd107e2c5c8ce82a12325488e3079222a33b330441fd19d0c22489441f519d980a20fc5b080d908ee12e485985e9233a331c65f8c87208e32e26b0c60f180a) (ReplayFast.packedGroup 6 0x458c3bf856b17da44f429885ac8eff14f429d8c90839f073c6e192908c1711f435b41cf85420d2c95e8b9f039e1dfc30541cf8a6a341c15381cf099e0d2c1e0858d030a160232bcc33192e2dec32b8c9a973f0d2c96682a10a6a0a9c8b18dc70ad644f42988b9e9b8f4af41508dc319c3338429c8c989b8745c41504d799c2e2f52683c34b23e9073e153859106960a9c0e7926f06d6337406d85810b1533766af8d6299733edc751845b1f690a8636582a0988f14bc548852a918b2dc40a28c5c85430a841d282a1118a29e48c64bdb91e21ab41cf8c6090ef1a5c34e8bda857b0e948c642a1857a0a8434982a70d66311c1a892cd255632e470784e71bb204c427c8877080a43e42d281fb077d331e8f78b4299734a34623c8c52522421c15ec8c505421a4c1538545057a48945d5cb0b15df0e7462343579c3e2bba15ec2a10d261acc97f8cb905420a9c2a288c517560d4415e835697570a9c150853f25560f041df81850e42053c1c18baa99730a841538545118a32e415382a10a8a0f0429f812b030a053c1df8721118a0e0c9484cb986a24a42658d1d516912eae15082a70a8a23149484b9f8b5a162c2c8856f1ae92abe1ff844c954f165c30343578d164a8c1ab48d389720a5a462d2bd05411c8e94b83be85431b2c15083ab14f2473235fd219216118de3108dc311e10d0e2b5863685430a841a186cb06a20d2c9048b1a8cdf006409e92a286870a9c70982a7109a0d0c1a8834b24562c5a1a1c2a7109a0d441a58343152a29bc1c38a808a23187c6584343a61e0e746248b6709ca0d0a150c2a10a221dfc662451185421dfc67e88c50a220a9c682866f0986134c68086210e4519be46982a703ae4b3488985910a3e15a435f927b219619ba551c78f235d19be5578d0517563404310866f09861c8a337c6210b2e444c2b0908125c619bc3ef878f23963812462c5110c1734143058c548caf1a8c1e686568c1733f455786b30c1634043088d850fcb0e7458d460b860a188430586548eff384c15347238c16194a288cabd054d0af682e885485431c8c15082bc86871aa41a142bd8d9629e466382bd18920e445cf42bd89ca158c5c6930918810a8639182a70a220a840eb82bd09a618442c786bf0b02036c25b84bf0976123424882a709a61844336832f217e029c21785fd0066341c93246bf830a482a15eccfd1a0a3844670856314f234045d58621028a1a843f286bc854333f415386b30d7e18446c282a10d6618446c284d3012e2abc58d8209078206140ca858f0b0212fc33682ff1c0a4c6c15e46bf8efe341232bc621060a1afc21886568eff33845578c551a021a842b191c1040208248588b1a854318442698491054212dc6a645118a221b2e42682a68a2314446288cff19ba158c2728cdd261229e45d345118d6649a4365851118a62ab466f85630efe4c8c100820921622c623bfcdc714f22ea2288c5970c42231430586550ca62a8c9388aa70d42158c35e87df0fc21e3c3df877f11fa114c2884aa395460c14624460b8c4219bc2a9860a9547188435085630d7a19bc3ef93230caa1e8c7ca48c59866324454f86a10ac64704100820921622bca365ca7918ae0e445d643438b2e08241a186ca8efb03242c047238e4633148b192cd054e1acc444861b14f233045518b8d118a32e43548d7909ca15849818a35028a0814289877d1c091c8e1538723109a315453c8ab387222eaa391c2a725564b3434783c115661c8a8b1c185078135e66bc86c4a27b471c1df505da2f2229a708c4e519c11c8e39190d29567061435984f1004e10142068ab319934a3c1df4ab38b5a123c0ca80a10b1e15bc06e45ad89aa133c06e42a7854e33245594359874a2ca21abd31909fd0a9e1ac82a706960d441ab916316590d5e15383410d16384482e83570a6a13ec27c8127082644f42d6853d154144f6153835720ba0d2c9644357a27a0d5c82e82a706a24604104838d17861a5c5d7513da0ba0a9c1a5932886af0d5c1d2905c86af0a9c1a5905d1c220d441ab868b236a4a6c58384ff1afa106c957505d86b20a9c1a5913d1661384682e82a706a24914153834b162116b61048e110b592ef697891e8854f2ef41ac82a714f249e293ac68d21ef168487b51c18c420c1432b86bc977b0e94153d1c125764afc1538a7907322ef28e0d329257d0a9e58892bf054e4aac96686b323824b3c8588201075a28f4702878d0f0e49d434a88cb19ca433490c52cfa59e336a8e0d2bf23820a9e95f82a725764ca653c92c2a64f106c27f42a7854e33b295fc359257e2cc2992c05d085a4c7e0198234a6131a840a28dc70fcb1f9428952bfa57641728c6c3ab23194a4694c92bea50f182430e90d2a433084c1118034a3831a5c8e051f58782064c1b451cd87322d9a8e0c431175d45fe63f839317ad44f61a89278a223184424a50cd89da36c2840c62125c6444430442a7a0ba0a9c8bf8b10a0bb0d646754f9585624c7270bc39118f937ce1c98c508f171e2c98e4c8b85ba4202621c0f30ca20b8c8e04baf8d5a41747024abb87562d9a1acccc906b22ace53c8bb919c64af41c58b28919b385c3d9435994f20d644668c8b165923361a592bb19ce0d661ac88cd14f243949948b10919b0d648fa90d514f24caa3cdc309119a3812361c395142d0d6653c83590d86))) (q (ReplayFast.packedGroup 6 0x40760eb91ce9b8f371c80e83e91fbd41de9489299231940fe29e88ba9c3f1a241bf48b78a7614f445b415783ae068a04dc1570c1e387c04d822b0e0242c41a683189853109c614503d8c720ab2808c1bb21d136f60d1819f022a36f27fdc05b02793d661aa90e8990b47d46424f5789da1042365ce830d950c6616b82d906320ab270fcf570136274e099836d06d21a2c2dd84fe8137026c1abc3571c3e274a7abcffb02ae026c7ac8f5719d5403e11791809ff70eac7fd4f578c1e1a4435b86851fde4b9c1b490b10252086c00892571eae2d2424a4ffb81363d727fbc3ad1feb0e644f54f5d875a284a7acc09b236938260d1819f025238226d8c3491b610ae614982b89eaf301414b91c69eab107c27484fe9c13024401a4dd59c12403c7ab82b71fe92d2604a8b489b6736cc8088f5d056a3fea6d9cdb305620adc7ac4db39eaa0acc7fb4a7b879a0f2c53d4d61a07a1aec81f4d4185e20aa2383c6b7247a067a14bc0db052d19e617882a48caf07040a7433587322d8a199c0d7248d0a5e0648334813721341f081570c1e193c34883331c421adc04d82af065219e416a822d0432004492682ad2266478c0408467216647148bd918905b61bdc87486e7082a1c142be84a90f0a47ac383915c81371a4430786b70d0638841f781d3039a020c2348657013600448e3917b0842301c27f81332445026e043831f1baa004420a846711a60a5c6a08db30e0a125c25b86f100ca1c1c07385bb24a61ba48e180450135195e3408d5d11920042199c1570c1e1a446b08e210d6e0ccc115832905aa00448e291e323b10cce1f781cd0aa20ccc6e686f30dce11a432b82b30daa3a560f782aa86671a0c0e38333063e004437990b3052e425c25b852a959f0e541d08ace9b1b3a540b6815b1d5535960e0811b029935860ab860f0d2219e471086b70d0216fc64a81d30aa2020c37984690d9e195c15b82b50dce1b5418f82a8992b3fbc0cf81a3012208ec08a805b00222d262008034919311dc2ce84010b7d19e619482d882af183c348808f02ae232464a867903ae1adc5a48fef00aa08ac90591130b2215342b6856921953256307869102661adc341868509fe16ec1b546799192012c3078691192a066433c86b6992b183c34886b70d9a15440bb86f29693183c34886b70d0a42c2464c15711921a4430786b70d060fbc00881991b1a3582464c60f16921a4435b86810b7e23240084b4980aa055c025860f0d221adc5a481d71ace08c49058033222642643774b4982ae1a4430786b716922fd66b080109693055c348860f0d6e015402580ab046200bc01981ed0aa21bcc84b86850d060fbc1be8011039a053484c852c94d7180c14d423b806600bc8ad90e882af2d240ab823b13a304cc262c4ff08d71a2c1b4423b9aca055c5a485e30c1e1a4453586b70d0613e429a89d083ab1a448f4869123324be20abcd651692012c307864f0d22472c8ef91b50d6e1a0434285bf25ce086c90582ab0daa055c09481990b22163c366925d02be18aa0abc6f10dd2055c379845f17ea32541498a9e82af1bc4374815703aa16142a680b10e12140c24684670e0a0fdc229843720ee13120abc46b0d9a067411d81570c5546d68da83568efb03143be520b89a6236a4e8c35713a2274e1d283ad13a548262a886f2a40f12ec2254183830606740de8124a3eb30bc1e38bdca3df0d241be51e986921a328efcc4b075633aa8edc6f31b09472e30786910156472c35b91d588ee00428e5c0ab1692183c348859d0b7e0b2435b91c7002147063078691238127461cf89d10752278431489dea38f45ec60251c18d0a1ada8c0d06322f246025bad14b0d192d7e5af8b74a1eb0f2c5a649d193a20f2c87a4c7f87fe45e25f8cbf1052631fa506ca01141a0f1c51150f9a1f24ab44f551b5a5a2477c57051af823e1a328c0c12906d142060948034969342045a48401090207f40648c06a2f30d341a780349853107c614514b86a6452a8b8c51b0d19193606380c90c99195e32b8ceaa2970d5401a513d8962137287cc3cd07a6280a85fc2fb04b542060559153169130a60998c28a0bb1bcc35b4bed97da4a025bacbef07a62dd25a4c60f0d222d227ecc6ef0d6d27461cf83a913a130a6436836b069a00d2611d14b15d52df6614862918452bd65be8af49693004435b4a6b9692476c535839b19093ede27783550d193e568288035025613ea70bc0ab09213846345837c9963385c7088cb09c2f32141d28af09c230e7c93046c38d862daa6e3c3e307ca3f624f3c39d13cd0d5e1ab8e1f074228826e1cdc307220e9c4ff4dc396ea0e545104d1197c60f4c5b34c9b87562dda5afc3cd07962d7a64bd29f139e0e444e94117822e04643464c9186aa0df25f6c1bf03392d2692c8b48973f0f4c7134b7da40e485c6354af59662276c1d48ae4813f35d406e809f1c5d221e2b6814b0a6521662b18ae28d971a6468841cf910e21620cac6cb14f20a8429a82a7039e184426992250b22162c33f83c1032a14c62488d4d08de42620e7c1cf0a624af415e45318a62073c15083a50a7a2bca32bc53d153d14c62988a9507222a02298c1cf054214c432b853d1929195e1a5853d0cad14c61538531157a2df429e8af496fb14dc88b466f805219ba57acb7d071a2bd2298c34b25760a9c29a834b259a) (q (ReplayFast.packedGroup 6 0x324a585d0b121b62bbe02c813895bf2b7c1d28aee95bf2b7c1d58b0a96df184c192935a96b32dbc61283c717a12d5e5e58c71078e3072549ca9316da0f4c5f34a93879a0f2c5ab4a8b96de0f341e58b58951314643464a7b94f629f454583d3153929ee53d8a89078e2a4a291c52321c5202e4058ec902c63e12405c17910152d7e5af8c849e8f0e4c5e542b385660ad41588f4a85673d1c1598f8ea6f7452c1bf4f7f829614b25b0c17302c63dfa410c2e1016d1326076882109911dd62b78b608ed7132430187750ed611b29bcc36f0f514dde33f8380a1eb014489f4e279be237ac16b4dbb85d236ea332c6651c4d2a0e5658a8304122ee2753c3cd21e939ae5d68c0f078e315a733ce671d4e39aa41ec13325450e7e1cf883c900f18549bb419b811e02440cd8806a6ef10848e151a98c2e46a29bac0f302b120e61d583a510714dce8aa86b6a6e300446c2536f829e0dfa9b6c8f70fe60d6a9b5c0cf019615142a085789cf318546fc4e779cee4dac73982b11cf14dae15982b51da52a3e0608a8e9b6f36dc74e53699dc2180c777536789ee10ba778c68906f923de049809111ed39de73b8ed1056e3bc29b2c613111141d621090751ab949ce93988fca6c71254248841308ce21e29b0c2d726bf03e4057535d8b3e08646ae52478d22491a9adc21d05a54d6690e81a2a6af0e645c353558bc217da9a9c5e10bf909160f3826904894d464ed8b29040a29c24e4c9c9156a080c527534f88fe03ec25684dea69b075c2c649a9935226c23aad1350ea94d2e130828ca20f03cc8835323a6462002191c32305b14d2628e86fea68f10346035345869248b29a1c42109f1456e8ad8034a6831b2486983ef07da478e25f91e297d3070c1e04a97952e31cc1498be8a67f017c03080651d491d661fc846d0eb2105a99ed1552677100400853399c1e14fc99bc05b09f14cd61e9834707714cce3108608a663134c2464c7981260be443e4b6f98f22fa41e98b6ea29b12a48a6532f8c864c44323532d85f20ab2995c4af089d4ca613f83ea917f180c45f531b81ba00ac12c4eab82be05cc0bb8eaaa63307ec152530f8bae096a984c73706154c0e15982dd06154be60d58f76a5cf449422852e3820e137a96bc0c501b2137a7b3c45b1ecd4b4600d92bea59f07140a94ea782d607247338ea69e9f022c0448f4ea20f0b8c8838da682b307a41588158a59b3ccc79683671e614afe018842ca577022c16e82b122113e2e1b88f8aa55f42a42c046fb86ea1bea956c101010541a60e29068a55707d417b8258a5370bcc19e5299a50206f40ce46578236195a491c15302a203144915297896a101c023529184660a64947c34900b20da23dec00d00261ef293ed21d051946e6089815084bf0bec12f44c9893213228d8c13321b5451e345852c9b631a546d84aa38c422a8c70248858c4e221246cc37124ae23641d7513d9ab2186a80cd2730b5d3ffe1288382910b221447c49a9935225c491389149f77414427c49a992e224544d489af1f7624d45a9839912993eee4d483a5135d3ed63c987e29f3b451c31b49a9935217cc4d349a9935217d44d649a98bda26a42ca869f0c4e0fb417f83210caa24843da87b70f661e3c3c8905311f2172c6ef820906e224d45a9894c9ea708945a94e2b9bbe46e447c4c1b81e6127488443bb8e860eea476d1b10c0d23a684c92d691cf03cc6ff40b780be02da470c5d90af5237e04982f701b9235e25083fb086d20c60db8830919704042c1913c917303ac03b4845868e38aa41ac4a903ce1f0a40dc38310691bee1b98ffe8ccb0dcc1b88f9c802b00f400a8c1a804f009c285c8e900d601a41cc838310e1009e013850b11ae4064465450b8a161994036806b00ce143c0b18ee88a1719942b08845103601b40358069004e3d4c43885f50702239c2f685f30d160d0447088df117214cc2ca88d70d4a10d428586fb0f261724730861d0d8a23b27a9c375004f211440d8fef01aa030c036806900ce17d445c84e1004e3ee4752846102da11947da8f671ea63eea013c845103617d406a80c309c222e42f688e10be6009c00b9065086a10bc80c88d6908b49f47b18844a51b1e3c3d188f9263a080414782d2908b0e84422527d872a21c293dc61720ea16fa72dc2f903f6396a938d0db046d238e34f88e29b4f0b8c6d343df83620f7a932c0ab19ad45a630c91689abb18546ae52618226373a11dc6b30475395e72b9259a16600426e9c0331ba531ee17a8c7aa4af0dc4885518b8b8a37948c582468f8717143e18e4ea3d70c9c18b80dc90f721ec8f58bd507560fbc5b852478c2e38828f5d1eb10f616442a28ba6a3d747ac91e86c8a3d72e5c55e8bb509a62f4c261887b17aa35b43e986db0cb20bfc1f891eb16e135b634d8d6ca48b160c362523d8b06421a915c21d2161488e32090d2a42f18743295203869e0da243ec105240521ee364887d10f615bc90b91e916e1485e8f58585210d482e10085ae9aef0eac5b8463b8c7635da8fac21d0e0147ae1d58bd4a3d3434c36483ef07da478e17a8ddc8d831b0447851df85b20b5c18b82aca3b30e941d689d6a397031c0648648a38b035c06c8648a387023c04a8492a36b360c5ca848ca31b052429792070a5946060a48380a2bb0e9493e515ba296466204dc5f10135432e454839d10ad) (ReplayFast.packedGroup 6 0x423e8478f2b009e06f49a4cf851cd9423e8478173050639b292bc0d9018a1382075c0ef01d6492e795804f1cd9428e79b906f1e71423e84790a2a2c3176412d50a39c7e39b2847c0c50105397e0bb8f2a9c7f05cc79581bd1f0936ae25484ab094a3ce47a093491e7531e6287843c92b70afc19c491d85de3cd2433c91d1e6d1d2e89f8e6c8c6712f4023462f81e63c9a303c259005e05422b3cdeb063b09d4796430d82060c72124c283050209f42eb8e6d1e5a092479c830d0a0f20841fec1731e550c3617d86468493175c17d84bd0c8d03ce02780b582be3caa027c0b51e72013c79a40b581fa02d479782831b56007c89f40b581fa02d47a190f3003e422205acf3506e203cc79380b502ce3cfa079c0fd20fa3cb486082631e6a495c8f6873505163ccc1f18da71e7a12bc38d8761037a159c4ad404f8a0e3cbc02790c08173112c1ff8f36816b057c0b18f2b1cda219c07e8f4120fa020c7968263016a1d2c8f6910b05063cba05ac1631cda057c79580fd0106422400f81b527160b841f183dd0d7643cc7a1404f81fa41f4796826324ae47b439a871f0ece1c6c94490a30e2e46b41458f3307c60dc4175804f1e8602d4798809305f202e406c81bb037a492c71f8f2881730be404980fd00ce31e479e818101b902d60278f4301fa41f479682b11b5a0c34185864f016a02e407983dd211e3cf435c87190c86194c7a085c10f6a10fc3d1855307fa181a0a3d03b09bd003e7a18651093e03cc2e082db01b6140c3198f2700c206d40048f2f05ee3cc46f4876f0c5e180c7c74009836a01841bc8009232a45848f6800f04910026004800b028d18ce22286328fab022c0f58f6f1cbe3cb4131826d0faa39b28cbc651232d46be08e91ae84d307a417282690485447e88f8076a71f0b9c79a5389829a3c9a833c5030a1e419a71fce3f1e4d49462948f40a37712749284dab8bb236ac225515780ce03fc06e512188b6117479e85831e7d422e0d582e10ed1421604582e7232941ce13b867b1e6536d62028db4919705e49c448678dfa3cdc2c290851e7235ac07e88cb1e7a114c24d83f700ca422c041801b24ba3c9c027908d05063d0c7998f2f211e03cc6ff83751e6a0e0c21b8867036a455a465c8cb210649a483950859b46147484290958bda153a0e4c0650932023407881c908a611646d28f371e7e3d040428f331bfe42548ca876923da448284ac1a50352069c7938f290a3e046c0a741c981e207240328499011a42347998dff212a46540d481a71e4e46ec7945389a4ba3cfa8ddc1a323754c3e0e2814ea49306ac79a5095a12a42d4796509585fe47b40e4909507d209c41f58a0ea243126404690b51e5a49248908f38a493368c2e085d92491448685a8f2d09321dcc84a876d1e6e114c263509584c60a0c8904da5811a114c79b80851e6637fc3998f2b01e2126c03281ad1a1644546d24dff85b60b7416f82e31e623cbc7a181f505064c3a6d2c4531e6e014404090b504c60a0c8908f2c830309940f382df0936019407980c9097e12e47a08f3b011a060479581ad0ed21dcc6d28453212a3cda6d2c49b098d0606046849b00ca1ccc9c48765231e44548ca8241036e06cc1b78f2703023ca2410c73300ca3ccc0798273007a01dc36e91352282208479782df03ce4df41208f4306de12fc25c8f411e76378c46b81b70366140c7938da51e5120863998f3301e609cc01e80770dca1dc437187370dba44d424b8dff0b824e347a184bf09723d0479d808d11ae140c2878f270cae3ca479a81b110414e36799827301e60b8c78886511be20c3c1588f309bff125c07991f11e7612e46ff8f42a0cf05547934da988e23cea394c1b51e69141e0278f4301fa0bec2eb82831b51013e283804f1e65141e14590c0809f03f484a8f3707ee013c833913f0e523cf2027c0fd212a3cdc283804f1e5a364c79782830105364e1328d930b8a1d9488a8e508f574234799450781fa140c2838f27271a42541fb8f368a0f143c2838f41211a12c479987ab1e794e3607e81bd029e006c833913f1e7a1ca49c5c28b1e654e261fd84a111ae10e48478f430b8a3cbc14190c0a11f140c9c485071e4e06f49c545078a06141c2878f3f1e821614847538b81fa053c32b81531c4a006c794836f05ea0be417d9067227e3ccc79a8f311e5e3cf413180f303d630529c4c50301b212fc7a0850f1e4e053c00d908aa49703f4033831d01ba3c9c0df924aa70f03b403b538585c23cd2890cf2f1d93495c79a47ab8dfa3cdc1fb872921811cce22d84531cda1bf479b47298f563b2473643cfa242441493387208623180c16e808b1b5a0ac439491ad0ea21ccc9298dbb079e0c42802c08b20094e0e1b88f34a70309941368f2d1cda4dfc4a08f3ca6ff4df485a8e6ca6fb03cc176826d26b7116c8a6503b88f63cda7c7d0b31e753e160b18f269e9735ac6b486b69e373ca40d88f349e233ccc764c2e301e6098c22d914d1e5e126c13e8f2d007a01dc372877111cd1eae171865104c603cc14182891e5e3cb42e288351ca2114c8f68f370e6a1bf418983e91e5518ce177849f0892112c28185290b823d0435d81b90c66435c3b087aa9b2717141fb84a9087d159e28185291e8212ac35d81b90acd32166c98532984b3094788845b2075309622984571e352f9e6758bd18a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7e6038f3a87b300c41ec83df21323cea1efc11b0aae3ca21ecc11b1e5200c47a08c0704fd0a5629486328213046c79480230052020c1ec810884ff156c79d41099e86046c79481b102123cbc0318089016a18b436c8d0b0e06465488a8761231e09fc28183df1e72171421f801305290f7e281811b1e5206c401885291e821aec86b8b951e7909fe08d8f29011202d40d881091e5e018c36c8d0b222a00c413f85c5089a3ce213fc1091e5e047408d802f07be3cc471a836f04fd1b6608e811b095612a42528f411e723cec85b929684ff046c79481091e5e047405a802f07be3cc41b8827e8c5b17047a1811b1e5206c40848f2f00c6047c08e80b50062006c0178d6b1ad21a342cd83df1e620f140f583b50c5a1ebc14f82af0c063cec36c900504c608d47969099040a3d0436286bb18391b6608e811b006212ac24f84a91e823cf479c90b70e3918b604480b5235a494c25484a51f1e3ce21efc3c1055909fe0d8806301120a3c1da8e35078a2d6c38d91ed2512465431683de8213046c7948089023e047405a8d6b1ad204241b7868d1e6a06c44188f3900ca09fc12885651e861b6488284a91e620ed443e8d0b00821d5c1f083e307ca3ccc85e8f2a90fb4414798801b004600a404180df01da037489f8f3d095a39b479d90730c06282a13fc11b1e52008c014808304fe0f6606f80ed18f2037213fc02f04b6098c4188f3900ca046c79481091e6a06c41b78089016a2a3c7a1887d1e7a126c685804107b20f8c1f28f331e5637ac13f87331e5a39b401e80b687b306c405a802f0eae0f6479883b1265921f608d8f2902120dbc79a88311e7200bc12d8a8f1e86008c014808310fa12cc79580dd020205cc7364a8f84c601940d88089016a008c014802f010612a468580410e6e2a3c79e8c7901ba36fc0838f2b1e66426c1f28d33055e1d5c1d882a51e6131e679e84ad0962176e2ed8f3a951f0a0c73682811e2120c608d8f290212047408f8d6b1ad21a340a480310bba4a5c0238f3b0976176e2ad8f408a4717743464109823e0474017810904c10b9e13e8f2c821335a46b585d30d1902d605a81091e860ba479882e31e661c841618f4a821302d416d8109005e148c25984bd097e12e479e8f391e823cec2ed826106de1f3c1738f270a1e20c485288d685cf00bc05a82db0bb609846b58d690236047c79a8e5b05cd1f3e22d8da51cd91b661aa811b0781176e2eb80b48a470b6c0178523055a4e3c798452380520b6c011808301ba02d4018801b005e35ac6b492a70a461594323825b06624e1479945658bb61a32291c0310052008c00d92a702460f020fbc4b9180d01f65478d6b1ad2148c7a081f703f22a2479f81f5006600742258f431e620ba404580ed019212d479d8603099a01f473644cd893e017c2328ca30f9e446c65984cd0aca1b62547c033089929ae24f84a9094a3cf479c8f3b012a05fa4c0c2f526220372491c10307f90b9e1738f309173018c0f5808b01da09bc1b88c1501ea3ca48f68de1210a3d040da8f270236232a449c2f119051c9613688b88c6b041c73143d787ae159e0dc8f3487af116c07684a900ca0ba404587690dba0f5c31a85c51e5e37ac796803d0ace01da31ac08b05d212a41eb806501da342c88a91850ece116c04186d318f210f479385030ace3cbc9bc815287af019407691850ece116c0418d6b0b821b4c63c843d04c63c9c281814f02a60d5408f827525b63cb486d9136853b0bcc1408339055e126c25b80bb1e7647c43af8765235a1dbc3928f3105d2180c3d88635053a0f5c79a4725896e3cec8f887670dca116c07682bf1e5a00f444945059e62079414dc2e914d502ee07680830b8202ec736845b0a0a3cbc17982811bd637c4711825b06723cb479884bf096e0794157803d1e863cec174860305361c94370889384ea01da282c5c10b8a3d0c25f82f50c8d05860348f848177020c027828b1e562a3c0e48f3b096e2fec8ab8f2f05ea17147a1408381763d040e28f271c7e39b40278f2b01063ce406c80c502c2422479f801f112502ee71f8e6d272a3cf407680831e72423c79781a501b2031424e907d21123cb400f844b0b8202ec7b787aa81774e5479e80ed01063ce48478f2f01b2023404480bb1e763ca420381c11e4e3cd4004850308910bae3b884c681e3148479340ed81da03c492540b5a7223cba041d08f1e5e02d47938f3505d64e5479e81bd1e5603c40418e6d08b6126c49185c50a0a3d0a491c26f1cb914169ca8f3d016a3c9c0de8f2b01e207047948089034a423c79780631e6a0bac0e28f41010639b422d91bb0c9e036406b85c10d92192a041d08f1e5e018c9ca8f3d016a3c9c0de8f2b01e2126c0e08f290112069479a82eb232a47b48c780c5010642241b7805112463cdc28181bb88a62602041d08f1e5e031483e80831e5a098c88540b5837602d2079c0f31cd906ee9ca8f3d0936423c797804f037606fc7368f291e823cd4076850f0a094e5671f8e6d009e3cac8478f2f1ad635a49cb8f3305be03bc9ca5397818a035c145866b0672416496b53959c7e39b44a08f2d009e3cac8478f2f02be3c9c0e081c5272a3cd47948f4123da02246f09393894e4e4c79c5395a11e3cbc79a837122394e4e25584a31e863cec20390f299070afc641539185d63cd29c5c1fb0559) (ReplayFast.packedGroup 6 0x12ec79d8f41011a3cd435d81b90e064614944875107b636ec1d88d411e6118be0fb8f2f0b8218bc54683391e86036c17885c51e623ce42bd8f370bf6112c6c190d307ea3cec39a8f3d1bae18542494735894a013c73680ed08c2446c3b5462f83ee3cbc18b86051e7a17043178f390b8a02ec7a186c90c8518be2e081f71e5e181479e80831b06143425d862f097a3d0a317cf411e76126404680ed07c2013c736805f0c3a0bb43628f350d7606e4685804107ba08fc47d8a648a1b01b428680dc8c0b1704041862d1e86171479c84af02fe1436016844a83ef170414082f31bd637c40fb8f3d0cd60ce416b86170bf507de2e082811be23cc4041850d1e860bcc71181f71e72013c736845b07ae3d0425b8f3b0c06013c7368deb1e5a0a0413a8a2c8a1b0a041798e23019e01ac33089810c8507de179804f1cda01f40fb4245848a00f488f43dfa1c6096a0e5d2511e4d0726158830e80a300ec794404f8c5e05dc28180511e7a25043168f2d1e86013c79f8521211a4ab40e58f391e660a0c79b8d931e5d013e0278e5e80a3013c795924900a21eaa0bbc0890106053a028c04f00a23ce479580890106053c29081771e7d01460278f2b03923cec04483df1e6e019c0288b490936019407680831ad635a41f4850d08b23cfc85a876d029e3cb4131851b257607ec798450d893601946ff80ed0a1a0034898450d8112126c041850d231e25d421b450d81da1ddc26343df893601946ff804f1e5603b4044808308a60fdc85a814f029a3cb4281836f086e1d948c79115232a0fa4138911d113a20549948f2e8303126c22987dc816b3ce479780b51e5a079c0c08f4326fa393c73691ed009e1cd479583e91b4d02d616f806501da125c064808901064dfc7a184b9097e3cec7a0808d07f61f3c1ef8d0b0ed2465488a86dd231e10dc833836f016a41f473643df8112020c0d681b71e563c9c027811b1cda235c3b28767222a1b943b080b483030b7c17f84b91e7612fc7a087cf011a03b424b81811cda00f441080b7076706b479541f59e8612e479d84bf1e821f3c1fd808d03ca01940768497047a07b40fa8f2d1e620b7415885671a1646546458727231e36b421b84390c0a14342848d5107663cd203ec3df097a01f23a5c5211f0901f6140807d22c10f7e491808307bd011e04184bb008e0bcc49183de808f368c25d8f330e96011c29481648e97368c79f846501da00cc1fa84071e7612643a582631be242fc7988f430ca21daa3a5c3ff1e6e00fc2038f3b1b463cfc23284bb01da01dc26486511e860bec3a5477185be022404186e123da04240b2876186de05323a5c6e50ee212642bd8f37007e1324473864f0c8e3d0a38dc45d08c6428a36cc03d05c603ac8a680771e5e1b7403591e701060b8c6d6914d1e62237c79746358baa191a319c2fb0bae388a316c62d098618cc6df810107fa39b2319cf330cbe12cc04186331e7e1c6c3a580dd01263cc436c86351e5d1d2e033806902ca39b236cc26b1e7e1d2c36c83e91e56013c35c474ba70603d236cc26b05be03ac36c471b81d60b6c17c82fb1e6a3cc4797837107c609ac07a86d9a3da1cd418582b11e5a250435cc1791cd918ce32f84b309c23ccc07585830b123d047959393035a1ae4797806304d618cc2e0864705f23cd479883710f8e421235cc2fb0c6b175c323463381d6020c3ea81731e6239b404982f900ce0372316c65f0966041c31a8e6d0bb713840bc8f3f0b120ff21efc2811c450f161b7866b0502468c79a83e12525046e044808312e903ce0a78f2681130224793811b01e50a562e2938104ff35543de843e83ef12bc79e411f86ea3cba08dc0891f0902d605a8076821309b439280b5800a090204ec52308950226018811b1e5202747a1811f01123ce414a8f4103ee09fa044c109013a3d0c17a8f3305f63cbc1358f3505f23cc45318109013a3d0c17d8f2f00c6046c79482f51e6603ac31980db011202d401891ed0c5a465208fc09d1e86047c08e8d6b1ad222b204ec109078a3ccc17882f31e6a3cc479783df0e2e02742e083711c6902761ef871702120f1479982f31e5e3cd41788f31013a3ce41b887a8813b042406d809c87bf046c7948109078a3ccc79a82f11e620ed41798f2f03d6036c05a8031235a0a7c30183de878b042406d811f023a00c40178d6b1ad2176c79783c51e721ae429180470292097235cc3c51e72176c797810901b600c4127844a878b176c79786d91cda09dc08d8f2902123cd417b8f31076a0f141f180eb02b20b9a1e2c11b1e5204242ed8f2f1e6a0bdc79883b50c6603ac04480b50db239b402f84a90e064a2408e8277078a0bfc1f183db220e280c35c86bb1e7a0fac8358f408db3046c79481090bb63cbc79a82f71e620ed408e83c5018e006c5348f35009e3cac1f380eb05fe0564796827b07d6280a2edc109018e006c2ed826304da1d2a2edc0eb0bb63d04255863300c6046c7948089016a46548c78d0b222a020c36c8f390b8a393c3dd801306de10fc28181528db3042406d811f023a00c46b58d690ba102e653080b70b8200fc05c45db80621b6424f84a91e7a176c79c46d981d63cd4319811b1e52022408480db0062225c79c85c521e118ce08d8f1a8bb714a438e43d984de39b2084cf3502363ca408483d9097e12e42ed462d8942)) (q (ReplayFast.packedGroup 6 0x13c736805f230a00846a9873101060ff4076c2e323ba0f84189861f08d90146250808d008e3cf400a80eb009e39b43168f4305c6159c36980b70b8200f46f38f2c808f005417f804f1cda011c79c80510b82175c7a18f1105c6194405d827701d303ac0278e6d01e200dc003803f007a1e8479b8f2d0eca16ec0f68737046a0abc18740bb8ca2126c0278e6d08b603ac54c4051808e3ce400a82ff009e39b40418de71e5a00f413980f10dc61cdc9c6805104b607d47114051808e3ce400a82ff1bce3cb40278e6d04e600f407886e30e6e4e347a180eb0492193c03e80511e6101f616e81c880a301ac00a82ff009e39b4041850711bd011e00a80eb009e39b404480830bb2391c0238f2d1e8200f4139849d00a23d0c328829701d101462ec8083097a143200ac04f1cda3ccc02880bb1e7a005479782f30bb201f200ac04f1cda09bc05d8f3d1e660144036804f1cda020c00a8f2d01da3cc408d81111e76025406e82f51e863cd424f88b88223005479680ed1e6202ec79e804f1cda1264088411b81763cf40278e6d092e044645c8f3481db044405d8f3d1e660144036804f1cda020c616811b1ba212d43278f371e7600fc23084c8802b02ec79e8f3300a201b400a804f1cda020c076411181763cf4799805100da00540278e6d0106098c14382811e5a3cbc076c0ed0dba45041348e511e623d0c25e8c2c81db013c736803d0112020c9c3846501d3058c1d88f3e81773ccc028804f1cda19ac25785da80a300540278e6d1ad635a479c80bb01da18b43358f4301d2044479784df09c205840ab814700a20ce4131820d04160ff2028c4a9009e39b41788f3100a211f42428f3b1e6e180c22b846d1ae610e2028c2f11e623cd41f0804f1cda02240418d691c4206241378050828f0fec1fb81471e75058682c84de822303b43168f430176020c035828105e64c6c5fd8c2d1b32024404a8f311e523cec3018899076a3cd2074c0ed0cd603a47978281253503a6076866b01763ce40278e6d01d23cec0b08f3708ae3ce405d80ed0cd603a479d81611e6e0fdc3168f43022208320b0c47b09bd03a679c80ed0c5a3d0c254866b017600540278e6d07f605840748f2b041610e43af820d235a098c19e833705e20abc79881eb0535083625487c3106a07ac79688931e61082e0278e6d08ba13842c48f3e82c30234076862d1e860bb479c84a90cd602ec00a804f1cda022404181111cba11742708f3f224216247a08f2b035a1eec13f836f20cd03b605d8f39002a020c79e80ed1e7605847988093185a2fec79780691e4e013c736872927221ec20b0c0ed1e763ce40278e6d1e7a116c05d808302c23cbc140863317f622fc7a14161802a013c73691f10eca4454137900081db3cf405d8083012a2fec7978f39009e39b40768f4305ea058406e411b85e2256a076c04f1cda0bb4137804f1cda03b49ad4111809e0f6205dc0151e7202ec06d804f1cda35ac088811b0672199c6c2827504de3cb4797823303ef178c6f5411b809e39b47a582cb0639044600a8f390176013c7368d6b1ad2044479e811b151a12e479d91f10ece1b94078803d143a3cb208dc4971e72013c736801502223cf4076845b0dae22d46b58d691e86393c797811b1e7612dc7a083d71e62390c35b411b892e3ce400a804f1cda044479e845b01da22d436b8f431c9e3cbc6b58d6908ce1304566829c8223005405d849701b60354067804f1cda020c6b5862d0cd611d42568f4306723d0479d8111007e00f479b8f2d0b760b2c444860082230abc33581111e5e046c79688931e62180c3ce411b9ca2427408d411187f6044421f875f0ec646b494481f70e9a4aac28241f78ace24741e241118a1e044208dc2af1ad639440f38717041a46b42d38601053622241618f308177036c06a80cf009e39b40418263050e0a047968f2f007a02ec7a18e510e3e45043b386dd01e23cf423a84ad1e823cec3d38de50223046c79340f188b64e1a05dc04f1cda00f404480830c5a12fc79e8f4101da34ec22d906706de091200ac04f1cda07dc79780f104c60a1c796803d094a3ce42e285c70b8613347a1862d0cc231ec79e82af01da116c05d93871e821b7436f91350e1e082c1af857b09723cec04683fb11ae0054284850f0cee156c088457b8b8a3d0c17a85c10c8d12962e084a51e7a19ac2578dd720de4cac2708d830926384c82f44a5809e39b407882871e5a00f413181f71e5e17042528497097612d425e8f411e763d0c17683f91e6e0ffc226857b08ca1d2c79f457b811a03b40278e6d0ace02da1fcc46109920fe49c3861f0dba1d4c23644a5809e39b407882871e5a00f40fb8f2f04c617042bd8f3708c21292266c1f71e5e03c418d86051e7a013c73682871e5a00f4131845b094b4e1c36e91411d910ec672a8f2681e307dc79785c1076205a47a185c51e72360c0788f3d0cd6375c8378cd7066d03c61d88d6b1ad203c417890ac852f119454c938681e303b41d881691e8607dc79785c51e7217046c18f3b094a0234176804f1cda3cc40f5860307b63cdc1ff857b089a481c14b8f41055e0a6c26687271e7e38f407843db8c06129401f846107f21d643b585a711550ec60fb8f2f0b8218bc32786610cd60c7c1948f431e7a0bb42e28f3901da020c53583e1009e39b402f850d1b06) (q (ReplayFast.packedGroup 6 0x116c000400b9e6605dc281800501be013c736805f01123cd4170827700163ce400686dd119605cc7a08f2b094e159c6df87330003223400080f0801b002c79c8f33010602240a68f3505c20dec0bb85031ad635a400685c10ba6002434685251e8100363a4804f1cda020c044814d04ee3cd41f182e106de001406f80c700be35a46f38f2d00fe3cfc92e8f41094e159c95d8de307ba3cc479d86bb079e3d0a005c083011205341bd8177000a03246b58d690a4e102404e4009894e44d400280df009e39b402f843d087e116c0068dbf07661da2002c0890106010479c800b000a12ec7a081b71e4e003c0a74005801600143948f26800b003c0048f3d00ee010479c806d002a00f479782df009e39b41368089010605541b780210dba450407a8241048e3cc400285c101264a5c41580dd1e763cdc17c83f91e85008600780091e7a010479c804f1cda005401e8f2f04da0084433400f9e6a002c0208f39036a06e40e5400b80123cf403b8015007a3cbc16f804f1cda09b4075800f1e6e00fc2308021016e1b74005914127060902007c0411e720ffc0468f310126002479e80411e7201b400a80830172112c06e84491e6a0be400740b99e6a005401e8f2f05be03ac0278e6d00be010479c84b51e7612ec7a08de30e62002479e84bd1e861944705408d80123cf403b80411e72005401e8f2f05be013c736826d01d6017c04581eb200a37a48ca85c10e4e1dbc37080211e6e0ffc6c18b5d1e763d0c3018651220e0a7c31883cb1e69008601f8461270d002631680411e7202ec0048f3b011a008405e8f348043005401e8f2f05be03ac0048f3b011a013c736805f00ee46140108f431aa61cc40208f39095e09b405c80830b82112c995871b07ea3cfc2908f2702ba03b479540bd80ee005401e8f2f05be013c736826d01d6022404187bb06de0de49c440bb9e6a12bc04181b5037206ac7938f411e56240c29487190b0e1b1c2bf400980823ce46c185c11e6a010479c86ff00ee0054075803d1e5e0b7c28180091e4e148405acf3f00ff013c35c4077809e39b403b816500ee3c9c24b80411e7201b40278e6d010636ac7a180b51e8212742518f3d1e76459c6c1815d0c7201fc79540b59b563d0c0208f390a3a01f62ea8dda80ef010479c80890106053c29493931e8101060448083008202f403b40418112020c020836f2712010401e811e808301f40208f3d009e39b400a80eb007a3cbc16f826d00a218b47a18e5d08ae3cdc05a918b1b5102d604480830a06050c079407d8112020c03bc04712ea01da028c5c500a101de03e84a1094e3cec03b8f4080fb010479e8015007a3cbc16f80eb052a014203bc0411e7a12c40278e6d00ee115c890903b09b901de0208f3d002a00f479782df009e39b413680eb229a01463168f42808f013c9a440418866005401e8f2f05be013c736826d01d6020c9be80b508b6126c7a180411e62024c17c80dd00d23c9c39487e700be465405b888d23da00140a2824080833cd401e8f2f03d6022c24d804f1cda116c00a82df04da03ac02f8089010601048ca888d23da140c120837901e5010624d804f1cda116c00a803d1e5e0b7c1368089010606d4793804104821c7c8a086dd0e4a001c0a7850317c1010601e83711e5d00f600a804f1cda010416d82fb1e86011c79e807d1e7200f42e0827700a100f60278e6d002a03ac02082db05f63d0c17b8f311e6a011c79e807d1e72116c01e8f2d05fe3c440a38f37007e09dc02780771cd901f60238f3d00823cd417b8f3105f63d0c16d80db002a03ac0278e6d11c2176479b8d83007e118479d811b07b501de07886e307c61cdc6d3405185fe013c7368f110ca202ec074403d8116017c01e8273056207a403b86dd0dc6479c39b8dad247e01f418583c90c461da2023c04105ee3cc479a82fb1e8600540278e6d1ad635a40238f390bb21d3c5ca8d8308163cec301805104fa44bc976837b1f09014679880eb009e39b4796827307c60d9a023c1111b52010479a82f71e620bec7a1801501d60bfc301804704c609f41f192cc808f010417b8f3105f63d0c301811100a212a479a80db002a03ac17f804f1cda017c02381471e5a4b3418886d907ce193c1058f2a828f07b402e85bb24e244ba08dc0eb009e39b4131827d00ee3cb437183e305624c22088c04f1cda3cdc22b803f00820bec7a184a905ee3cc404582db002a05cc795827701d6013c73680b70ace3d04869906a80a3010417d8f4309520bdc79a82db019a01ac00a80eb009e39b42e0824f04ae094c0288f3b08e23cdc01f83f708ae011c6a340519e8612a4798808b05fe013c7368603008e27ec51684571e6e014479682d10562272a028c0eb009e39b402f80891ad635a402e85bb1b6a08dc11a834b055e282c1f183d12211011e02782771cd901060358015009e39b404180471e7a459c79d80511e7209dc0204051808e3cf40358083095e037401685d9172901060238f3d00d6005404180411e8212c446f80dd1e6218b47a1860300a218b47a184b1002a013c73684e122421b64173881680a33cc4075864f0fb63cb413e88228083011c79e8015009e39b4028845d0c5a3cfc7a1856705c60fec250808d01d6013c736805f0112020c8ca8d0b231e0104088843f20ce0dbc79a83e32525044617180eb011a) (ReplayFast.packedGroup 6 0x1b22293c10709c10ade9548ca485670adc159450f8d1613a427592191ae114360188c068a1312447b5848c8a0f02ac30c91f28a0b4d0c3438d5c89bb3a9c5ff44cd8ada3dfa264c08f05a104960a48124894b0eac25244b5819a4dea253c9b5094312844bc83d3128512961ce8ada89470e7459840e381c60262250c3cb078e255a072c0e50f8111ce239893d075624aa239c3a5073a25da238c47308e1127624e8a1f07422bb224ec3a7073a278a23fc281220a0b4223ad2d109fd11ce1d3839d13b911c657383a1143111b622c8465874a464a22fca9316ad03f607e807688b331bc1ce8b36887f19fc342868b271510f62b98dc0824304840c7443b8d3a1a5c5db443981ca4c0a21bc6b3192906562d381948543169c15041bb893606ea219c6112661102e25c904e879f1aac1e741438332050a1fec0871e9d0fee27393388383070488743f9806245521eec02d1ba50c66309831887b7127c62143d98c1e487a1ebc01b0fb10f4641c90ca879f1a5c36543c98efe33821e2c59d19a10ee61a985a2876718448be43b181ee353a1bdc05921b10de60dc86bb1c1901de03b8c2508ba116422a8f0e80ef01dc1bc846308be3c521bcd03708ca3c2a03bc07720710d9e2a2858a86c704c409590f686271ac407543118c264382185c30f054d07fe12a81fe80eb2cb41898b4300ea48f4188859106260c2c5a1431180ea1614188435f8a8a13ea188c31106270c4c931432b9cb20d448de4313909a24e217bc59b1ab901d617b807516821b245a283130a6a0cac5a188f10fa61b6c32c82ff06be2bac8d5893886bf0cac1d58b4286570c2c189431d8ac61bd2189c31315d64d3449c431387560c468438b4285ef130c58b858b0b1e15145a182f712710c3e30c8e2080eb2c2403a830f168501d603a84d306222bac8898938862317d41d389e0861f498c49c807503ae48d458442f783ae498a173c69312b9042627480bb264d01d603a84d3161101d657e81090a6a01d45a1853716460c3c58b410985ee01d45a182e70f9a1e3c18885f10bd62cd459d8595161216a42099331162e12dc084431193c201d41d68b42861f0bdc349856909ce13e499e86b682130bdc427885102122c8c18785350622108429a831100ea2d0c17387cb0ef6161434d82f70ac2082c0748491243a139428981411ccd0c4617b8495243a0bdc246934709fe119c03a8b4305ce1f343c186930ac2301c272855f006602ec9128e8f23f22b64155895d168a1b541da86c0861f164417b81bf0d264aba084c4e71c1e14fc99c853109f216440cc841b229e42bc08490f30a5d01d670980750617151458b407595fa17a459d8b23086a368458484d30b2217d44f0853900ea430478b42f78c222c22173c8f1168a15ac8a28b2280ef01dc82142e18c2e0c8490a42df8df20efa15bc2b71a7218a469f42b78c42189c69b42b39a7a351430f8d42853f16548d28fb51cc10a76649853919b5082e27b820a8537016c9b341f583ea0acc7a44297a5aa163214ac52f0226311a13fc34506c509ce8438a9f0a8a2a8202fc6b306a2017c72c426d83be399a0eac34903a909a6104878f0e7619cc2d542538a3e195a124c65d0d6d091e28f92ce848b02ec2d290c5003a04da121c5d704bd09062b7863f0d8903a625b80e8841b01b463f420b80b6478421741f5812e0acc7c682b71f3d07a61d3839516c500e601c8043008a3b520e5c4090891072600e802f027106de0639238835b04bc09490f68357016c4ac41898c424c720bbcfcb1ea20ad47e74175878e0f4c61f417180b201540d0416585264b020aec1192305055630487470771051e6b7822b0079050e07b811f80a602ba08dc6af1a59044601982aa8213134c29f85910b1619b40df832a820b00bc00d823481bf04bc06f40f5884613fa079d28f16a503c61a490b106fe08a40a4803481db186416c40eb8d2a0d245a990db07da0fbc1be80591bdd03a62008c0681bf08a46c840bd8ae21b2205dc031003e04da05cc0b91ed205b475440b982b6058c74940b786a23d6205ac0b51f0e058c76540b582e6057c756409d8d160dfa046c6911021022621a85cc8107035c12d407f9e423c8c35d8f0480ef30942308f1680bf1a3c843837d06fe0fb433d91710cad014614083ec809f184c30c84de808f3aac405404189ce4d0a01fc34f0252365a01ec6170b7d00861499334802b104c9054013845204d41b5400f806a4144993400d8c320a9a005c6191c2d00266c6816702f205c2003c48122a5001623f88db003e11ca000c047000a013c736892302ee000479c85211e7e013c736800908ca001c79e400982ee000479c85291e8214840278e6d1e66002c797800501be1dc43bb80071e7a1274263400782ee000479c85211e7e013c7368005020a05d479540019e66002c79782df009e39b413681770a06000436e91352282001c00480510486004c21d400982ee140c00086dd226a001c799800b1e5e0b7c0278e6d04da450404480831e7a126c21b80130ec20902003c0010dba3ccc0058f2f05be05dc281804f1cda116c22e8f3d1e7e014428f80091e8100060448083029a3ccc0058f2f02ee140c1b780011e82147c05a400185be013c736826d000a129c00081ad1e5636fc39980f10212001c5f0871e8003001406f804f1cda017c13f80511e7a)))) (q (q (ReplayFast.packedGroup 6 0x15c423584fb09fe16140d1819d0916015c95f90e88f9f04cc27f883d264e108c3b883688f8f07241b5462d87322e0200bc0170c5918be00b862e8787005c1e14623802e188a1bdc01706f5143e00b850e8a53005c29444b5802e12d21b1c01706c5051e00b814681e3005c078415d802e05723e1c0171af51ef600b90f68f77005c93a41ad802e06b23d8c0171b69003e00b800e8f5f005c5ba47ab802e35ba3d4c0171f751e9e00b91ea8c77005c31d47a1802e478a3cec01716911e5600b8e088f07005c80741d5802e07523bfc0171f291dc600b91788edf005c61445ad802e16b23b5c0172295027e00b809e8ecf005c90c4765802e47da1eec01707b91d8e00b8ddc8ec3005c6ba475f802e43223acc01720c519f600b867c81bb005c06e4035802e00d23aac01720a10e26507838915b91d4e3d1879885433fe4150475186960dfa3a7c39d15ed1d2e1c889ec8e932fa436447479cb2195c1bf4195861e065239ac6ff0bc11ca630c90a88e4f0eac4b5471f874a0e64561471b8d621cc238ac715002e22cc9a0471598661c5438bc39d15e51c5661986b1190e38c44be839116f60d2486d8b53025e0df413e82988dbf1ac436ec68f20b10ae615c8e048db3186405582d68da70eb45074301a276081418082b985721e5235fc017268119ee017930c8ce3005c8f4455f802e1afa288d0110345142e30a8494872f106c27c4335802e04bc8404161805e0a8c80840d582060bc419e40d181a20cd461e40d187560e445c4406794b20e944ee4027820e2fea012c113029d008e8d7814e802f005c33d8067004a009c011836d210e151442689b88047009c0338023002e421c2a2813d1076009c03385450cf6075c3fb402580ce009406880271c2621bc1ca850b1031034603390871ec61b7c1cb40c383ba0fba012c02500ce1b7c84340258186009445840c38a06386c033402580ce009438f871a804b0e5c03386710a161a3c7f780d50186005c0128511046a058406887150cf6008c00b81d70272056c36c451180ce3fbc2dc88888a17489c33d4397804e1fdc033867b1fde005c44481d7235636f442582cc839f115c80540d38b321442068c67b07e60a1c069406d82be3aba035c55f1f163e42033c0670a16213433d4069859a068a033c06900ce008c00b81cf00d60e5c0368139008e14fc013406d839e008c00b806b072e04e427380d1018601b40348c8503b90e5e061806900ce0da4004883b00de1c9a035c6dd074a01ac03483991035073e0e7873500d201ac33d872907060e5c1978716839f005c01186d3026e20ec03480670012030c03786c90e6a01a4035801700461b4c09b838300ce002429a81cf0e520bfc39dc6370e6f0e9403a47358da61b7642a806b00d20e0c93f46d38e520e5c369828706d91b4e035806907061b4a070c2ed01c11b4e36983990fdd1b4e011801702723fbc036806b00d2237444181451182009c29c8d850e6a1b741b88f9b0da63e5a36ec73500d21b743698fae8e6b01ac03480671eb63a6a1fbc3f710690e5e1cb882700d601a41cc8383101d1c56036806900ce419465c87151f711ca61f6867a8ce719cc1b4472583ba0fca36cc06d00ce21947b98f7108ae3a4a1cbc2631fde005c01283970db2349c35b85b90e4a18021cbc2631fde0e5c3eb8d84872f0e5c1318fef10aa0e2444187d70e510e5e035806907060e5a381c70306d51cce09987031ae11cbe09986731ae11c967f78017004a1cbc35c823481a719ec7f780d30186005c0128d8507e60b2c39283388e4f01b4034904a872f0e5c393472f802e009439782308e6318446c247298e521ada397cfef002e00946938f1c8e5301ac03493768e4f0eb444146d98db209bc73447259bda08d238fcfef24d51c6e7f785f5002e00949b282348e330a4c3c54717873221fa369c06908ae116c0b686d309ee3a1c7b4471588c23a92369c06d00d2019c369858919711c3e30f8d9e8e071a2c27f46e58c2e4382371c1330a0103b605580ec8dc3185c444467b80d601a41c186e10cf60eac1c888828dc3399437046dd80da01ac03486dc8dc3421c37088710a8a21aa370c3910cf51b7e2a280268dbb1bec7d446d980ce39a413386d784d63b4a369c06900ce1b2e5b08ea30d83057c76046b98c263612357c54f008d19ee0358069070619ec1cc885e8cf7229c01390870a8a228233bc61f0ca516a62ca85a887870f0c9a046738d1613ea32ec27d26a9196612386c88c73367432a441793924d4215cc72f057109ee13d920e8303011422983f703021d5420b46339f7e0ba47d0463182be3f6a317c52f1f7a1a0c345862286130c041848abe88771a6c21d462da0a213fa304c3f70c11188e976915a8c13019425491908c0b0d241bf43e987ca0fa47d245db881a36c22e6c6b5249a0b522e3d0d30b01127e24d849f093241022e1c6212069168e53389cd060a28820dfc591037e162a13fcb3104fe30622c3c1a9036b0eac1d28aec835f136433641a999020e745a341a7834e06bc0d481b51f89069e2c381a703623df22c3d2f91ee915fe2c184da8af7058c0ad8e8c8adf3d940b68ea08ad708741b645679a26348a253c71506f906ee0dd8d49184d0386070914c8943129c25089688ac32ccc2b18b1e8abf0dd43f54537893e465a199c1bd07de0cca294d0d323c6) (q (ReplayFast.packedGroup 6 0x2af44ba49cb939a00c422289ca939311144e44a8b89ce1a54501883d026613fc4e686b108364bfa501cabd0aad03d61a6875101ea1dc22abc3ab12e112ae1c984aa877b1a7435687cb0ef61f343d18745249e2a2c5018df3068f0d1c149855707792a2e60484e5028a4bec3644a6b87262f8a534caa919ce0a4c605481b8d3a1ab43e986db0f9a1e8c5d7859722de188431b933307a6206a440c6211101299e1cc8bb894c71a2c2758a6189d2157a516c4e90ea128ae1d58c72923b33ec6818aad004230323e1c1330e6613fc117891c8c83090436286410f850cfe164833e945305448dc84eb09f528863b8855e895712ac62b4a1d8a76337a50cca8b16b1282e1c98c6294072e8c6778aab209a313249cc6991271278634392c50f551fde28081fd0fed27761cc8aba939f2fc454e49cd936a088c1098980939713b462349c98d160d3c62349b5a1620db4097877093031dc419a836892eb312c1c98ba092d70e644b4c3ab128512ae4b48a9486f312ac1bc496997c60084628495b8696235c3804945a1620da40828aee8f8f0d343e349398d361a745d9489991320b4a491c6910c1e42a404d40f781ee0b5248ec21b0ea9243e1cc83ab16e51df63be858e920743b447dc41f069a1d42473c6b916de44cc00848e18ada0a5a407c693101d237e08a83c091bb0eac7fa48cb8732232a46dc7710ea20da246bcd5f077d232e1d289ce91871aac06848c181ae337245fcf4718e122ee0f6825a91730eac62748b581920cea453cdf1114d22ce08b813890a3107c42848b18d221854854421589d60852113c321235508561138215006922b62ce859f0ea122ae06b80c506712276344837f0226053c06b889c914f096c17982d290a3166c213885091430e9445044cd89ce14fc26648a187562b8244fc14906fd22762cf825b1de1226690d82d4912f0eb448648938eb216740ea488d8d224172441cdeb07d9135e26b84d101b921fe862811690fb1acc398471f875a1c7a438c033003e08d232bc657070521be1d28b3e87bf02741ef486b89ce14ca433c34916a64a441be4865839a0fba42fc7550d19215606292fc80cf1aac1d6806690a31a4c3aa87ae87bb007c1ee4751826a1d423a3c3510e8d213e34385dd0a65212e99b84fa908b0fec29f842d171d20ee08591ce90730a641be462f961607240a4862e8ea304b401a471f875628620aecd8f069642c410982230d2a1acc0ae871f0f7606b409688228e3f0574346462d8e3e4d5c1808701040218b43a888390b2e38143c687871ac60a3c999483987322e1241ac4ed0f7520c60ec882b865a0fca413c7cd0f464bcc0c44823869642c411183c11b1e208608a813890374dd4329475184921d423f7c50f09f50a5e27382968fab14fc5c742979c1e14fc14b475187322e2a393c5631939174609985d089bb02ac0cf430189ba0c044c1460d852645b2180c4dd1712183418084dd17fa32a45c48249196e0f4c4618133072a27441b683691462104c100805d04260d3c2b585af001e1e3496e8743108913761cc84dd12891c56149818889bb0e6426e45d18faa13ea26ec0d1109a2dfa1e3c637056206221c4c32124fa474a180cc9907322dea0bac30116c60c040ba8bde860313741e38ea71715092638a82490e4e0c020fdc1fb05550c06124871506020e243648e190ba2439494145d186a22fa2129c6c9210e1d44129912686cf10242e8430184920d9c40d882710461fbc180439b90422b741d08a0e860317a461a839b060228a21cdc3a714090e26411882b07360e2441587ce86032a846508301194520ae38a881b104620c441581e9121d20c638a90e5049120ae09986c9250a2fb2413ca2b10470d9c2fa824890430e741d389d487372d8c561839b13d915e62bc86c890371c5470c82488c1b0e2c58042498c1a0d9c86987150d261ac412483ec8feb1ac418847ef8d621c5418883668c1b1c541b386930c1a1ac44ae8c8c8c1b1c541b3869307561ac44ae8c308aaf155c306463d8c7a434a393d0870fde1b221b3c72706ce1fd435f481987320eb44f64817872a2e2240ad32f21a520463c6878726391c9e393836712d5203e27387ba8e4f1c9c84383670756260a393c7150e4e15141b3897e8047008c1c1472786ce1c9c4c1455589ca1554289480b819203640ed47f789f613ac288439f871627b21b3c39f210e1b241b3839f0e2a1fbe9b586be8ae70e841ca8ac2873f0d9c1f78367039a074c426839f0d9215cc45d80dd244617da1cfc367109a0e7a2b8c0bd21d1144628881a0873f1b2495990d286cf1c541b3839f0ae243943f787f716c64af41c58adc8fef0d448b192828fdf15c43a78367257a1c523f5c33d05a115c62b8839f86ce1c5495e92d286cf0d9c1cf8c3486cf0e741b3839f15ed1f76149861f258247446cf47cf873a0e44561439f873e15c670c871486cf0e7c38a86930d6204cc8d886b706ce1b245f690dd0f9e30c41c88b7e86cf04cc2a2835f0e5e1404274805d085a1214245836721ba06821cfc7150ae2227c461883d073d15c6969871502661f742b8836917da1f9e0e18db88fbb4b4c2b887150266274486d836906da0174345820d09f61f5c299854e8fb7195c94c47d980ba30aa3ebcd6525311f56099846a8ae315c496946fd8dfa4d622b8c7150d261ac409986b70d92) (ReplayFast.packedGroup 6 0x453c05684d50b21247617d90d2921f012c04282d88863165c3c787bf1c0a0d0421841478ff608ac0a38d971eaa109c3b848e78c2a216a470c0f506d10af684c848e81fb03f415e48d995260da22abc9d30aad005600a8d5a857b0eac1cc82bd075a27aa462c7712161230e2cd8dd89183111445fc551188d035607680d50db122b616b91e505b120861a587011b1e0f04117882090ff107c3b8487b826204ac3d54877a556358a42fce8f0f3a002a2abcd5b02661f644e842bd873225a41cc8557057a217c6e58aba90bf0e641d58b6a904f21fc09c481b95621c3c67c47f3952a314c627816517c51f0e1d28a6c8f072f8c1498a948df3189c5eb45578756155a0c1c613064a060a2abd1cd0d56034415e839912d6155c49c86ad0fa61e4c3e6878f0d261aac2878133049e13fc27d8413155e153c37e86f90f0623f45d887c3086a1bb41738b928f071f4c3c98bb5178e10d43c186ed12ba2e5a37ccbc511fa2f32127c225049d060e16982d90df249f208ec15102a604740c147f19aba201c45690748fcf184c10e832505b2438400888e7237d051e4368147007a1a2400947c397922f145e380d317611e0e5e68bd310f62ed42ca919d17ad03d634580f48edf1aac180424f849e20f43e14749899a23823a2c4d32221143e41e850e8c6b13a499345df8d6a0b642ef82d6897b12f431a453786922c2a171c2e30a6d03be077908a8e5b099c46c41478ff6051a069c6a501a518b63c189b48aaf008415e455580b626e20bed1b924060542057c56b026a47d4190817d015d0c8e29e8c32849f20f43b74159849e0c54146402180420874380815881471864051832282b300846c0821d0bce1aac2f5862d02b215ac19084ab02fa08742b5832109561fcc2f380af085226e48d585510aa912ae029804d08fe0a32057c3210ad608746ad8135095611fc89c80ae82b300840ac85570d39072e34481cb0ee11a7630c821d0ad648ac1a6863f137202a42d7c2d90b5e0b5a31fc6d901da16be18a82ac82fb08740be91050955155e01081590c3248ac34290e08aab48ac344868b0ad608744e6812f0aaa12aa0acc159004236044ee45558bd611fc2ec828308224d3c03b41598042360410e8d5b02b112ae915821d051a487484487f1018e10fa22fc6890d160f1e20883bda3661782183c6b1060d0e4e34a80132609057631f86708043179c01041598732251a07ec53d118500862f58020802b00544e84021a68a056407e88770042057450e86ad0f9a1d144878347104621341c9415d8042056407e88770d560ef49b6815d0c5a14f435687cd0e8a0d1a1c9c2a7133d0d1e48e8ba880430e4c1de936d02b203f443b83c70d5a1f343a28347026600821a3ca6306d20db4342834f1b0a0d1c3b3402192ca26ec4a98925004226fa1e3c6ab0a7a0c021dec159121d062e0c583c0868f4c9c30d43078f7a217a182c8f70696363c096880e82b34d140ac41cb888a17820acc3470d5618b40e5830502b20d2c29e83bd078e2134858836910460f044608306878f10ec35683990f9a1cb41e38b7120922a1a1e3c7d30db618844138b6d1b3e2a121dec3c707270d2c8588369078223040998307825a062a0acc6ab0c5a098c29e8307078e0ef429e81591aee14f40ac8df2860f14f4131830707260ef64268f9d073225421c9c1591aee10ec4e586ad0f961dec3e687450726484c62e88c50aa90c1e21d853d07322f5c5e59273082627444ab4305868e1aac0e592a90a9e0c14153882303961aac1a392a90a9e0c141a588f708761ab43e6878f14c642c41b484f90402084c20987510b5e106c665430588761ab43e687a3060a0f1c1cc8ba7174618dc0c48baf05622a02182c263060a0c1c1f0936d14c613ec09983bc860f05646bb839318cd0c16182936d14c613e442584fb025a335420d8a20860b10ec45f917f175e0804397855682b323c43e687a30d2e45bc310863708be29ec98e8307175e0c141498158868f1d24355862d0396206c3f38346878f0e645d643478a7a12ac1a388f1109a1f343c787a3073225445408ba3078e38121a3cbad0d3a1ab43e687450f4633cc67f8c0f068e2ac2255cabb12ea12ac47849cb87262faa4bacc9b0d3a1ab4255c7cd0e8a12aa40dcdcb0a7e139c70783fb09f204b414a8445088e206c99e89750182032c41b81db2112011a4bac695041a1eea40dd36d041a157a3a4c6ab0e92154440d897526da272a4bac81b054e1d243558be71415206e4cb87498e921f9e47b815c8e93139c3a4883d026627444e68369264e11149728d650fce14ca3a4c1cb0d5618b429e82630aae0f841dec9ab12c2299c4d888f110361f3448d87a30e2903a685980e90a65072e9a280fc83574ac44e640fd951e25d41de8a9904820d2c66488f70e92037435886950396092435590a90c3616b407e839912d204cc3b080a1034503f62a681ab01fa164254cc2a70aad2a4e345932701e9190641e89cd083627421dec975049214f432083bd157519064ba8a930d2a0e644b4883d0266143c2e890a909fe186c2458485034616143204a9384921aac29e854f1526282a535c3051501282e5d08aa90d3a1ab43e687450f46282c673834714d52a4e2ab87ef907a04cc3f7497592ea2a3e9b686be95171d443b3836c83570d2c34a89590356088c6c849759516))) (q (ReplayFast.packedGroup 6 0x21a60638868891300043d085b90d561222434c0d703b9208e30a841d11791f1e37985b91b091e8635585f7004218023bbc10b1bf51dce25785268ed33f040b18f228e73429c4e5844900ed171e3d0833901b6171a2fcc10303ba035c19c40018002268224fc36d1372265402d88e715b20fb2244c54d05d70f248ed42778d2a2a3a01bc54d07921bca000c001154200041758b530e0200dc2fd85f909121afc321426f84ee09d41378fec8913169c1f090b1069a2d4c000825d210e1a14345836d0e021a541ae83ef07da2fe49308103132a15244dc833903f63de42c4801f00b6036c2268c0709121ce456d80710df61cb41338a2508a63bfa244c727144a12240b19017093e271415a8f4c8e7f16241f947399dae3b7c7398ecf1db63b542e281808c4b3b6476f86031da1073e76b8edb08a63b5201bc2eb210e0f84858834d06da1c045a980010a9205f44dc805b00a600dc2eb85d5265a0fbc1f6806f0b12161461c82f5236625f424781cf0e720fdc133862513dd0fde1fb8eec839f073c51a403787c20db44dc805300b600dc00f8b5302fa421c2a490b1069a1a24380800106ba0fbc1f681030b12161461c874d1a9617848ba86ff01b6125c21f8339055e1cfc247807115b62c0c03180e7146a1f0413382ed1dbd1cfe1b689b900b6014c2478b5321620d341f6874d0e4e28d239cceb31db2156c76e4735891e2612393c27504de3fcc7f586031fe1131e3938ca6893f058c7c942eb85d60fb2244c46102c632e2175c2eb210e000424482f507de01bc08191b3151a1bbc1658d84891342ac84385490bca0fbc0818589091236141658339128a186c179868906ca1f6439a848e89131a04342801114421bfc30291230bc110e64348e0487ef3b9c2298ee885d7000434a85fb045616e41f690ab07de040c19c80d701b6077484385890d6e0a466a68010839f09bc0bbc17708c2116c8044177839e4032071ce7d1d02114c73f40e1a2362a12038d3691dd500ee77782ef1dc9000e7768eb700763bda000c00105120db402689b8800317b42f980710492190c131869500024cac4c6882301c605cc0b1800301d605f491390870f8e152435b827307da0aac2c4861b09120a0407040e387c200044c688230bda17cc03882490c86098c34a835d244e42c48438b5306da1f1c342834f0a92160c35b817d13720fb415585890c3611f424480370502063c07140018bda17cc03882490c86098c0008003131a208c075817302c64db40be9227210e0db43e3854904e626e41f682ab1062007c01b805306360a04226829101c305dc7c08f8901c23d12148c3e106ba074406e84971c963e647c9872d1f59000684385ed0be601c4124864304c600042a4898d1062208c9138b5306da1f1c0be936d04e62bac1f682ab003e014c18d8281089a0fbc99f836d07c20d740e88585187203746a58b0307fa125c175843901ce131c3bb87730e7e1da41d7829100d63be477a83f71dc110e676d82b51ded0bae77982b51da900062f685f300e20924321826307c22abc576842f006210042a4898d0a6e04e44188823015a05f41b68111050e2b6c24f80010872039c175873880e3421c70d80710f7316241f740e381c61cfc1d78db70dd7057c1ba8eba81c71bac05a8afd0f72057c0718e99056a3a723dcceb10ab63b1237dcef31e26180c78640719c3620c457787b907c226344118aef03920aac57985ed04c60d74575801f01e611340be83ed050201c439f83af07de30e431286c182c6132c65c46258c4a1b0422986fb1d491b0665c83731df918ce30d8d8481331b0465c407187c217b470d8aef039220c457580f300b20fb4140831b02fa007c226933f0032014c01b898d10460aac579826306ba0fbc99781d10b0a30e406e8d4b07fa125c04c816300e232e48ca84610c6502661fe87770dd6189404c8b039ce639d43968e7a8c4b405c75b8eed007700ec78144cb88c2115c7dc409981ce02648ca84cb0522189477c4afd9cde057c7384aeba44e26e221cc00115d6056c74e84391d3d2bce2f98aed085e00c409c8aefa44e0db20b6c16d02c63d9a576c05b00ba0db2575ce8908723a2a000ce6f02b60002573c68511112b6e78f8f190c063bda56cc107183d2afe30d8b0d091d2aee37886e908a61bb2558d07d211204d41b644e38c42138a555d14f105602b2531c4f711c3106c47045398a72343a2afca6309f213ec20d812d01eb03d42af4aa1a3fa483c1b64a9f81b62a7a061d1cb238a030a54fc0c9214e387254ed1230e9a42c471b836c80df0fbc36483ed020601ba54cc68908212a4e6d08ddb0d892a3e86d81170a6d2a1e96786c8858f0b1c6c2475381a61d4c0b24a85995a32d2536c527236e0fca533cd0d0ac634aa510d0b106d201640f145dd8bba0e0250eccf51c5633fa505c5bb11f642c214dc05b053600c409c49e1815e26ec30049cba14e46da4dfcda3082126ee7e384f7028d26567e3822b0aab15541b6498d864215ac8fa821d095626e24c3ccab196525d63d5876b1bb125a6403842113c11a6e4bd869b131a261c917899481f741d440384210c2a3d548f98055002e4d7405680c901f6301c85d4965a422134c21981bf230d1a6e34d898692af1e3c3d188fd25d22a9a4a9c4d30a6248424a8c6990d36316a49cc249160524961f1865489ab) (q (ReplayFast.packedGroup 6 0x73c31286fb1b6e01c4024826706ea42820e7c72713de0e644c940e380c22d4c02880b3953a0fb203dc00100060184858868b0f7213e2030c07b248600ec071818f00f6000400180b300ba018422f805d264a30ac26a81ce80c313dc03091c106d102ce00180e30b1601ec0008695016613e4341868709d2421c8708ded0cb617f444a85e1131a1642059c07b000600ec00084c501c61a542a28121018602cc1f642e586ea083e65c84cb0a7102ce059820f10e237b437486f10e1a114c382420f8e8a11dc37781e78cce43820e7c61112a5038e1a4807b01c6178c0c0c88306f9038e03d924301c502ce334873e80f700ec000807b00ba02cc0c7845f007602cc0c7800100f601740c081cf0426157c46d861b08024dc20e7c05d03021a5483f40b380f616ec000807b007601740c090870165038e01d80e2830313dc86d8369031e1a143b88a631b0a107c30d407b800200ec03d8180831f23dc1ad418189f2421c3418d85030216e4300861b26da157a0c0c4f90d0603aa090c121103228c2090c819102d043e35a868c81c74a448f7407b8002000c2a2803b098a030c09681350d2a1ee4071817d0242086c2dc858b1c42361474a835b031e0fbc3c284510dd21bc4234862b00f61b4436a88db0b0a456402280e70e12043c17281eb07ea44aa090c545244e1802071c0b30b4e08942dc85ff1b0a17048f786e90de211a40c085d90dd9030e855922081671804057c27d23dd000e05790b10d0a000c037c5b11b09000e00080af21620d341b6813500762d4c380835b11b61a1400188fb083618ca001c0af21621a2c00084f9000202bc858834d06da04d401d8b530e020d6c46d82ab0d121a14345817d07c21a541ae854f0d561adc263806f04c617b42f98aab07da0a0430d848f02421bfc23786710aee11ac0bb86c1039e1cb40018eff08a63bf204cd06d0b8e0262037c0af21621a2c3448001069a0db409a803b16a61c041ad88db0a9e1a5434286b7098e1aac1fa817d07c20d7454f806f0c3602cc2d385e5089e09744bf803982ee1b040e780e304ce079c01c820f0e221c4c3a0875b075e0dd420c8cb880df02bc858868b0d1200041a6836d026a00ec5a9870106b6236c34a86850d6e131c3f8806f0dfe123c55f922080df02bc00087f10bf642c41a68b530d120bac03780c28b8f057c29cd0611d49131e26d8a6d08fa12bc20842cb829e011a057c2cb015e153c15b89c4859702bc9219087015e17a401d85ef10e21134057803b0bde0b2c00080610d2a171c1248577098e1bd43e085ef0a71171e2f780610d2a2aec2e387c1803a07c427a8c2a8b8f17bc0308539846a04d426242cb8cd60fb2057c0af059614e42dec2250bed14e616580af0bfd12661be80cd11750b2e8439227059511ae32180e1098e3c940b18fc28597000401d86950596086c117846b09ee16f420f8e2121b60d6c46d446b859602bc000803b153e113c536822f04362a7c2dc85b307da42ac16188db0eaa171c20842cb8bf602be1658001004202bc843827d23de4db42af8992856f14e415b42cb87da02bc843803b00020b0c165805d0c02117e10d8307883e236a165c00100760b0c057908708d604d4300821b0eaa42e2161c0c1019a0ce2057c3ed0076153c2f685f880c3017427b8c2a807700040579143007601820d2c08d0bf50186030806ba10e17fa030c9bb0bf500ee00082cb21621a148a180af007602341838060807700041659143015e272c30b806100760fb2030d0870c0100ee16590b1069a2d4c00080af0e9a0c5c1b681350d12450c27b803b012a1bfc46d85e102ba117a01dc2cb228600041b684f713960b0c09a861926be42c41a68b53015e1d3419384db02fa0abc1f7806f03ba030c48881a500d6099c13a8eed1cea3a6c01d8eeb093200e407380610f8101ae0358b970e4e18924e5d0b1069a1a1434587010d2a477c4e582d3271621a41f549cba1620db409a86890d0a450c057935f1aba1b7430042cb859608ac00080af130f450c2fd40e181c2261a165c00113960b2c8a18229042e025446d84010eaa13e4183c54513c10b2e4e58001042e08a404a88db08020fb419490ab042e08a404a875509fe0c9c16582170452025411580af0d2a04b41b28751060e4adc26d907f08ce153c44487050dd21bc49788453098e1bd24e5c9cb07d914e6954853888d711ac27e49cb80020ca4165822b015e1804377888890772de46478bf3173e323c2b18c8885d717843a683ec8003000441d82eb1396473c512d17306d9272e55082ea938b0fb43798820932b016c217483b80020bac41d920e931b112487390a685d70fb4000832f0652199c4c6908705d526362a685ef15ce2512334c4d30cd21adc97586ee8e3b102438e459d80b207c4346837b0b3a08d2473c8e706ea0dc47d748e79b12400a410c6671b090fde3429364800300044ce417782ee0fda39ccb97072a28e234dd31f085d171e24a8c048b17448c1f640018d2a00042c5828921620db43428689009a22ca2c5caa10001127e018801f027109de4dc836c800300043d08277044a362c4dc805b117a18544c244898fa61e4c34d427780021e8435585ff0b3615341e486f3132a09dc410835b09120db44dc849f003e016c39c81bf0b2207642c585c707d91ce62fc83f30e7220622fcc5f907dd) (ReplayFast.packedGroup 6 0x321406e844702fe360c2208333240e2a2c8a38535133a123c17f8375132218dc4d1402180020084342803b018643941fa40c380760084061914303ef0fb492181478d0a42c41be81f710cd030e010868521620da40a386010456030c54f8a6d02fb1ad4148414780421a1491390b08077008434283692162016400086ef028e439401d850d0271051e010868521620fb4855836900020c149218e030d6a1a0c008815702fa42cc2a884f7092a13440a383ec860b008434290b1060a12f610e83cf84561802182c0211c061a141b490b100b21acc3418001079e089410983010022055c0be90b30aa213dc46d830515750086010800108bf43944cb43cf8bf20fb21e2c3491289038e34a80e285cf17641464147863e0ca4173875e804300844cb406f8216149a010c06f0e6200840a385fe860b11bc53641478e6200040a386011ec20d9446141478fe21802010c06f0e6200842de87f10bed008601089ae80df000434a814716a6436c079834900de43944598a210702174c441406f8002051c1a480f321b601bc34a83cf08120c141e2845f240e15444598a212121117e000806f028e436c07983cf060a0f141a48695116628842ee43c58692376409683c50c010c161a480010d2a102407990db16a63d4c6c08213060a3924903812d09de0f5c2a8852c879f01bc25e85ff097a00040a380f321b601bc1e7834908bd12f60a38f5300de0c142fb43cf827200a41e74147828e00048728984896328dc244c395171911ae1428532828f26141f68147050e0004235814726da098c1f0836d216204d43b884410ce226a2235c985028e0fb4235806f0002139c9b682870bee0db48588a0b026a1a243b8847782ae3d5a235c147060b00846694147930a01bc2ff83ed153a01bc182836906da00043008147045e0b0c1adc1cb151a040c1f7430587da00040378135060a0d6c1b2845f918618021adc60121620d34000845f088a1d443fd835a88bf42c4344812d00022a742738c470bc226ec17a82c302161afc32444198182032c39243f786920fd6510837e879f0d2434a85510c5d0ebe3de85e086672bb410642e786660fbc3b18532859f0b04901814c859b355c5f386f2853b12c426f417da166311c01888e882af2ef4018847682430bcc720410b81b6032419c40038216000c22b8461204d042e8108efd08b6407a071c21b0b3601a68cc88350069015e0858a248003000402b877706d9000602b8001025e45cc8fe882b2111015e000805700d2038c059c83d14c62742034c001109a000402b8549026627446ad89d3257a0da496886851b0a01a40e982cf0a2101a609983690d0a36144e88aed00d20fca02bd08700ad017641e813311c1015e02e80570002213405981210b76107473c89b48243015c3008001016617dc9a2860126da157c42687a119d502ce02b800100ba02cc2db884d056e476a059c6010fde10a202ec0010dc60f2402e80b30f8e2d4a059c0010dc602cc86790970de601747bc805d00023f1c0c7817d0dc602cc867909700ae055c09085e707da0a742948046853b190c070876882af01740008fc7031e18b400f817d0dc602cc867909700ae01dc37f8157044a179c45e83ed1b42376c16682ff05021b144738b97039e2e6431b8b9c82af000405990cf19a60e641d689ee8167000442680010dc6425c379805709b63de402e407ba4ae136c018934f08de43a48e4405d80022134000805d0d2a0c2c37183c90de6361471880570c0217dc9a2817d031e0c044e6807b00ee1bfc24780090332011a03dc5f70b42180453684c7095e12cc345865d21610176000805700ba075c9a690cf0962481426f405d80ae136c34a80010dc60f2437986b70c0217dc9a2922700ae17dc3008701060201dc2ec828d0642186a02bc07b00ba015c2f7807b0002017402b80e3107a04cc6ad8a6306d217d41fb932480af00042a6854f00ae20f4531405783ae248c80e80571ace4c9202bc13302ae015c0eb8d710d0a359c87080b303f90176843807b0002248c14e81330e5e017427d429d8002248c03d83c908521bcc398407b80f600044e880e3909a1522059c2cd245101ee00089d1109a0a744e2405d8d0613a402e82e70859000e77f84531e050006000800315622a84196896280e32bb404a840111b501860e883ee8077429c1f7403983a20fca001c001007601845a990b106da063c342834d026a361446d8003083623ec30d924300c22d4c1b680010076063c858800311f613dc84386851b0a04d41a688db0836186c1ff86890166196c9a9400380c242c43428d8500762d4c0c780e300e20a34333831b079e000c25c86712365000e001803b00c22d4c0c7800106da04d4858834d11b601c4071828d00f60f3c37f86851b0a199c555868b09f2151429a83f50d1205f41ae85e10bee169c3f886ff07c24bc43628039075e263a01cc03912f50f3e03d807101c60184146831b0006000485886851b0a199c01d836d026a2aac34584f90a8a14d45a9818f069a236c3448411157e12f42f38da10d8a123c1e78b97073233621e7c48f06ea0ebe1e784890d590dd62478992839f123c5cd407187da018485886851b0a199c01d800300c22d4c38083ef03b20ce406d800121621a2c27c85450c021fc460285a705ea0b6c071834d055605f4024c35d0e72))))) (q (q (q (ReplayFast.packedGroup 6 0x236c01887550002077c06181a709fa0ffc7338c4702a1069e10982230eaa00040ef8365008e00c434a8151029a036492b910102fa102414a40c381fe000411282130446030c0aac1df028f128415d40c391b600c434a8151029a15040fb80d924ae4404963836502fa030c35b40ff800203f40ef869506da42c443681350d161a141a68a8b03f6051c0ba8155007603fc8e581a7210e17da0d3d21d000217b40e582b71b66371c54d415582aa011a0bac68b11f613e20aad1b9050a0a5406b80c5088a06020a3d0b110da1a241b68135000203f40ba803b018a05340a38d5d0be6264a0a3d21d0d0a1a5434581fb018a311400091cb01fe04041a682e707fa077c0d391cb018e098c13085f70a8221540aa81df14f628640a381f506e6057c158861f0df10ac63188fd105623f32173c1cb212905560aa8a671f62057c7f041cb8506072a0bad0b1069a21b45458689000205d46ae85f305b703f44c942cd8a4211da0bac36d00020b3416d81df02ea0aea16dc00106da42c416684f7069a077c16d828d05ce17dc1308541018e036c270844f00910b9e85886890d0a1a2c34a82e70822012430584da85b7000434582cd09ee1a240ef82eb00920b6c2fb8541089e036c45a42eb89b61dcc01f852685b713dc0ef8049088a4252166c4f723720a142a0852124ae06ec06842bb857605cc0af8ea085773df40b18ebe852f08742f5818285231a5401d921d01fe031c010427980620544357422f9aca0f020fbc8db06d200c43aa8a9103ee083429084fc83ef411c0e6c96b038f25541c8897683771284001418f9e0a115c814418186764d2a0bfc14d0afa21aa0aac15502be07d47d28fb31f5a0fa441683da82ab3f4c7f186511fb9051e5338665177d03ce77d81631f4d03ae975841081d30a4c314815480df3424690403f88de104201dd07d211201341b64021a7160b42000c0210002071c02b83f2804300041b6917307e600045e7836c80030084426803b16a601bc1f6828700020ca40a3400180762d4c0008021236201bc01f90db07da04a41a480f301d217940c040e9850e17ec07482af042e0b24075909f22a903ae234844526761bb434086b30a061ba47ab81bb00f61bc2074c10b10e23f22037c021007646c40378731197501be01d8b53004246c41a480f30d2a01bc115895901d202549328cba81d300ec1a4800100421a545a9806f045636040c790cd0bf501be075803b80422134010800100761a141b490b1026600fc07485ef045601ba074c001004200ec3428369026600fc8588e0301d248ac0c7858b130e1a043588683088a1784952920108d503a6000802100761a141b48133007e04bc85886b50d0601bc2fa869b10e20fbc0cc801123e6055a037c001004200ec342836921621ad434183ef039a0b3c0cc801107da03a40ab828700de125201fc551059900ee010800100761ae40bf89d3045600fc30b8fc70ff619f44da83ff111222fa0bfc00102fe008401d869520b243540fb936d096107de010800102fe435401d869520b210a40c78d59006600c400f85fb0f7a11141758f5709720fbc0e681e38f4e0fb20c7c9b5042e08a44c0417f80763564300403b807600847bc89d31975038e01888c0818738ec247861a812f1a5430085f7106a273201dc3ed1042063c01d91230042000434a809706d204a40978287046a07cc3009087151217ec1d78a8d03a60fba04bc03b01c6025c143806f06ca1f641a6823500aa030a071c03b22461a241b28287069a08d402a90b301c504865dc8c131a2a2ad470a8d1a81c700842fd85e1151a074c0d14097804204cc4e892bd06d22bb402e834f067e144201dc695159a0084858868b06da04bc0c780010d2a00ec090835b0bf500ee01090b10002063c6ad8701136a0bfc01d87730666110420386710186025c6748ce314d22aa46768ce705761cac0c440c3891e32ea01dc021216200040c78d5b0e0226d41b6812900760cb418d85ed0d121a2c1f781cd058214a406e8533096e104420980c319c629a46768ce70c421e2a061cd170ace305c55b87191a4500ee34588bf088a17da010c0010042384c01d86852162038c0618d8102fd030e071803b0d0a42c41b480590042000470981f707da08bc7a9821b0586030c92c868307de078c642422f850e18020bfc22b22861802071c03b0d0a0da434180210002004485983ef01330b04642403b87da000401d834916a600841f781d1013203ac3ea8e3104560e4a04cc34901e6436c5a986950a6e22cc5108029070209e46f5859b109e0f142b487a680770fb4010803b00020cbc194818f07de07443af8569052e37b41678e13128a1a2c64284470bf901263608098807700840008e13007612f402483ec81870c1c3ea4049831e012406183690076008400091231c260fbc081833905ea180411781cb0bfd030e000802106d220c418d803b069e1d9c34583ef03a20374167844119090126024803b00b20d940c780210002030c0718e130bfd0126143803b8092023401080010076030e709860080930fb438090b1069a19e434a803b0d16048401080011c260fbc081833905b60bd43008f790b4e42c4010800106da0fbc34582c1190a42cc0c783331c26012201dc3ed06420c6c1b6915f21620d34010883126da0d3c34580011c262af41f782c103a2) (q (ReplayFast.packedGroup 6 0x1740bc411b800201e44e8817881c7087431f407b838601e4000817f01fa17b45af807b04f20ffc222926513a2425c2a38111028e33f203dc00100f205fc0e180fd0bda2d7c068869500f6017420084030022416408880e3212e151c0a38d2481c717b4071407b8bda16844e8807b1eae046a03dc01f006200b403d800305060eba0e1c07903860ffc16041c3859e00440bf80790d2a070c16985f3059a10a4099856b25fd0b963458a9885a7000407e8b5f0bee0acc127855117ce40d20e1c5ed0b42070c2f3842905a609f46ad42dba1d24a72169c01f006200b41d742cf88020b3603c82c193a232ea0e1c4db13a2000406885e10506154403b417f800201e40bf82790022070c95889cd07fe2744398800101fa190c22285ed16be046a0e1c079000206ac03c817f07fe27440e185f5000203f466241c3838601e40bf83ff13a2000407e864316be111408d4279812a101c4e6417f82fe09e400887310386000413c801102fe361407e8643239647145af82c1091601e400092b103c227340cf803121d10b0603c89d100024ac40f089cd006216847ab814d0a96425c7d7815f1fbd09e60bf82790bea01e404a89cd000203f420082b193a233aa13cc079000202544e680fd0062190c8e591c5056217b40008b5f04f23612158d0e909064a7213cc685082a0a24858417f82fe17d413c42859f62058c783427982fe070e2f686428307031c064864a82ff05fc915821d069a070c5b7903d030505fe03c817f04ee00440e180010ba21a5432f85f117ce10a40688077050a00ec1b690b1018e0314094868b2632053413c429585ea0cea0e1c00100f205fc2e88be709b603440e191cb0075070e000820f05cd05fe0008079256227340bf821d1ab615420bfc001006201e42a8854f0266274428792e50fae14cc25f81c302fd0a16068828900ed09e613c865f09b509e60008077243a015c14582830512371c4738db314f909de25c8c0484e7340c8bb8cfe82ef0b940bb420d9e124094230903083eb4d84169411b8a8e425c2bb811b206507360c58e050f1a1e3c3a187870f6a0d1c3f993231035062e50e8cfa82f339ac68883cb079a2d420acc64301c209cc7fe9015056a3d7a0aacab318a903d61eb81508187035c062818080f3030c07a8057007604042c880f5007601e40aa828904ed055607a803b0202030c02b853f0ef903d607a834b1b1e1c04111815511be04e20abc4110f7a17da0aac0f51b1e04b41a5922b0316035c4ad40f58186000407a80190052030406580cf03b6055409c81570a8a384c2c0858c82af03d400080cb0182076c41b804701ea00640148001019603040ed81550272030c29f827881eb03d484381cc828f40b48098603206903d607a80010186051c915821d0ad61a144dc8555003e055c2c48e3101fa268470985ed089a321c0ac800282af15ac00080c302ae384c8dc817882af00040fa414781ea00040618147101616240ab836d06d2088c14a820d1c2617b4227897d094205b2106c29524aa1a2c2c4854d01a232141068284852b06f4167428585b606ec107c0fd16bd055e0a380f502ae17cc14d81c9000206dc06185ed04c217cc2c4880b229e05f434a820f12ba123c83d920d051a088c459420f818617b4709858900020b04405844f190e000c10783731719055e0008147101603d4061854d02ae089433e89b9003e179c225809882af030c0a380f5229e162400080d102ae03f45af829b0377123c859800282af000416d41478186051c1b4834f02ae384c0a88e6682af051c1b4834f06da084c11180350d121a14345822501ea000434a854d01a2399c290814d02ae10a44ae91c50cb9055e290841103761adc23e8156828f030c0e68e13028d073600081cc83eb03f44d04179857605664a48e6b07a6257a07ac0010d2a03d4915821d0ad61f9c3458685069a04d43a881f502ea13e41cb820d052a28a484380d10bee0a140ac880b0762008452f828102f22d7c29e88e7128d0a1607a81f50ad648ac345813509f2083414a82cc83eb03d491586850002030c2a28e3105b503d60fa867303ea00040968135056213e407a8903085a1004142801105820bac44485f50c350bae07e8b5f02cf059c7d781631e0905e6173816782ce05e475042e7a05e3c1422d9028850b07d414282cd9452011a158c68b14c10a160fa80c3008e1d2414240f5883603d20fac0c3000214d429f854503ea0db41b484c504020894111834f0ee2104c53183ff01a20544733858905622d7c0b6c57b017205b475042b1887640644c541f58186151429f800109ee07d42c4914f01fa2d7c07e80d100061bfc1ba4279800203f48dc8b5f057507de075858f25e226fa075d32b01d507d6061853f028f46e40008146834f39dc0b181f48187000406180c111ee00ec41b81df0576218c4484155906e399a061c0c302aa48ac1a5869d13090556061922b0d0a0874345834b05220a5c1a6856b0002077c3a8815502ea421c2fb89c904f10556061856b24560d343a88685043a1a2c1a58291052e15ac4dd84f7034e1504915834b00020d3c0a88154834f48ac34486850d1600040ef854f01a217dc718844509b60b3402440c3932e030c00080fd0bea26ba07fd0e51325030e061834b1b1e256c09680d70315030e061828901fd030e07f82130446) (ReplayFast.packedGroup 6 0x56c8d885350eaa436c3a8839702f314f44bd416b8a6a13e20adc00102b20eac191415981c60d24916800102b2038c0ad91b102da08041d5897912e61a5c0b5415981c61ac40ad91b10692000434a816d0402084c111817b0eaa1a342c98179140605620bdc02d0b4a37643ff88030b2a05620bcc3ab12e505662d587890fa60564356416d96a6038a0adc0e3069248b40ad416b8d5a2ebc3e6878f11f228aa0adc0e3069242c4100800102b60eac626415b82b61a6445c415b8d5a2ebc3e6878f11f233d20acc3ab12a1055e33b90ef104904862ca85ca82371fcc62840f58ca603ce261895681d700044b540e3800203f2070c64d035d034627b849f132902d629a8b8f056d025e04b816b02be3d9204bcf6d02b63df203cc1bf03b6164203bc1350f5101b62a2829a802b01b400a818e80db407c77e845d2045015e213887e8077059c2c482ba802b118c22a8efe800b47fc24940038d2a01e400a8003000a499c4ad869506961c041e0887d01b630140638d8f032e1acc6f68d07045e4af400080fd085200ec2fa889504fa073c2c8858f0a6a153428e82a102ee32a2002c079002a1a540018057000a25747038685002227342fa8369080204cc2a68964800b000403c8003000a089410e805701ea17d407e8b5f198a04cc4e886fd0185015e0008079002a1a5400180fd1c262d7c02b861112ba381c2698011082a2734237921d1a99015e00080151c2601e407e8dcb1989013e08d8510800b01e400190b10d0a356c2fa80010d2a03f44ae8cc480070014001834b0e02084c6c78079045e000400a926f044a48ac35986950782256c0c280c701b600ec2fb8e131112113c2c0861b0b1e065424280b505761c8c321804f01c230dc1f180f2809f013c02b86bb18e1015e1f183e51d7a3f5c22b8fd4809f013c0b9806c809f3f947f484571d99000e03c801500ae27340158019011e1e547018837107a033c060800101fa0014225803b00ee17cc444842f02f2025c071804f000622ba04bc61b114a16240b34077906e190c5af82b3012d015e00a80771c2600c4000807902a2015c1b485110d1648741af8179018715ec2b740578002005403c80771c26015c061813302f2105434a840900f2005403b80c30002384c02b80050be648ac09990b102f21054444861b050e00cc155864304fa0bf40188151005a0aec0b385850b121d8423784c08187005403c80771c26015c099803102a200cc002800106ca421c06880e30222030c87490c30302036c2c0817905760a140cc858902b206ec20080eb02c63eac2ad8f7681d73c042ad8eb481a3005403b908700f21a1444483650d121a2c7098057026600c40a885f30002001421481f702f2186c07581990b0a11fc21486431076051c10640979f66058c7844077800a01e400080fd0bee093c11288231989015e01d80571c661df202ec29503020bec146400580f200142f6805d06964af43808d8f245646e4937895b018e153483e804680bb01e402e83690266001491590b121da03d400085ed05121534175405d800a01e400085e70bda034404b89cd0032030406680cf107a00ec224854d085e01dc26f850701fa192402e40978bda0d3c000800500f2054404b83ff0bb217544e883c90a9a239c07e8b5f17aa2f642e18bdc812f00142f685e70d12025c1b682890cba4714000807901fa2d7c2b5834f02a2007c06886850d2a43a428892dd032205b208dc0b1013303148744097869e00140a880010bda1a2403c81330a9a025c2f0828305d5025e2f6800500f204cc2a6834f02a2000407e91cb16be00ec0b3400580f21a5400286b311ee0d2c3808d8f139a088c0948834800b01e40028369025242c4111821321da48ac00a8e1300020a2404b802d011e033406787950132175407e805c8133384c04c86870c92197204bc09701fa2d7c20a40058002005470980791b9600144e680fd11a900160908001002a384c2f380d100f2372c1a686890d1600b400f84451392072c32e836d0132046c31f80fd16be0aec07e8b5f1a0a35940cf80051eae121c0c58d010c4235e2002c401000a000a08dce1301a210a408d858325ae11aa090c5e7002a01e42ea817b003e00b4709834f0d0a1a2c6e5812102fe3214299856d1b0a43a40cf848b0906055a0bfc34f238a05320bdc34d0d16273400c808f106e32143ca4121885209dc172411b800627745af401580f2005403dc34b24560a9a02ec09311fe20cc44d8907120a2d7c6cd401580f200040d5807b000201e42fa80fd002a046c02e8cea823701ec03c800101fa17d4158401580f201ec14b800102fe03f408d85f10bea03442f58695024210041ff8429002204cc6ad889506d24b94144834102f6062c00a8d351a5e18a46984015838600541dd878c83872df4617418ba05640c422d8f08824303f4158411b800217d410740e98b2a172446885aa80f7070c03c803302fe038c088827300ba1074090817f038601e4139807b00ba046c0a380010066038c0889015003e107434a8401002225641a0841301d209e4100827d0316073488690070f060ddc5354279880200447fe8d8509163d7c15a8aa884e701e40bf807b0386274408d803301c604440a38a692029051e139919f234103a667d8cf71a063034556859701d104860908cf0823701e40e180010236))) (q (ReplayFast.packedGroup 6 0x495c2ed848c809f0274363804f00060f3c0ed4047829e23d402340e9815a027407883490d62006c09484ef037e0db2027c0ad069203c402780d11975013e00181331ae2274c082804e81a302b4078834901a2396455e818702e9034600180e90d2a03443588ff90c010346074809d048202b491180bd01e2000c06881db020a43a40b890c3046a00ac06e40d18d2a42a4358800316a621c408280d10c360d0c278857102e20732074c695215216e40ed409d815a0d24001809d1b3237c41be409d83b606ac078812f01d2027405683490d62000c718883881d322c404ec0ad03b60274001863d117647ba04ec0f1035604cc04e8cba81c743a4940409d813a076c05680f106921ac434a90a90c361f440718129157a05d2071c6b1034215c4018812301d102760ed80ad01e20d2400181ab0252126410d822b06921ac40018695112616741be8083004a0272027c0e30a22015402741c3825e20e2068c003020a04cc288857101a101ee03d85a2837f4b6c0e641afa17e19ec87141918b6a062a078c1bf015a03c40e183490d621a5486986c90c0a14942b240f1837e02b41a486b10006070c0d781db03da22ec06681f7032206ac24f80f083ef0d2444f8892835f070c0df80ad06921ac46ec84e703f206bc86941c7852605520dfc0ad069206fc1fa41c3a3de02b20dfc6950d6202b41a481ab038e0f740e18135025a076c10b81bf11b5073e049808f018203343f541bf819606fa0e3c1ab015a0d2400181db06fa0dfc45d80d70049070e0d58135015a0d2400181c31072076a0e1c0ad0626070c0ef81cf035604b41a486b10d2a071c1ee81db0eb20df4065827b0595071e0d5812d015a0d2435880030d2a071c34684e903b612643ac41db96a602b20e3c0ad038e06aa0e7c1c30a9d07360018695111d071e001889c838706ac09680ad017a06fe0a786048377035c40a41af80061a542b290be8357436c05641978d621eea0c8c003128906066e183ab1fed01ee1848c81061201ea0aac8111c0903a60f88c1081c705c496e40ad800202b2068d2dd25ca015439940b38006155a057c0030fea155a056c0031b860eb400188dc80f70c0c54d405d875225c2009c0132162085c46d404d826a203a001c04d0bda0604001805d0c820004071815480bb000407181c68007038c001821d01d206ba001c04d00061b1c0718695035e42a430d824f19890136057805d1c2602b403d8181015e02b4000804d00ba384c95889cd003e00c42fa85f300061ac484382491b0a1b242ba851f1b46205406381e12106422406882da815b02bc02e8e1308bd017602e834b0e0248c402e8701069648ac001930b11ad01760c0804d00ba02bc2f980030d62421c54982490166361436480ad025e04a432c85491086160c2b890c3033e4224068c48b009102b60578003009a017484380b306d20d3c2a488430ae2067202ec181015e421c02e8549015e000c364805d210e1ac42f9804d0d2a160c056806d104e127c02982bc815b000c0df80ae80bb02bc00190870bea1ac42f9804d0d2a38647188197032204b409a80d109ea01741b2837b1c72434c0e180ad24da123a02ec003015e00048438197032204d402686b11c6238642fa90b1069a01720cbd36b0d91064646c804c82f716b42484159829615f2057c0af02b10536089837e815f02bc38d804c815f17dc458804d815e0d2c380804d2462000a026c17b009a02bc6c781290e020894100834b245623dc4e692bd0d2a458c53c85f5029a0a243598409210e0b7c2148249171a330c65f8cbd02ee23e4261857f0f1e1b143da921682f7013405792bd035502be05781598302000a07fc27b06f902be35880ff1b02087491580af0d160d341488191051a0c5440a40ff8d621a540ac80ff01c633ac0dd817b04460894026813313a2065c02792e4837703fc02680e30a9e1744675417b81fe038c0268d5b19d503fe02680e301fe088c0bd8133198905ee1b492dd069e15c207fc0e3009a03a66ad8cc4815f360414b4057886a03a2026c04d00ae02bc0014057809a2d4c001404d930a013407180fe809b015c1a49237009a17d440a404d81c60134669417586fe4c3c3644057809a265c02b91b9000201340ef8135035e17cc2fa90871526136c12484f70386422402440578ad61ac434a805702b317cc98040578002038c0ac896c809b1ac434a805702ea01341a4837d049609f40bd836a809b07348438057049205d42148a930d621a5432c88430376073c413804d0091073e0e681bfa10e210c32c81be82f7127c0bd41cd81c605d46624181869206020bac0e31c32264a02bc05701c617cc66240578be6038c02b812d026a20243d590ed0d1623ec0ba8771108607da02bc2250be6038c1b587031012015a0e5c8431ccd01760e1908900ba434a0e1c0c5019215e20dfc36d0512399a0ddc5830d9106be07189928357038c662419789ce11d20c8c91d04c105661c8895481c705647a980e2831f107c3a8418b880a41e20adc01902b50616125837c830302bc858417f817a18ea070c33101c105ee2d2919a82d7195c1e0415b805a10bc8e1415981c60d2491680e30692056c0bd815916a6084c0b5802d012a16940088dd882d7436c109812d06921a540b5807100221ec20b5c4e702d505ee0ac88b702da088c109815901c6) (q (ReplayFast.packedGroup 6 0x24541d1893482930e8c58840e381c6000c10780e3000646c41d58f5c8283136430880a10a6104961fd8e0f026e0d540a4838104a205d2071c8a1016e1aac10680e3157a32c434b87d5082600dc1d581250f85038e45086ab042600dc1d587c301c61d1c1d28ae315a635b43e687a30e6e165c149928681c70eac01b87c304f21f3410f8ae30d561f2c3bd905301c632c41ab885909ca3a44289814107060944611421f8f1e1aac1ab8209043e23e4345922d22b9087e3c78269107e3a12092c6ad0f9a1e3c9398e8500e9038e34b8c60816313bc09240a58d0a19fc82c405d80ba245203cc0a5016100de142800100f2038c1428037043e2d4c10b822921b6094c1fb81290446134c42f42538c262d4c10b87d521c201c40084037850a1aac34a821f0c2606fc12991b1006e1ada129c079041d056e01480cb26dd046685f8deb0cd9038e1428001050a0d2485890db0d56087c30980790b4e0a5c1298be70aa206fc08c86f30446056c0714297a362083a14ac12910bd0a361a490db019600941bf4285843e01e4355914306ad094e2d386ab00f217f210fc0790d56169c300411986921a545108537070204642e9827b0de61a32108ca3d074624c2051c02b003208da03cc285052a0a742f59143064a184c00186ab0b4e45742ca8699052e134c129861d0422028c16c80ed00f2487429a828d0d5a08f496f42118006228410f8211000605d429f90e10eca004214ecd590b4e1aac2fb8251052a0a14001829711421aac1e8853f07f6062c3b5837c852b356415042918ed6227a144c76b23010a161448291044e0a1400188a0850b000c35592d30a7a0a7430c91f9196223c43e682850bd60c948ae87370c524a32142c0030d564b4c29e829d0c3247e465888f10fa61b6c3e6828503690a4635585a705420c8414a82908543000c106429d852e450c14b83210d56169c14dc2950bed0a5e355800315bd0a5612883eb1ffe32446e742899ab20a22148d1430bed0a2600180d0850b1cdc07ac62101e909e65ed8b2684ef0e94498421d81261322106c3ab043906161a9818481d70004075884d041903ce310880109c603cc3ef4273891e066427f4261a3c23fec8f940eb81d60e641d28928831323c43e986db0f9a1e8c34b8baf0c4218dc0c4865304e24dd2129c4d323f5093e30e8956844b130c551409d813a22b2111c3ab075a284210ec3a515c9084e29e92d2841f0eac44b420d874a4b0a0fec3a5166507e62ca919c823f0eb429d89d881bf037c5a981cc80471b240fc86b1049a047c01141f984a23ffc648930e81bf037c00080f081bf000c06f41eda0a646920dfc0031541065e00188768323094c023418b89d20e5a0bcc059095505b6177837882bb09f423f412b813205b43558ade81f3154c41240d18d5611ca05bc53d222d0276029809c816b441421f837c8133034435580990a6a02dc35880f902f22f9c81f92a9016a361c095815c82f346ac4918178816f1aac1f680f9013602dc04c853507da03e4355809b02f203441538d4117a240fc95480b51b0e109c20f812b0ed61dfc3d5818b25420a042ff4179a19e06fc9a6415d884e107c4ba40f982f2026635583ed03b6026435890d3032e03e449186e5032103e61f6809921a6065c17a86ab01f2185c194885b265e10ac1e191df011e05720cbc2f5065e179c99740f981320fb407c819185861afa07cc5e3032d02660ed83ed0d56026c05b809881d3057c36640b78642185c42d832703d9026635581db041a07e41f680d102da0a9c04c85e701d21f343d18cd5199e333460086290b3237f455240b1803604c42884099854e026c161810b180a026407c81fd0162007409890710321026604d88ab054e02640e080b706fd026604d88ab02160b0c1538d41033e06840e98011026204ac19c8bfb0f560bd47088383041e4ad427c85210bc20262107c5ff03162142106c84d03b507fe003801083f31aac0ed809b07da0bfc4268ce9198218dc67641eda1ea185c34888c91fb1076e0b681cd874a24ba0dfc107053906ae0de8382832f434c17a8661265d06463fb81310f51062e1a981fe830f0d4c12d417189ce361c425817082eb383c1fd84e70a7e05c605d918d026d04ce1a88d990e4205aa091d10506f9047e3449237102903a647890df10dd03460b680d1074a2b12068c0e902da0342074c0e9109a03f201ec03d10f649ea078c3ad119503a60b680df928e0e3449740d1871a2c1a056c2ed21f502760fa811f018e0ab204cc5bf0c1e17fa027c6ab008e000c1d583ad1445011e34a86b1015a0d24078809d01a2011c47b8e591b32061c15380df05461ef40348746808f034405680f10d2a013c02392b10e520c4a023c0f1009e1c6c04e80ad0d62000c35f8047015606ac09480e301aa03b436c819f05e2026419e40e382520d2434a8217066a1ec42ed9264808f013c38d80ad0d62000c02380e903b6224c300404781a203c4027871b015a1afc04e83490d62000c34a80e3025204cc09781ad0a96065c0c5867b2126176c0ed823506fa185413d848d24ae011a071c0ad0d7e03c4068834900060db43ed80e3020a144402a82990709038e07880ad01a2013c35f836d0e3602741a486b10d2a4b6c30a80e30062048c82b81a11c8a1f1460385bb0919038e30a89d306921a5407187590322) (ReplayFast.packedGroup 6 0x5ec432800f0b4e421c0dd85fb07da074c0858bfb1de2038a0ddd0870a92003c0bd81aba1ca068e1f7886503a603d20cdc5a7082d061e34783df070505ee007815f87da0fbc43490a714ba0c34455837f070617a40c3415582960e0a0a0c0a704b604c60d580dc814f00bc1a981a280c3018405340f587da03740858bfa81c7074c1c18a8d24bd03860af81731d31029e13786d71d9d0186138826704ea3b8a007c0230006003c03083d10ffa008c00788eb00c3003c2f685f5019a20540538061210e151470980e2814f17b400780cb018201840f08df70bea033c066864701c201842fa800f0052006406580c103c237dc2d380cf012a023c016802b1c921384053842f0e69038684386c526d61fe2053c061001e033c06581410afa411a050c27d05020872030c00f210e018470085450ff1018600780cd0bea033c2f6864721a623bc00780cb000601841f6828101ba43943374061801e006400185f5019e030427080cb012a023c014813703ba066c03082ff11ca188432a87b50f1e23f4209848f1311018620c800e80a3187c0aa403986aa460200bc86500a20372007c0a1001e000c0118061014e21344988e13002e257c35f89a30bea267c2f68d59123e0824070803905fe0ae44ce40e19c26037411e88e31335037664892ca814f008c030884d134101860018ceb0d1e17b42fa8b111976265c673830b0d7e051c32180f50dba29a4554803784120552007c0a1001e3864011884d00c2356401b40618006046c70783fb02f604da01bc84d13261afc03080a7065e134c30880e1007200dc28480db180e00c406e40a780c2169c2fb406184a23ffc6488061029d005e6ac8132801f028435f80a10006029c2f685f50c8604c400789ab136224d44d6862101ea1b7453c8921038e2582007c0a1014e04c40c290870d260c2c00784eb09e613d400b400f8142029c0988d7d07da219487281850502003c0128382801f324400741318bea17b432185a7199e3354666862901ea44f487040a78142008c09881ba802f005c05385108263490c4d781db0b4e17dc2d383ed04a2139c6be869300060cb418d9089048a0ee40f68130848b1a0437790b3077907b62738d7d0d260ee40f6820b06c61ebc22283c683db139c6be86350512003a0edc54f030a04c20ddc02319a503760a785811c52490406e41a39b9e0dfa08dc84d02e9015e10480568143028412281a3014206ec70c85a7049217b43a386b10bea1a3c001828503b607b46208c5120b2046c3cc80d31891046e3d1811a83db0e7403a8b0520b207b40698b0e83db1e443db870f14dd076e00181da837702840d185f50bda06ec94141a3814207b4843854501c717d42f6800301c503d634286f705060df2071c0e318ae0a1462881db18921a7c3108ae1034607e402b8c410f321e4410487b701ea2a52071c39d163a0a1458781db01c6068a07ac61901e90916709800321ca0912142cc53073a2c62122cc4b073a2c420f6c0a1028317b42fa8003028207b43a78c3483db07b41228c6918b210d42b1829e848b0e7458f80e3165d07b6599839d18d9076e627839d1629068e38b8c32828331941ce8b2a8143008c001817f03b6000c01185a70d26028470787d5198e05042f581a304f21acc1a8840f080a09140ca88448347000c55e8cb1004608a431487d5082605d43c5887515be0a4c23384d3001606220a0c023000602840ed8cc7157a32c43ea841307f6383c29f81a9028208a42d488790f1a154c0f641418046000c0d484e70d2605ec09b887915be119c09880110771028605080030d2611cc0ca8ade8143008c001824f03b60a1405e80a1034618f43ba80dd08e62b7c0a086c88347331c11486b104f21a4c0d48adf20b24b4c3a98188814302f4120922301ba000c2398adf0ec202840d1819f02f615c2142c0230006093c0ed8cb1050a08a46638629052e158c92d8adf0fbe134c3088956852f008c00182291962093c0d48563053e10d496942858bd6008c0018cc70b2e09441278cb10d4206a4310856309ca1af43ef87bf06820df20e3c209038d09e62528bee849f2c941ce8c5e845331dc1ce8b3c8263062c3bf84230262140210fc4a318d5076e01180031662008c1ce8c6a831329dc1ce8a9a82ff1f9462a417b86aa044c10f4171919a367a071c1f90f261e443f187b701c5047e261936281c7189c4928dde806f184426b80dd07661422011c0370046047c2d38019005608d45a980e302e2008a071c5a7006e008c00c802b023e08d45a980e30045047e08f8023000605c635583d11c0204961d287ec823f008c00180e3874a211a011c0e30002008c13b80e3109a08a2011c0e3045200dc2d38693004614d442681250466076c0c5811f09ce0fec70784cd02e213543b58137022623a425a852f070205ec35a8522823f0e9408f41258452038c011884d024a0e9429d89328047008c0718229109a0e941d689088047038c11483a5006e213448c80e304521a4c01183a5109a04940bf8b270f9a1e8c1f0892f00ea062449d832f09a61844127866c83131c540c4417f874a24fa011cabd21a64c4c05e883102fe008c06e422981c600041144269874a2c42114c0e30d7e08a41d292c8845308a4129c3a5075a276a114c1fd074a038c9218b2f1f3a01d2111c3a5160d087e12883808427)))) (q (q (ReplayFast.packedGroup 6 0x179c2f986150842042496c91b50566190c1558983137a26dc4b389a5033a249a0e0c0f9109a03e40e0800f133107060078e191365067621a819c814f029c52a4127824e29620abc1db146104be35687d30db6055a07cc12f04a604bc1069243025e03e41d28b2e825f07040e1812f0d7e2bd20e1c12f01f234a400785f11a31070609780f91a52003c68c809b135d06ee350925b1f6a48ba0d5c05524a903e607c83ad01f204bc053412787422cda07cc12f01f229541d289da81f3049c10686bf024e09a40938223024e06ac2f381fd0376189c0c5853520aa03e439b41bb874a2caa0d5c00f06b1049e097800f1a3206ac67585e714f2347c60c84e7157226bc6698d7d0c2a10847b089690b7e049c100827f1a4a1cf43cb8164835704bc0078d190a9e33ac669818b8316141410a93428347003c68c419d8526406a0afc1ed050504be097819b0be6057a00dc01b00620a420afc12f026b003c594839d18c504be09785e5001e338c843812f0bda17a42a081a3025e17b40af412f825e17bc2fa9087001e04d41f98667211a06ec2a08ce2826b04bc09a800f0bde338a09ad0870a8217d41f6831f028104be09783ee82631854383412f826a06740988865025e1a3c0e983ed02162fec1be868506c232ea0cec135025e06aa09ac12f02bd04c62fd812fa10e04bc2a085f3001e338a097c3ed0502028a012c1c1004a0672051c13107dd024600789a680472ca41d08a4e80271074212876a801f169c011800f0122028c009802b003220a45a9823511fe04bc1d388a8825f0804702878f0f6a011c483888b120a188442940138466028c048800f0046169c00991b116a6436c09781c3042e331414a84d30c01004e051834907ea028c09a8b530692090486d837d04ae0894048802304661a5400785a700260f743008993083610cc3a2846f220645ac919413581460d2400785a7128a028c1a4800f0b4e436c5a9837d026a0a62120c091001e169c2fe4233844a0244007802314aa0e9c635404d825a0132112c0010145082e1d0885683bb29741f640a383ba028c0118091001e0d5c0f3c84d1279028e1d0800f01220d5c01180a3109a245a0eec0910046029c05141db87422c02053c3a11661028e048800f00462952048c0a7019600a404883490146384c9b740a3814600a400c90db0272000495840a3a1ca0a32048c0a703b60244843854501450246053809103b6028e1d088408123076c2d3800f014e028c0608019227e033401580910bd2096c1be80610d0a079a048d0e5014e033c84380c10b4e003c00c913f012a023c04884e103ba067c0d0820b09ea09cc46341dd819e030406580cd1c4a00a400c813703ba399a0edc0a7001e20341ce881303b638043f441db814e003c40e4191874224ba053c0a7210e1514709868f001e169c12081910bd205ec07181ed03ae46ac6b3908d0cce1adc11981db0d9d064612080a7210e151400785a70bf609141a4800104ea2d4c0e18201216a0df412b85d70322089213ac3a712dd09160539087048215140f6884d01c5090605390870a8a384c00785a7048a17a40bd8240848b003c05390870a8a244c70985a70bf62134141834903860df412b8191148a28ec5218a4909ca1a842b1862108624b820bdc34902f6436c041821716a5090684385450a6a384c007828313ae289c51d8a4100be10d427286a50b2a281c1a28e530eba18742b190d314910896000824125e9064605e81910449090614482970c421e6c37b8e3118810896120809e83db0e8413a40e3874224c2053c0e3014e003c0008c4b03c30e9c51e40e3801e029c0f0800103d9029e071800f03361afc8a1800f014e265c51e8245040f32ec5888ced19ce18640558207044a4d8a053c00f0336017c8438541053a091414f90870a82017c00785a700f2029c11bc3a1160d029e432805f0d1e186405580b50e0e029c11b429f935624d44d888810f1e452214eca4b13b6294c52b8a5114121a842cb8881068a13943df4187830e24241ce890c85070a0c4eb4297874e315a144c3a718a50a169b285fa83e707cc50d4283873a284a13ac3a715c1071e1d381c684cf099c4ec426f874e2b8a133c39d1429094612883a1074e2bc2128c9e7144509161d08b2e843b15dc37a40b581da1b6418b80b483e70e744ef41c787422ba20bdc349038605ec1b58105029f0df445d837f01ae053a0e1c3490385038e0e3800f01c6421c2a483490d1e169c10e8b5321b621c4907812f066a43f414c81f3070245c43598a690da908762d3894483872d4c0e190da81c7003c07181c703c207b68d883a712e107868d88914838f038c007819b83360e9c1d08ae48337276c1ce8a16830f0e9c1d0892a82f70724041c37f06fa020c0124005800a136a071c001210e003c2d3823314f205ec07185e9030e0fcc8468667037643940cd81db03c203820cdc5a7001e421c1f9908d0cce06ec872823303361b3c9348a34837708cc2a490e1082e1b3a0c3c0e30bd205ec53c800f0b4e08cc84390c1037643940e381db0d9e07841f6831f030d078635f81db10ca147c29083ed05fe1984335875f0982119c1d08075087229cc15c8ad483b708141038a6e838f06ec872800f147906ee843800f0a9243042d3823303361b3c2d890e081c7038c1f740e181c23ae40b18f7a81c7) (q (ReplayFast.packedGroup 6 0x4c00b85e50265008e00980170112008c70983571c260092011c089002e008c1ab8025a28617fa011c0890046185c3488013002e38642f7803f0dc242a432186810d0a009408580f5093a0e6c12884350c4e395a012c6910c2e38848d581d710ca0c5c717802500d20b241c085bf0856096a01fc017030e004c01180890c2e005c01f80d100dd00fe30b8e190b7600fc215806f81f2028a01fc12b05b2389c05140238026005c044800f08e2019c35f90870d1e384c04c85fb0122184c6b3858521820c7435b4013802e029c00b819b0046004c2f2803f0112008c068801700be439484381271975004e00b819b007e008c2dd801321ca02240378cba80f308dc51b406f80be02d201fc017007e066a035c0a901021bcc6bf403f807e005c053403f81121afc01186170026005c2f285ef210e1d1c2a490e100f20204321803f0dee299c03785610c3e189c1d08a6480d318640558706807f08748704013802e066c04491430112008c05e8013021202f409d802300d2166c2f2801300d6022435f86170d22005c5f385510162216c116920f007e1bcc01884ed088a14ac2978411096e052c32287a70bc20fac20580ec816316ec05b4069802602f40118089021201ac04480170046185c009811302aa07741f7403f8ed600d431191250161004e03580bd01121afc0118017025e179404480230b3645a400b8be70aa20204379801306a638b2009c6910b363edc03480350d16004c222803f0a5e0564295412f8bfe185c843805f024e08641a980d102560b64713837c8257120400886dc824f02a430b80f902aa00e401a87ab083a049c7ab85210705049e23781e2821310ac068406b817a01ac01185e5002e0422089cdf104b6031c18b8898821308444d040f99106229a054c617003a08b405491de80d702f400b854900d502f60448023002e02f407c80bb1ea903e607c90e501ee166c27386910f5e1dac8928109113e04da084cf61016200d410c80b681f343942ff40f78c2e08b4213885a807f110c01f40d18c2e167c10c85be817b005c05e80d0814f094c05340ed81ee2262068c213135d02f61f78023002e179443481408133296c1d08b3880cf019c0934091949a0e845904023802e003c0114017802e17d400785f1012211b200bc0170112026407c822701a202f4110812b00822282068c089013203e411380171c26161c044809901f2089c00b8e1315be005c04c8e13011202f42f380f9044e03443488617215232c4313822101da1b6466382ff051e19548e892c081f3024400b80991c2611ca05ec0170132384c048800f08d9026604480f90132088409580bd015646a410640bd81f2022404c80bd041903e6044809901f2087c2f9809881f3088417086170712092c1269247055902f630b82210712093412582e106560ab204cc0910269005e00b85f10132003c23280172286022204cc0170be2026400b85f50112003c23683250bea003c8d589b2813302642f880168133005c2fa81a2802f022400b85f3017a026456f40bd802e17cc04486170bce0884348809925a603442c380bd02d642a40768cb105fe189c01e83c90a9a190c82284350e76093a01ec421007902f600b85f30112026405e88a1134102f6044822120ea35743448747017903468ae8228817b0df41bf8281022605e409b40998c2e02f200bc017001e02442368e19033902466ac8088802f022400b80910132088405bc12b19a5024604480170c2e088404880ab0e8e06142d740998be6005e04880170269024604880990be6083410f4099826a02460488089016e088404c85f319a502de048800f1995024604880890c320c8405b80bd8d2208841708389249a1ada05bce1b05350246048818b0be6153a044c089017a1aac56f8089017a003c23288b1011202f43558adf01a2022400780bd08ca1aac04d8089017a06d44508089001e02f42328615016e1aac658869706ae10842f3915d025e1cda068c0bd01a2022205ec0f9109a02240e680f9109a02f404482770c2a108408491f301f6457c91040bd811203e4426800f074a24da044c0f9017a02241ab8e1902bd042e13383a104dd03d60e381f2817b03e44268089017a042c0b880f502ea02f44c941758c2a0bdc210810902ea42ac8f9417587d606ac8f940b186aa02c207ac089017a03d4085ca4707422c6a07ac3ef01f205c407a810b0c1e1a445fa86b68217076426984210a16327c07d40f5817a02242ff40bd81f205c434880890bca02f442680f4817b386470986b1017a434c0d780dc81eb03d407c80890322386451a40f581f205c42f7808902ea0fcc70988ab0216160471480f482eb17bc70981d103b203d20b8c089001e049c07c8133801e386451f83a11625022607c81750be604cc0448adf02fe010629f8040811304cc0ba85f3011205fa0b5d29726562abc246408982ea17c40ba85e7011203e40ba8e19026622c45d5408981f23864099824f25a632c40d4818904523a0c31381bb1b3e05c43db83cb0f2209e40448351047a05aa0ddc13301f2386411492d31962093c70c8c7d0ac606ea0bac13302ea003c0ced317189905d6007813301f2386422c413381f204cc0ce884d0bce05d470989a0833b03e4099884d1c26003c4d94133826617c40e0413381f221340e085f3134217cc4c981330d7e) (ReplayFast.packedGroup 6 0x1dc00f807f0d621acc018803300f60c042f4825d0da2020c0478b8113da2e145c58b830c521a7c37b8661254a4cb437390eb0daa099422883b7027e157421c408f8d66007c03f803304ba1b4404186b10122023c65740918d66020c358823f1466023e1e9841481072d34502823f17ed01fe025913f019204040be407b8bde248c4c140778d661aac3b780fd000201e4491892d0d5603f4000807680f301e403d83a500120e2c5c4407b80f201fc000800915860e64580407980fe0004004807900f617b4047407b80fe0004004807900f6020c047c57313a9020e00085f315f200040418afb0c4e002456180910f66195417f8af7235624b2044c00907420e7a03cc07f00f6000400483a1071627b42f685f3170609245c08b8b1ab201e4442407f80fe023c004808907162d8a048c6270d46414c3bc8ddf06e20482047cadd011300243e740838be624e203fc009000601fc0f489ec80ff0e44004800303d2283a03dc07b15fe000c0008a2f074e30ea03dc00907162e1a03ccac3041229fa03bc3a502ad01c64ff838b13c900d61168219006901be04582e90c1101ae004818080d3090c8694067811e0254248405d801241da02ac2a71d29013e0f78239000643f2026c00924f1010602a87d1046900fe33d81f0807303a4315402981ae031419e4019803200a409c402da1f22832012c0db2571006e4e083911385005e081833c802b39148db401384be434a007c6bb0575002600980950022002400786910f922d4a004c0090026003c1e885e50012004c1e88015002e384c0cd40178012004c00a80c1019e032c0668e2301b90056009800f0be60f42004c013001e00242f280150002005a00ac5e7001d002600080130012005400bc01b075a082a00ac0150026030400c8009227e003c2f78e13002e185c6fc8078802f030406780cd0196388c00c802b004a207200ac01301820064004913f019e032c0668e23001e00b40158e251c3e005400b801b011a08c4012860f1c0e43841ec4025867208c4030401b901a0e944144017802600a400c80151c0204dc06780cb018203340048e231c4a44a41af80e30fd10056009800f0d220d8446340098026003c2f98009002a046c700827713410056009800f0052006400b80150279005e0078013002a4a8c3fc4015900e231a004c013001e00a400c80250026003c2f980091c02006c00980170d16003c2f980091c0200640609089100e13fc0078013019e033406080cb1c4a17cc00a8382804b04f409b88071c02231a00dc1251341005604982e10b760a0400a40098032030484480cd019e032c712854f0011005e0ad8012802b023c04980df034e20ca007c013001e005c00a88a2802f0e741d388490006207a00ac001001e004c42483a511e6005487288ce802b004c00c80c1001e0e8440f9089019e03340658e2501ba023c04980a104fa0a040d3882e8027006c03785e300260d241be801300060d2400a801716a61a0c340836900361acc07f806f0436009401c800100d20cdc37383f7025218b4222888721d611442dd8f5723ae1bb403284a70daa0b74045836f0bae1bdc20a84a907c606c494587568073063c29f8076804b004c00d801706922d4c03785e501fe00945f39208804b004c00d801706922d4c03780010bca01a400180ff2362178c19b86e700ba01ea00bc01b002a004c00b859b03aa2d4a00bc00f0026000c00b801b002a0d24020804d004a384c671401b8072004c0018069002a436c01f83490d66129c0008b5301fe013c2f7821b0d62006c4918537031e01dc29f89b106fa1ac435a8119217e0dfc20a90690dee1aec37a404f866e1ac432186d50dce1bdc02783e30829013e35886b3139e2a5c3138c74807f004c01c801503ee2d4a01cc01500260d24001800f00720da45a98059002e00942fd90e5003614dc1be86b51be237ac14c8011100a471a01cc03f0026000c007804100020094843804f0d72005400983490702146c01c80030d2a019c438837a809f004c01f80410d72004c001932100cd00fe00980030bf5005601f80150bc6005401f8013001e000c00b85e9004900560418013007e01bc1a4804106fa09542f2800323fa005434186f300220f2403884f8802b004c1a4803f00820df42ec85d7010601bc12a85e50b36005c34a92db022e28b404483c9000647f4034833706920dfc930930f1b8e01ac00a8c55009e358403f817308ae3f9a044c5bb16a5020e00b8013007e01bc1a4804106fa09542f2800323fa01a419b86950a9a46c43a883dd0dce083c03d4081969e2012037c00f0026000c00b806f23624c1a037c01307ee004c0078003002e009470c89a680d71b4c61e406984562d4a01fc03f00260d2400190db0106086c5a9406796a6004a020d0db002500fe0118012804b1c7c52c83a718dd008e1a4800302f6436c096814f16a5005e00080138046005c0098e1306ae213400780170026008c709806701120cac01291d91341009630b80410faa383c1fd85bb026e00bc04e40238046004c00b802506ae213400b8023004a0d5c044800f00ce185c3a3803f079215340358069001e019c2f1885b241e2232034c3570b76037c662403f801e019c34886170e8e178c35b80f70d0600fc03481f50b7613fc05d91d480d31a14091403f8d0a03ec0a68136804b))) (q (ReplayFast.packedGroup 6 0x19400885e5165100be0388a7100d62cbc00589db00ea2cac02f806502ca1e8c017405f80d62cbc00589db165601bc598807315ca01c403a8a7100be2b2c98a87910f6e4bba039c00b07c2066a038c06b165e01d430e862121a62cca005c06f166217b40048acb00e22ca40358b2f14e201d4595861f00e62ccc005807a80e701ac5958b2f00ea29c40398ae50fba01ee0328077854e24d2039c06f166201ac597807514e20f0c57b806502ca1e943c8800501a6439458f407180de17cc598406b80de2cc42fa800900d501be00492c280d7276c1ca8aca809b013401e4067804a4b8a032c06700ca2b5a033c003141200040048be5071e2d52032c00907162d5202ad29f192e01541ca8ac080c7189c0fc8d9d0ca501561d38c96807b00d402a803c80bb00d401ec001007901560018b310006079c01a4051a3724bdc08e404b80122d9c1d389f0808b00245bb839d074e2b440018a0080872b2400189f2807b00240788acf001203c4038403980720e2c1cc8395127a000c48b4039801225541d283ad1252000c485403780121d2c507403580e60172018d08700d500be3da92ee804f04ec09c80590e01007e6c28ffa802b453c05f8142801b14641b34005802a001415789971976000458880270c221854006801f19ce29a46748ce3147a08240178ceb0bda0144672402780022c44013802f19d5009e0138a3d00022c444cb8005055e22242f68ce7054e29a435885f50be6051c01b8ce2805f0e340048ba0804f00045888027074633aa013c005055e098c013899711120a9c02a8a69241e1b52013c001162200141018997055e009c6758889054e29a46fa81110552036c8aa40278002052200fccbb000a265c3088615001a339c6748ce3181600461818205057100160048015000a03ac67540059552265c65d8015000a1b7c6718d59147a00442f48ce90002081a008ccbb002a265c36e86df000a338c05586190022119c8a18ce70b2e33b46748147023e23b200acc4b002a00241c38ba0802b2c4400181e080171a8c1e9860c800f002c30b86830d661a04342801504c6088403b8011267a001c23d849705b222b40ae808503ca1b4497384690de21054073837118290056359800b0c2e0abc00a9105003e086415f85bb058a4cb466b849524ee119c85984c312821c148c486e925ce1b9c23486f70952011461080e4803f1acc00a910500161a1434086830c2e0abc03b841d121e4b9c36786d100c607fc23486ef008611ec87f8dc50de21bdc0d980ac802b1a048b4800b0c2e005416b81ff1b5d0056340800b0c2e16ec8e18015003e0b5466b84950cd629d485984ad12821bdc376802725ce1b5436885e1082a17141da8c02803f00c400590ab0c2e16ec157848d003e00d402590b32312119c97386d50dce1bc438291510da2126c0f58415076a06c4645401f8b76185c24690b308ce002c855861d0cda007c13d86e925ce1b54373841515761bc43829151076a06c4017401f8b76185c24690b308ce002c855804b0c3a1a042f09189224a1e1435992e70dce1bc438286d1003e19442e291a6806b05bc13d86f6805f1eb4037401f95760b8c378401581b20fe430b85bb2386002c01a80152156007c01883f3005d00c688c8010805f16ec855801f224a1e14359848d08ce101c017804b25ce1b5437384150d9a0f9c94a402f818a163c83e81c50e0a1b9c20a933f15761bc43668479093603bc896401f837a1a141bf8038802b036406b85bb0016185c16a8cd7092a19ac53a8467169e250437b84690e0a1ba497386d500ca12a402282e90cea1b340e8852680171a44055800500161374187905920b602940988681086e08ec06b80d902fa01dc15682210101002e05586170d22002c00a803d005e00cc018801f083a217c93286b70b1210343598e4d0a2100be005803d002a185c348802f099e4dca01ec005000608ac06a402f8156185c248803d01b6002c002802f04420094402810d00f500be033802f015600142ef807b8dc20172033c0ab0c2e12448b28067007a3a3c2108035213e098436c8161034100f630b8d4c802b002c0028e4501561a4482c801502f9002e2f78922800b1a44394800b0b76499474784ad000a075c8db85ef0135001600585bb1d1e02ac30b8d9509ba045492390e9018a359c42680048017002c055803d0c2e1a4435b86830d021a142ef823b216201dc0178ffb0341002e04a80c1019e380444584e1001501de348810f0b7d01ce001806a8073007c019807f00ee00e403980110da2018c32786810d621acc00f80310066119c859879d0e0a2aec88c84690cd6197c04386e70dee17848eb84150b8a28640b683f120d61bd2039c64f0d621ad4926825d0e9a096436a85c1082a0044373917b01ae0bec0458467238e475c37b866d0e0a134c032857d02da1bd201cc077003e01fc35886b3006200cc01c825d0e9a105400883ed0dce42cc3ce80fd005a2d7c1388abb0bca1b3c9a785cd053100e600f807f00ee1a0401880330da201ec03986ef0e1a42cc3ce87050bc21ba455d8455020e12b427086f30bfe16242a18151007101ce00f807f0da201ec373826b00221bdc36886810d62119c85987050bc21714039407b8d621acc0188033265a47148e5841500221b5487588d306e2114417a83b50dce09ac4f4407780f2) (q (ReplayFast.packedGroup 6 0x6c8dc801921622224345834d001600d40cc802506320692012c003004601346ea8667066d008e00189c680370dac1a781510185006600f8003000206fc01680090e02001470981c9093e00648dc800b006a2314029805b00263f1c1424013836e000c91d82a51baa006a006c00d002300040048005000600ba007c68709ea013a006c0010062363c1a590b10d660024009822f037e0044365800100060024005800f13d606fc008800d07ca0aea007c6b3069642c46c78013001208bc0df80110d9600340b98009032e06fc032834b045e003a008c01f0002008c95e8e1903bd003e7d18e9a801b002c1a590b10402000400481970d6600140148e9700ca011401280111d86011c879800d1d9a12ec0078eca804b007c00481971d760d2c359800500060d7476380251d86009c4fc85c5006e3b34021865f030612cc2a184e0804f007c00480030bca17a44fb8027154627ea014c02900a2058c7c080251f05004e27b8012805b1ac4359800b001200b420a401188a60042028c457002100de21a80108063000c0184027800600da011cd8f0046449a006c0270019009601380248027009c0094021804e0082027c0271165013601381fa8097009c85e4049804e3902023c02708110106013818c807f009c0f8403d801627d41c88a16803f007c02e4039804e1ada01ac02d057500be005802c8053118400840278d2a001a008c00b003e0042006c00d0891002e1ca800704c601740058263210e1514000804a8017002c00483a716d50096257800d0e39007e001800680170004003c00b0716007c0128399007a001c843854513ad007e005838b073200f400390870a8a14d400f85f500f217cc709807516262c3c58c861f00161a9c21a814501a61e643cf87a30f022a9c28a85590a2d007e005838b073200f42f68007210e151458a400b804a00240058029003e27d42f68bba803f002c01480250012421c2a289f10bda2e92005c0290016007c3478009004e0c2c4a6402780122e4200fc00b00521a3c013839d0012007c2f9802f12862db40ca8b64805f00a400490870a8a21344a4401f804a002400f400b8052009c0128009001600bc00fc01f109a242a017c39d001217cc0178035073a002401c8e1916cd00e67098009210e15145d68009150e00244a482272356075c540828b050e0824070402f8bea01e42f9839d001200e401790870a8a2ea201cc009006b2db4426894e805f189c34f8e13001201c402f86bd037200bc5a5885d10c22da41ea81f900ae018c60d8638805f384c0048d59109a246c02b894a801700a4013839d0012002c2f98b6b177201cc6ac8a828017009400540298072009c1d28035109a0132013c009125200240138035210e001c2a28ac6804f213400340258742098c00f8025004e075c003402787de007a012c39507420024494401f80120152009c5bb1b91001600480470026386434a86b100a2007c02c8365000a009445983bf0b660b1c0274025800a23dc028801f008e1a540098e131c321ac401f800311120cd42dc88711c62122451a400580a2007c02386950026384c70c86b1007e421c0018843000a222409485b90ae201040cf400580a2007c02c8013008e000c8fe8e13150e386484380050d2a1ac424f88b3027216cc33185fb049200bc2e792450091007e0098047000601448fe80011c26386400286b10e02009c71881cf003e019c012802921a601f417a808d013e09242148076803f004c02386b1004e38c4001805123fa007c70c80611469009e000800300a247f400f8005066e01840098003008e3864000802680a30db40238013210e210c7098a87216a399a017c5d512021b12013ca13072227c2011c1151872064c01340138012004a00fc00300d1004e009800300021b0a009c3a700060e44005c00913e900160df801f015e001400f871b008e17bc05784290026130c2f4908700161a543588e1300462a4c863805100f61b1200fc0470bde421c017801f00d601b4023802f210e000400284f700fd007e02385ef005e421c00085430a8210a4308801e805f004c2618047210e002c0008081001200ba040c0470bd2421c0008a93087a148422585430a82127c136406d950e01b40e5401f8cc6011c84386b1003e002403fc65904d901de0048047210e00be32c80491086077a009c0130d2a1ac444a4013808e17a4843800b0002000c03b86c91b4600240098247005e15040df8177009500be0df80470016421c03b85e90d92368c004824700021ac4017807b8b0a0122017c549005e077c02440778d92002402385ef210e000c358876d048e01dc21486630c22007c05c4077808e421c001876d09ee02e2039c0eb178217b45dd8073177e21cc44286bf178501ce07585f5178101c602f8dde80df0e44508406b8bd2008a032c1630dd500de01b8a1f0722019201bc03700cb00244fe4037871600044f1402f862202ca008c037000202244ea400b8bde0922003c00b005e001c8a18b2e800f01d40048005001600445948617160e001c8704011959600bc0758b310d1e004458f86a9160e002c30c87291c422ccc03283d301e5004601780eb00222cc202fc5950c4e1f7c3f087e30f1e1e4436d85a91cc2114c329402f95ca002468e4011a1ca0012005c077005e01bc5988a7100d62cbc00589db00ea) (ReplayFast.packedGroup 4 0x700120004002800300790016006800100120014001800b037e00b42dc80388017007c0078003006215140df802d1c62002c51a400f803e00147098003020a054400780c31b9a025a007c00500064344018801f0006384c00281bf005a007c0018545020a21c4278803e800b1c04002800300020024017801f1c2600240088701000a00040df8003001600d401d80c3001e1bfc00983ff002a123c03789ee8027000422480cf136a202a008c15123720d3c1b5400f803e00640018001001206fc38080050022421c2a2800b0bd200b401a80c3002e003c0e490b113721a2c02980210025003e00f81bf00121c0400280010006004484385450016030c00c85e9006a005c007802d21620664345868900421784385801a8033007c0078003000200240df8701000a00448438545001600b470980cd018e035c0a98035018606dc8588889035a066434585e102d20be41688024801f007c0018001001206fc3808005210e1514005802d1c264aac00c800f01ae054c01a80c300820b4400dcdd50045003e00182590092181c00e802b0066030c4da800e803300b4179804b0c0e0aea008c01f00121c040df8e1300321514514801102cd006600480010e020014001802f003e000c00081bf005a002438080051c26)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41839 : (runProg 6 (evenMask 217) (s41839,get4 s41839 0) p41839).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h45 h46 h64 h76 h94 h95 h100 h109 h116 h117 h123 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u48 := (R u62 (R u46 (R u45 Z2351 45) 46) 62)
  have u42 := (R u62 (R u46 (R u45 Z2354 45) 46) 62)
  have u38 := (R u62 (R u46 (R u45 Z2356 45) 46) 62)
  have u14 := (R u62 (R u46 (R u45 Z2358 45) 46) 62)
  have good : Claims4 f s41839 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4103 u14 14),(R Z7600 u95 95),(R u1 Z4 1)⟩,⟨Z864,Z5101,Z864,Z864⟩,⟨(R u65 Z1692 65),(R (R Z5535 u38 38) u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2718 u100 100) 116),Z6404,(R u116 (R Z2718 u100 100) 116),(R u116 (R Z2718 u100 100) 116)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z4360,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u116 Z1003 116),(R Z5212 u42 42),(R u116 Z1003 116),(R u116 Z1003 116)⟩,⟨Z1957,Z5650,Z1957,Z1957⟩,⟨(R u121 Z2958 121),Z6726,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4718 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1193,(R Z5361 u100 100),Z1193,Z1193⟩,⟨(R Z2188 u110 110),(R Z5786 u42 42),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3428,(R Z6850 u95 95),Z3428,Z3428⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z4998 u14 14) u100 100) u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z5448 u100 100),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R Z2453 u109 109),Z6080,(R Z2453 u109 109),(R Z2453 u109 109)⟩,⟨Z3722,Z7195,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4174 u117 117),(R Z7771 u95 95),(R u65 Z24 65)⟩,⟨Z903,Z5125,Z903,Z903⟩,⟨Z1755,Z5578,Z1755,Z1755⟩,⟨Z2827,Z6480,Z2827,Z2827⟩⟩,⟨⟨Z288,(R Z4430 u42 42),Z288,Z288⟩,⟨Z1051,(R (R Z5251 u48 48) u100 100),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R (R Z5688 u48 48) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3030 57),(R Z6755 u95 95),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4930 u14 14) u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1219,Z5384,Z1219,Z1219⟩,⟨Z2224,(R Z5846 u48 48),Z2224,Z2224⟩,⟨Z3517,Z6878,Z3517,Z3517⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5019 u14 14) u42 42),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1408 12) 28),(R (R Z5466 u42 42) u48 48),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨(R u121 Z2547 121),Z6160,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3801,Z7233,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4276 u42 42),Z7822,(R u1 Z40 1)⟩,⟨Z938,(R Z5152 u42 42),Z938,Z938⟩,⟨Z1802,(R (R Z5598 u38 38) u42 42),Z1802,Z1802⟩,⟨Z2869,(R Z6592 u95 95),Z2869,Z2869⟩⟩,⟨⟨(R u71 Z318 71),(R Z4506 u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨Z2024,(R (R (R Z5713 u38 38) u42 42) u117 117),Z2024,Z2024⟩,⟨(R (R Z3234 u61 61) u64 64),Z6785,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z493,(R Z4952 u14 14),Z493,Z493⟩,⟨Z1235,(R Z5412 u117 117),Z1235,Z1235⟩,⟨Z2271,(R Z5870 u117 117),Z2271,Z2271⟩,⟨Z3585,Z6898,Z3585,Z3585⟩⟩,⟨⟨(R u71 Z742 71),Z5058,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5492 u48 48),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2613,Z6236,Z2613,Z2613⟩,⟨Z3837,Z7289,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4319,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z5186,Z969,Z969⟩,⟨Z1831,Z5624,Z1831,Z1831⟩,⟨(R u116 Z2911 116),Z6676,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4654 u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1137 7),(R Z5342 u42 42),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u100 100),(R Z5759 u42 42),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3353,Z6806,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z4972 u14 14) u48 48),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u28 Z1302 28),Z5430,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2401,Z6012,Z2401,Z2401⟩,⟨Z3645,Z7038,Z3645,Z3645⟩⟩,⟨⟨(R Z809 u76 76),(R Z5084 u117 117),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1606,(R Z5510 u38 38),Z1606,Z1606⟩,⟨(R Z2665 u123 123),Z6308,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3883,(R Z7458 u95 95),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4116 u14 14),Z7605,(R u1 Z12 1)⟩,⟨Z882,(R Z5108 u48 48),Z882,Z882⟩,⟨(R u65 Z1700 65),(R Z5542 u42 42),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6424,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4367,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 Z1012 116),Z5221,(R u116 Z1012 116),(R u116 Z1012 116)⟩,⟨Z1966,(R (R Z5654 u38 38) u100 100),Z1966,Z1966⟩,⟨(R u121 Z2962 121),Z6736,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z387,(R Z4905 u14 14),Z387,Z387⟩,⟨Z1200,(R (R Z5369 u38 38) u117 117),Z1200,Z1200⟩,⟨Z2200,(R Z5797 u48 48),Z2200,Z2200⟩,⟨Z3469,(R Z6855 u95 95),Z3469,Z3469⟩⟩,⟨⟨Z646,(R (R (R Z5005 u14 14) u38 38) u48 48),Z646,Z646⟩,⟨(R u28 Z1396 28),(R Z5452 u100 100),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2498,Z6100,Z2498,Z2498⟩,⟨Z3756,Z7201,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4184,(R Z7778 u95 95),(R u65 Z28 65)⟩,⟨Z907,(R (R Z5131 u48 48) u100 100),Z907,Z907⟩,⟨(R Z1759 u100 100),(R Z5582 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2836,Z6504,Z2836,Z2836⟩⟩,⟨⟨Z292,Z4464,Z292,Z292⟩,⟨(R Z1073 u117 117),(R (R Z5270 u42 42) u48 48),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1996 7),(R Z5696 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z6759,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z472,(R Z4937 u14 14),Z472,Z472⟩,⟨Z1223,(R Z5397 u48 48),Z1223,Z1223⟩,⟨Z2233,(R Z5850 u48 48),Z2233,Z2233⟩,⟨Z3525,Z6885,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5037 u14 14) u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u28 Z1412 28),(R Z5470 u42 42),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6180,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3821,(R Z7258 u95 95),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4292,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z943,(R Z5156 u42 42),Z943,Z943⟩,⟨(R Z1813 u100 100),(R Z5608 u42 42),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2875 u117 117),Z6616,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4535 u38 38),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨(R Z2053 u38 38),(R (R Z5718 u38 38) u48 48),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3260 u95 95) u123 123) u128 128),Z6789,(R (R (R Z3260 u95 95) u123 123) u128 128),(R (R (R Z3260 u95 95) u123 123) u128 128)⟩⟩,⟨⟨Z535,(R (R Z4956 u14 14) u42 42),Z535,Z535⟩,⟨(R u121 Z1265 121),Z5417,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2290 u76 76) u100 100),Z5960,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3606,Z6905,Z3606,Z3606⟩⟩,⟨⟨Z758,(R Z5066 u48 48),Z758,Z758⟩,⟨Z1556,Z5496,Z1556,Z1556⟩,⟨(R Z2634 u52 52),Z6252,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3854,(R Z7367 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4328 u38 38),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5191,Z973,Z973⟩,⟨(R u45 Z1885 45),(R Z5635 u48 48),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2920,Z6700,Z2920,Z2920⟩⟩,⟨⟨(R u7 Z339 7),(R Z4666 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5347,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z5771 u42 42) u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z6811,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z557 12),(R Z4978 u14 14),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5434,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2432,Z6030,Z2432,Z2432⟩,⟨Z3661,Z7048,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),Z5088,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u28 Z1623 28),Z5516,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u116 Z2697 116),Z6328,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨(R Z4052 u14 14),Z7473,(R Z4052 u14 14),(R Z4052 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4132,Z7639,(R u1 Z16 1)⟩,⟨Z891,(R Z5116 u38 38),Z891,Z891⟩,⟨Z1706,Z5558,Z1706,Z1706⟩,⟨(R u126 Z2812 126),Z6440,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4396 u48 48),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1027,(R Z5231 u117 117),Z1027,Z1027⟩,⟨(R Z1974 u110 110),(R (R Z5663 u42 42) u100 100),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6741,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z410,(R (R Z4910 u14 14) u38 38),Z410,Z410⟩,⟨Z1206,(R (R Z5375 u42 42) u48 48),Z1206,Z1206⟩,⟨Z2210,Z5810,Z2210,Z2210⟩,⟨Z3493,Z6859,Z3493,Z3493⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z5009 u14 14) u38 38),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R (R Z5457 u38 38) u48 48),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6116,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3778,(R Z7206 u95 95),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4240 u117 117),(R Z7790 u95 95),(R u65 Z32 65)⟩,⟨Z911,(R Z5136 u100 100),Z911,Z911⟩,⟨(R Z1764 u100 100),(R (R Z5587 u38 38) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2849,Z6520,Z2849,Z2849⟩⟩,⟨⟨Z296,(R (R Z4474 u42 42) u100 100),Z296,Z296⟩,⟨Z1077,(R Z5276 u42 42),Z1077,Z1077⟩,⟨(R u71 Z2012 71),(R (R Z5702 u100 100) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6764,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z484,(R (R Z4942 u14 14) u42 42),Z484,Z484⟩,⟨Z1227,(R Z5401 u48 48),Z1227,Z1227⟩,⟨(R Z2240 u123 123),(R Z5858 u117 117),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3545,Z6889,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5041 u14 14) u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,Z5475,Z1447,Z1447⟩,⟨(R u116 Z2587 116),(R Z6200 u95 95),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3825,(R Z7262 u95 95),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4300 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z952,(R (R Z5174 u48 48) u117 117),Z952,Z952⟩,⟨Z1817,(R (R Z5613 u42 42) u117 117),Z1817,Z1817⟩,⟨Z2888,Z6636,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z327 71),(R Z4571 u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1123 u94 94),Z5326,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2059,(R (R Z5735 u38 38) u48 48),Z2059,Z2059⟩,⟨Z3321,Z6794,Z3321,Z3321⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4962 u14 14) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u121 Z1274 121),(R Z5421 u42 42),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5976,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3613,Z6933,Z3613,Z3613⟩⟩,⟨⟨Z794,Z5074,Z794,Z794⟩,⟨Z1565,Z5502,Z1565,Z1565⟩,⟨(R u116 Z2642 116),Z6272,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3861,Z7433,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4342 u48 48),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u28 Z981 28),(R Z5201 u48 48),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R Z1919 u109 109),Z5642,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2941 57),Z6716,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4675,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1158 71),Z5351,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u109 109),(R Z5776 u42 42),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3384,Z6818,Z3384,Z3384⟩⟩,⟨⟨(R u28 (R u12 Z562 12) 28),(R (R Z4984 u14 14) u48 48),(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨(R u28 Z1346 28),(R Z5439 u117 117),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2437,Z6044,Z2437,Z2437⟩,⟨Z3670,Z7147,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5092 u42 42),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5520,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2705 116),Z6348,(R u116 Z2705 116),(R u116 Z2705 116)⟩,⟨(R Z4064 u14 14),Z7495,(R Z4064 u14 14),(R Z4064 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4154,Z7668,(R u65 Z20 65)⟩,⟨Z897,Z5121,Z897,Z897⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5570 u48 48),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u126 Z2818 126),Z6464,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4408 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1044,(R Z5243 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R (R Z5670 u42 42) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z6750,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4921 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,(R Z5379 u42 42),Z1212,Z1212⟩,⟨Z2217,(R Z5841 u48 48),Z2217,Z2217⟩,⟨Z3501,Z6869,Z3501,Z3501⟩⟩,⟨⟨Z689,(R (R Z5015 u14 14) u42 42),Z689,Z689⟩,⟨(R u28 (R u12 Z1404 12) 28),(R Z5461 u38 38),(R u28 (R u12 Z1404 12) 28),(R u28 (R u12 Z1404 12) 28)⟩,⟨(R u57 Z2518 57),(R Z6136 u95 95),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3786,Z7222,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4264,Z7799,(R u1 Z36 1)⟩,⟨Z915,(R (R Z5144 u38 38) u117 117),Z915,Z915⟩,⟨Z1788,(R (R Z5594 u100 100) u117 117),Z1788,Z1788⟩,⟨Z2858,(R Z6576 u95 95),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4486 u48 48) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5296 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),(R (R Z5708 u38 38) u42 42),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3211,Z6779,Z3211,Z3211⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4948 u14 14) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1231,Z5407,Z1231,Z1231⟩,⟨(R u12 Z2251 12),Z5866,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3551,Z6894,Z3551,Z3551⟩⟩,⟨⟨(R u7 Z725 7),(R Z5050 u14 14),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5488 u48 48),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2599 116),Z6216,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3829,Z7273,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z964,Z5181,Z964,Z964⟩,⟨Z1823,(R Z5618 u48 48),Z1823,Z1823⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6656,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4595 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1128 u94 94),(R Z5336 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2076,(R (R Z5748 u38 38) u117 117),Z2076,Z2076⟩,⟨Z3328,Z6800,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z548 12),(R Z4966 u14 14),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1280 121),Z5426,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u45 Z2306 45),(R Z5996 u95 95),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3635,Z6978,Z3635,Z3635⟩⟩,⟨⟨Z804,Z5079,Z804,Z804⟩,⟨Z1574,Z5506,Z1574,Z1574⟩,⟨(R u116 Z2649 116),Z6292,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3875,Z7440,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z179,Z4352,Z179,Z179⟩,⟨Z997,Z5207,Z997,Z997⟩,⟨(R (R Z1923 u109 109) u117 117),Z5646,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6720,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4703,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),(R Z5357 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2183 u110 110),(R Z5782 u42 42),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3390,Z6828,Z3390,Z3390⟩⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R Z4990 u14 14),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨Z1358,(R (R Z5443 u38 38) u100 100),Z1358,Z1358⟩,⟨(R Z2449 u109 109),Z6060,(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3696,Z7185,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),Z5097,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1666 1),(R (R Z5528 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2714 116),(R Z6368 u95 95),(R u116 Z2714 116),(R u116 Z2714 116)⟩,⟨(R (R Z4084 u14 14) u42 42),(R Z7513 u95 95),(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4104 u14 14),(R Z7601 u95 95),(R u1 Z5 1)⟩,⟨Z875,Z5102,Z875,Z875⟩,⟨(R u65 Z1694 65),(R Z5537 u38 38),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6408,Z2735,Z2735⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z4362,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u116 Z1006 116),(R Z5215 u48 48),(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z1960,Z5651,Z1960,Z1960⟩,⟨(R u121 Z2959 121),Z6731,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4720 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1195,(R Z5362 u100 100),Z1195,Z1195⟩,⟨Z2189,(R Z5787 u42 42),Z2189,Z2189⟩,⟨Z3443,(R Z6851 u95 95),Z3443,Z3443⟩⟩,⟨⟨Z626,(R (R Z5000 u14 14) u100 100),Z626,Z626⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),(R Z5449 u100 100),(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨Z2485,Z6084,Z2485,Z2485⟩,⟨Z3735,Z7197,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4176 u117 117),(R Z7772 u95 95),(R u65 Z25 65)⟩,⟨Z904,Z5126,Z904,Z904⟩,⟨Z1756,Z5579,Z1756,Z1756⟩,⟨Z2828,Z6484,Z2828,Z2828⟩⟩,⟨⟨Z289,Z4448,Z289,Z289⟩,⟨Z1054,(R (R Z5258 u38 38) u42 42),Z1054,Z1054⟩,⟨(R u7 Z1992 7),(R (R (R Z5689 u48 48) u100 100) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3031 57),Z6756,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4933 u14 14) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,(R Z5386 u117 117),Z1220,Z1220⟩,⟨Z2226,(R (R Z5847 u48 48) u117 117),Z2226,Z2226⟩,⟨Z3519,Z6880,Z3519,Z3519⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5020 u14 14) u42 42),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1409 28),(R Z5467 u42 42),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u121 Z2548 121),Z6168,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3803,Z7235,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4280,Z7823,(R u1 Z41 1)⟩,⟨Z940,(R (R Z5153 u42 42) u117 117),Z940,Z940⟩,⟨Z1803,(R (R Z5601 u38 38) u48 48),Z1803,Z1803⟩,⟨(R Z2872 u117 117),(R Z6600 u95 95),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4508 u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,(R Z5315 u100 100),Z1106,Z1106⟩,⟨Z2030,(R (R Z5714 u38 38) u42 42),Z2030,Z2030⟩,⟨(R (R Z3235 u61 61) u64 64),Z6786,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4953 u14 14),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u57 Z1239 57),(R Z5413 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2274,(R Z5871 u117 117),Z2274,Z2274⟩,⟨Z3589,Z6900,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z746 71),Z5060,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5493 u48 48),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2629,Z6240,Z2629,Z2629⟩,⟨Z3839,Z7291,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4320,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z970,(R Z5188 u117 117),Z970,Z970⟩,⟨Z1833,(R Z5632 u48 48),Z1833,Z1833⟩,⟨Z2914,Z6680,Z2914,Z2914⟩⟩,⟨⟨(R u7 Z336 7),(R Z4655 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),(R (R Z5768 u42 42) u48 48),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3357,Z6807,Z3357,Z3357⟩⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z4975 u14 14) u117 117),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5431 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u45 Z2413 45),Z6016,(R u45 Z2413 45),(R u45 Z2413 45)⟩,⟨Z3647,Z7041,Z3647,Z3647⟩⟩,⟨⟨(R Z810 u76 76),Z5085,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u28 Z1611 28),(R Z5511 u42 42),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u116 Z2693 116),(R Z6316 u95 95),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3884,(R Z7460 u95 95),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4126,Z7607,(R u1 Z13 1)⟩,⟨Z885,(R Z5111 u117 117),Z885,Z885⟩,⟨(R u65 Z1701 65),(R (R Z5544 u42 42) u48 48),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6428,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4368,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 Z1015 116),Z5222,(R u116 Z1015 116),(R u116 Z1015 116)⟩,⟨Z1969,(R (R (R Z5656 u38 38) u48 48) u100 100),Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z6737,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4906 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5371 u38 38),Z1203,Z1203⟩,⟨Z2202,(R (R Z5798 u48 48) u117 117),Z2202,Z2202⟩,⟨Z3472,Z6856,Z3472,Z3472⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z5006 u14 14) u38 38),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u28 (R u12 Z1397 12) 28),(R Z5453 u100 100),(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6104,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3763,Z7202,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4197,(R Z7781 u95 95),(R u65 Z29 65)⟩,⟨Z908,(R Z5132 u100 100),Z908,Z908⟩,⟨(R Z1760 u100 100),(R Z5583 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2837,Z6508,Z2837,Z2837⟩⟩,⟨⟨Z293,Z4467,Z293,Z293⟩,⟨(R Z1074 u117 117),(R Z5271 u42 42),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z5698 u100 100) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨Z473,(R Z4939 u14 14),Z473,Z473⟩,⟨Z1224,(R Z5398 u48 48),Z1224,Z1224⟩,⟨(R Z2236 u123 123),(R Z5851 u48 48),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3527,Z6886,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u28 (R u12 Z1413 12) 28),(R Z5471 u42 42),(R u28 (R u12 Z1413 12) 28),(R u28 (R u12 Z1413 12) 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6184,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3822,(R Z7259 u95 95),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4294,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R Z5158 u48 48),Z945,Z945⟩,⟨(R Z1814 u100 100),(R (R Z5610 u42 42) u48 48),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2876,Z6620,Z2876,Z2876⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4562 u42 42) u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1115,(R Z5320 u48 48),Z1115,Z1115⟩,⟨(R (R Z2054 u38 38) u48 48),(R (R Z5732 u38 38) u48 48),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3317,Z6790,Z3317,Z3317⟩⟩,⟨⟨Z538,(R Z4957 u14 14),Z538,Z538⟩,⟨(R u121 Z1268 121),Z5418,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2291 u76 76),Z5964,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3609,Z6906,Z3609,Z3609⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5069 u117 117),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1557,Z5498,Z1557,Z1557⟩,⟨(R Z2635 u52 52),(R Z6260 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3858,Z7398,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4330 u42 42),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z975 28),Z5192,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u45 Z1888 45),(R Z5636 u48 48),(R u45 Z1888 45),(R u45 Z1888 45)⟩,⟨(R u116 Z2923 116),Z6708,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4668 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5348 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R (R Z5772 u42 42) u48 48),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨(R u28 (R u12 Z558 12) 28),(R (R Z4979 u14 14) u100 100),(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R Z1339 u94 94),(R Z5436 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2433,Z6032,Z2433,Z2433⟩,⟨Z3663,Z7049,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5089,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),(R Z5517 u117 117),(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,⟨(R u116 Z2699 116),Z6332,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨(R Z4056 u14 14),Z7489,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4140,(R Z7656 u95 95),(R u1 Z17 1)⟩,⟨Z892,(R Z5117 u42 42),Z892,Z892⟩,⟨Z1712,(R Z5566 u48 48),Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6448,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4402,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5234,Z1032,Z1032⟩,⟨(R Z1975 u110 110),(R (R (R Z5665 u42 42) u48 48) u100 100),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6743,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4911 u14 14) u42 42),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,(R Z5376 u42 42),Z1207,Z1207⟩,⟨Z2212,(R Z5838 u48 48),Z2212,Z2212⟩,⟨Z3496,Z6862,Z3496,Z3496⟩⟩,⟨⟨Z679,(R (R Z5010 u14 14) u38 38),Z679,Z679⟩,⟨(R u28 Z1401 28),(R Z5458 u38 38),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2507,Z6120,Z2507,Z2507⟩,⟨Z3780,Z7210,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4248,(R Z7791 u95 95),(R u65 Z33 65)⟩,⟨Z912,(R Z5137 u100 100),Z912,Z912⟩,⟨Z1765,(R (R Z5588 u42 42) u100 100),Z1765,Z1765⟩,⟨Z2850,Z6524,Z2850,Z2850⟩⟩,⟨⟨Z298,(R (R Z4476 u42 42) u100 100),Z298,Z298⟩,⟨Z1079,(R Z5278 u48 48),Z1079,Z1079⟩,⟨(R u71 Z2013 71),(R (R Z5704 u100 100) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6765,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z485,(R Z4943 u14 14),Z485,Z485⟩,⟨Z1228,(R Z5402 u48 48),Z1228,Z1228⟩,⟨(R Z2241 u123 123),(R Z5859 u117 117),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3546,Z6890,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z5045 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1458,Z5476,Z1458,Z1458⟩,⟨(R u116 Z2590 116),Z6204,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3826,(R Z7264 u95 95),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4304,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,(R Z5175 u48 48),Z956,Z956⟩,⟨Z1819,(R Z5614 u42 42),Z1819,Z1819⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6640,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4582 u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1124 u94 94),Z5327,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2070,(R (R Z5736 u38 38) u48 48),Z2070,Z2070⟩,⟨Z3322,Z6795,Z3322,Z3322⟩⟩,⟨⟨(R Z544 u76 76),(R Z4963 u14 14),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u121 Z1276 121),Z5422,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 (R u45 Z2297 45) 46),Z5980,(R u46 (R u45 Z2297 45) 46),(R u46 (R u45 Z2297 45) 46)⟩,⟨Z3620,(R Z6950 u95 95),Z3620,Z3620⟩⟩,⟨⟨Z798,Z5075,Z798,Z798⟩,⟨Z1566,(R Z5503 u117 117),Z1566,Z1566⟩,⟨(R u116 Z2643 116),Z6276,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3862,(R Z7435 u95 95),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z160,(R Z4344 u48 48),Z160,Z160⟩,⟨Z982,Z5203,Z982,Z982⟩,⟨(R Z1920 u117 117),(R Z5643 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2946 57),Z6717,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4688,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1161 71),(R (R Z5353 u42 42) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,(R Z5778 u42 42),Z2164,Z2164⟩,⟨Z3385,Z6821,Z3385,Z3385⟩⟩,⟨⟨(R u28 (R u12 Z563 12) 28),(R Z4985 u14 14),(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨(R u28 Z1347 28),Z5440,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2444,Z6048,Z2444,Z2444⟩,⟨Z3689,Z7153,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z847 65),Z5093,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R Z5521 u38 38) u100 100),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2707 116),Z6352,(R u116 Z2707 116),(R u116 Z2707 116)⟩,⟨(R Z4068 u14 14),Z7500,(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u48 48),Z7672,(R u65 Z21 65)⟩,⟨Z899,Z5122,Z899,Z899⟩,⟨Z1743,(R Z5571 u48 48),Z1743,Z1743⟩,⟨(R Z2821 u117 117),Z6468,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4416,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨(R u7 Z1984 7),(R (R Z5671 u42 42) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),Z6751,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4922 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1213,(R Z5380 u42 42),Z1213,Z1213⟩,⟨Z2219,(R Z5842 u48 48),Z2219,Z2219⟩,⟨Z3503,Z6874,Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5016 u14 14) u42 42),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1405 28),(R Z5462 u38 38),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u121 Z2535 121),Z6144,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3787,Z7223,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4266 u100 100),Z7808,(R u1 Z37 1)⟩,⟨Z916,(R Z5148 u42 42),Z916,Z916⟩,⟨Z1789,(R Z5595 u100 100),Z1789,Z1789⟩,⟨Z2859,(R Z6580 u95 95),Z2859,Z2859⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4488 u48 48) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5297 u48 48),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),(R (R (R Z5710 u38 38) u42 42) u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3231,Z6780,Z3231,Z3231⟩⟩,⟨⟨(R Z489 u76 76),(R Z4949 u14 14),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1232,(R Z5408 u117 117),Z1232,Z1232⟩,⟨(R u12 Z2252 12),Z5867,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3564,Z6895,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5051 u14 14) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5489 u48 48),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u116 Z2602 116),Z6220,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3830,Z7274,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4313,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z966,Z5182,Z966,Z966⟩,⟨Z1825,Z5620,Z1825,Z1825⟩,⟨(R u116 Z2905 116),Z6660,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z332 71),Z4603,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1129,Z5338,Z1129,Z1129⟩,⟨(R Z2077 u100 100),(R (R Z5754 u42 42) u48 48),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3335,Z6801,Z3335,Z3335⟩⟩,⟨⟨(R u28 (R u12 Z549 12) 28),(R (R Z4967 u14 14) u100 100),(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨Z1282,(R Z5427 u117 117),Z1282,Z1282⟩,⟨(R u45 Z2310 45),Z6000,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3641,(R Z6983 u95 95),Z3641,Z3641⟩⟩,⟨⟨(R Z805 u76 76),(R Z5081 u48 48),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1577,Z5507,Z1577,Z1577⟩,⟨Z2652,Z6296,Z2652,Z2652⟩,⟨Z3880,Z7443,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z4354 u117 117),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z999,Z5208,Z999,Z999⟩,⟨Z1951,(R Z5647 u117 117),Z1951,Z1951⟩,⟨(R u121 Z2951 121),(R Z6722 u95 95),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4706,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1174 71),(R Z5358 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2185 u110 110),(R (R Z5783 u42 42) u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3410,Z6838,Z3410,Z3410⟩⟩,⟨⟨Z599,(R (R (R Z4991 u14 14) u38 38) u100 100),Z599,Z599⟩,⟨Z1381,(R (R Z5444 u42 42) u100 100),Z1381,Z1381⟩,⟨(R Z2450 u109 109),(R Z6068 u95 95),(R Z2450 u109 109),(R Z2450 u109 109)⟩,⟨Z3716,Z7188,Z3716,Z3716⟩⟩,⟨⟨(R u65 Z854 65),(R Z5098 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1672 1),(R Z5529 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2715 u100 100) 116),Z6380,(R u116 (R Z2715 u100 100) 116),(R u116 (R Z2715 u100 100) 116)⟩,⟨(R Z4088 u14 14),Z7518,(R Z4088 u14 14),(R Z4088 u14 14)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4108 u14 14) u117 117),(R Z7602 u95 95),(R u1 Z6 1)⟩,⟨Z877,(R Z5103 u100 100),Z877,Z877⟩,⟨(R u65 Z1695 65),(R (R Z5538 u38 38) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2738,(R Z6416 u95 95),Z2738,Z2738⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4364,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨Z1008,Z5216,Z1008,Z1008⟩,⟨Z1962,Z5652,Z1962,Z1962⟩,⟨(R u121 Z2960 121),Z6733,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z369 71),Z4724,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1197,(R (R Z5363 u38 38) u42 42),Z1197,Z1197⟩,⟨Z2196,(R Z5788 u42 42),Z2196,Z2196⟩,⟨Z3445,(R Z6852 u95 95),Z3445,Z3445⟩⟩,⟨⟨Z628,(R (R (R Z5002 u14 14) u38 38) u42 42),Z628,Z628⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z5450 u100 100) u117 117),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z2487,Z6088,Z2487,Z2487⟩,⟨Z3738,Z7198,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4180,(R Z7775 u95 95),(R u65 Z26 65)⟩,⟨Z905,(R (R Z5127 u38 38) u100 100),Z905,Z905⟩,⟨Z1757,Z5580,Z1757,Z1757⟩,⟨Z2829,Z6492,Z2829,Z2829⟩⟩,⟨⟨Z290,(R Z4453 u117 117),Z290,Z290⟩,⟨Z1070,(R (R Z5261 u38 38) u48 48),Z1070,Z1070⟩,⟨(R u7 Z1993 7),(R (R Z5691 u48 48) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z6757,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z436,(R Z4934 u14 14),Z436,Z436⟩,⟨Z1221,Z5388,Z1221,Z1221⟩,⟨Z2228,(R (R Z5848 u48 48) u117 117),Z2228,Z2228⟩,⟨Z3521,Z6882,Z3521,Z3521⟩⟩,⟨⟨Z705,(R Z5027 u14 14),Z705,Z705⟩,⟨(R u28 (R u12 Z1410 12) 28),(R Z5468 u42 42),(R u28 (R u12 Z1410 12) 28),(R u28 (R u12 Z1410 12) 28)⟩,⟨(R Z2556 u117 117),Z6172,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3805,(R Z7239 u95 95),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4286 u48 48),Z7829,(R u1 Z42 1)⟩,⟨Z941,(R Z5154 u42 42),Z941,Z941⟩,⟨Z1805,(R Z5605 u38 38),Z1805,Z1805⟩,⟨(R Z2873 u117 117),Z6604,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4514 u38 38) u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5316 u38 38),Z1108,Z1108⟩,⟨(R (R Z2051 u38 38) u48 48),(R (R Z5715 u38 38) u42 42),(R (R Z2051 u38 38) u48 48),(R (R Z2051 u38 38) u48 48)⟩,⟨(R (R Z3258 u123 123) u128 128),Z6787,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4954 u14 14) u100 100),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u57 Z1242 57),(R Z5414 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2280,Z5872,Z2280,Z2280⟩,⟨Z3591,Z6902,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z749 71),(R Z5062 u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1498 u94 94),Z5494,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2632,Z6244,Z2632,Z2632⟩,⟨Z3840,(R Z7298 u95 95),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4322 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R Z5189 u117 117),Z971,Z971⟩,⟨Z1836,(R Z5633 u48 48),Z1836,Z1836⟩,⟨(R u116 Z2916 116),Z6688,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4660 u48 48) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5345 u48 48),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R Z5769 u42 42) u48 48),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨Z3359,(R Z6809 u95 95),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z555 12),(R Z4976 u14 14),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1322,(R Z5432 u38 38),Z1322,Z1322⟩,⟨(R u45 Z2417 45),Z6020,(R u45 Z2417 45),(R u45 Z2417 45)⟩,⟨Z3649,(R Z7044 u95 95),Z3649,Z3649⟩⟩,⟨⟨Z811,Z5086,Z811,Z811⟩,⟨(R u28 Z1612 28),(R Z5514 u48 48),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u116 Z2694 116),Z6320,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3885,Z7467,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4128,Z7613,(R u1 Z14 1)⟩,⟨Z887,Z5114,Z887,Z887⟩,⟨(R u65 Z1703 65),(R Z5548 u42 42),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6432,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4369,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5223 u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1971 u110 110),(R (R Z5661 u38 38) u100 100),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R u121 Z2964 121) u123 123),(R Z6739 u95 95),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4908 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1204,(R Z5372 u38 38),Z1204,Z1204⟩,⟨Z2206,(R Z5799 u48 48),Z2206,Z2206⟩,⟨Z3488,Z6857,Z3488,Z3488⟩⟩,⟨⟨(R Z649 u109 109),(R (R Z5007 u14 14) u38 38),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R u28 Z1398 28),(R (R Z5454 u38 38) u42 42),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6108,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3775,Z7203,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4201,(R Z7783 u95 95),(R u65 Z30 65)⟩,⟨Z909,(R (R Z5134 u100 100) u117 117),Z909,Z909⟩,⟨(R Z1761 u100 100),Z5585,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2839,Z6512,Z2839,Z2839⟩⟩,⟨⟨Z294,Z4468,Z294,Z294⟩,⟨(R Z1075 u117 117),(R Z5274 u42 42),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2007 71),(R Z5699 u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6761,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z476,(R (R Z4940 u14 14) u100 100),Z476,Z476⟩,⟨Z1225,(R (R Z5399 u48 48) u117 117),Z1225,Z1225⟩,⟨(R Z2238 u123 123),(R Z5852 u48 48),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3528,Z6887,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5039 u14 14) u48 48),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u28 (R u12 Z1414 12) 28),(R Z5472 u42 42),(R u28 (R u12 Z1414 12) 28),(R u28 (R u12 Z1414 12) 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6188,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3823,(R Z7260 u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4295,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z948,Z5159,Z948,Z948⟩,⟨(R Z1815 u100 100),(R Z5611 u42 42),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2877 u117 117),Z6628,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4564 u42 42) u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1118,(R Z5323 u117 117),Z1118,Z1118⟩,⟨(R Z2055 u48 48),(R (R Z5733 u38 38) u48 48),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3318,Z6792,Z3318,Z3318⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4959 u14 14) u48 48),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5419 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5968,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3610,Z6912,Z3610,Z3610⟩⟩,⟨⟨Z787,Z5071,Z787,Z787⟩,⟨Z1560,(R Z5499 u117 117),Z1560,Z1560⟩,⟨(R Z2638 u52 52),Z6264,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3859,Z7410,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4332 u42 42),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z976,Z5195,Z976,Z976⟩,⟨(R Z1894 u38 38),(R Z5637 u48 48),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2928 u128 128),Z6713,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4670 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1148 7),Z5349,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2123 121),(R (R Z5773 u42 42) u48 48),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z6813,Z3378,Z3378⟩⟩,⟨⟨(R u28 (R u12 Z560 12) 28),(R (R Z4980 u14 14) u38 38),(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5437,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2434,Z6036,Z2434,Z2434⟩,⟨Z3665,(R Z7073 u95 95),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),(R Z5090 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z5518,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2701 116),Z6336,(R u116 Z2701 116),(R u116 Z2701 116)⟩,⟨(R Z4060 u14 14),Z7490,(R Z4060 u14 14),(R Z4060 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4143 u100 100),(R Z7659 u95 95),(R u1 Z18 1)⟩,⟨Z894,Z5118,Z894,Z894⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5568 u48 48) u117 117),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨(R u126 Z2815 126),Z6452,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4404,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1034,(R Z5237 u42 42),Z1034,Z1034⟩,⟨(R Z1976 u110 110),(R (R (R Z5668 u42 42) u100 100) u117 117),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6744,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4914 u14 14) u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1209,(R Z5377 u42 42),Z1209,Z1209⟩,⟨Z2213,(R (R Z5839 u48 48) u117 117),Z2213,Z2213⟩,⟨Z3498,Z6864,Z3498,Z3498⟩⟩,⟨⟨Z680,(R (R Z5011 u14 14) u38 38),Z680,Z680⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z5459 u38 38),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨(R u57 Z2509 57),Z6124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3783,Z7212,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4254,(R Z7793 u95 95),(R u65 Z34 65)⟩,⟨Z913,(R (R Z5138 u38 38) u42 42),Z913,Z913⟩,⟨Z1773,(R (R Z5591 u48 48) u100 100),Z1773,Z1773⟩,⟨Z2851,Z6532,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z304 7),(R Z4478 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,(R Z5292 u48 48),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5706 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3197 126),(R Z6770 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,(R (R Z4945 u14 14) u48 48),Z486,Z486⟩,⟨Z1229,(R Z5404 u117 117),Z1229,Z1229⟩,⟨Z2242,Z5862,Z2242,Z2242⟩,⟨Z3547,(R Z6892 u95 95),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5047 u14 14) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,(R Z5477 u117 117),Z1461,Z1461⟩,⟨Z2596,Z6208,Z2596,Z2596⟩,⟨Z3827,Z7265,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4306,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,(R Z5176 u48 48),Z958,Z958⟩,⟨Z1820,(R Z5615 u42 42),Z1820,Z1820⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6644,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4584 u42 42),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1126 u94 94),(R Z5330 u42 42),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2071,(R (R Z5737 u38 38) u48 48),Z2071,Z2071⟩,⟨Z3325,Z6798,Z3325,Z3325⟩⟩,⟨⟨Z545,(R Z4964 u14 14),Z545,Z545⟩,⟨(R u121 Z1277 121),(R Z5424 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 (R u45 Z2299 45) 46),Z5984,(R u46 (R u45 Z2299 45) 46),(R u46 (R u45 Z2299 45) 46)⟩,⟨Z3632,Z6955,Z3632,Z3632⟩⟩,⟨⟨Z799,(R Z5076 u100 100),Z799,Z799⟩,⟨Z1568,(R Z5504 u117 117),Z1568,Z1568⟩,⟨(R u116 Z2645 116),Z6280,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3866,Z7436,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4348,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u28 Z984 28),(R Z5204 u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1921 u109 109) u117 117),Z5644,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2947 57),Z6718,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4695 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5354 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2166,(R (R Z5779 u42 42) u117 117),Z2166,Z2166⟩,⟨Z3386,Z6822,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z4987 u14 14) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 Z1349 28),Z5441,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2446,Z6052,Z2446,Z2446⟩,⟨Z3690,Z7173,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z849 65),(R Z5095 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1659,(R (R Z5522 u42 42) u100 100),Z1659,Z1659⟩,⟨(R u116 Z2710 116),Z6356,(R u116 Z2710 116),(R u116 Z2710 116)⟩,⟨(R (R Z4076 u14 14) u100 100),(R Z7503 u95 95),(R (R Z4076 u14 14) u100 100),(R (R Z4076 u14 14) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4164 u48 48),(R Z7701 u95 95),(R u65 Z22 65)⟩,⟨Z901,(R Z5123 u117 117),Z901,Z901⟩,⟨Z1744,Z5576,Z1744,Z1744⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨(R Z270 u38 38),(R Z4423 u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1047,Z5246,Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R (R Z5673 u48 48) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z6752,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4923 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1215,(R Z5381 u42 42),Z1215,Z1215⟩,⟨Z2220,(R Z5844 u48 48),Z2220,Z2220⟩,⟨Z3505,Z6875,Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R (R Z5017 u14 14) u42 42) u117 117),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u28 (R u12 Z1406 12) 28),(R Z5463 u38 38),(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨(R u121 Z2541 121),Z6148,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3789,Z7224,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4268 u100 100),Z7812,(R u1 Z38 1)⟩,⟨Z917,(R (R Z5150 u42 42) u48 48),Z917,Z917⟩,⟨Z1790,(R Z5596 u100 100),Z1790,Z1790⟩,⟨Z2860,(R Z6584 u95 95),Z2860,Z2860⟩⟩,⟨⟨(R u7 Z315 7),(R Z4495 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5309 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2022 71),(R (R Z5711 u38 38) u42 42),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6782,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4950 u14 14),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1233,Z5410,Z1233,Z1233⟩,⟨(R u12 Z2262 12),Z5868,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3568,Z6896,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5052 u14 14) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5490 u48 48) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2605,Z6224,Z2605,Z2605⟩,⟨Z3833,Z7284,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4317,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,(R Z5183 u117 117),Z967,Z967⟩,⟨Z1827,(R Z5621 u117 117),Z1827,Z1827⟩,⟨Z2908,Z6664,Z2908,Z2908⟩⟩,⟨⟨(R u71 Z333 71),Z4614,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1132 7),(R Z5340 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u100 100),(R (R Z5757 u42 42) u117 117),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3351,Z6803,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z551 12),(R (R Z4968 u14 14) u38 38),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1288,Z5428,Z1288,Z1288⟩,⟨(R u45 Z2313 45),Z6004,(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3642,Z6988,Z3642,Z3642⟩⟩,⟨⟨(R Z806 u76 76),Z5082,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1578,Z5508,Z1578,Z1578⟩,⟨Z2655,Z6300,Z2655,Z2655⟩,⟨Z3881,(R Z7456 u95 95),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4356 u117 117),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u116 Z1000 116),Z5209,(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z1953,(R Z5648 u117 117),Z1953,Z1953⟩,⟨(R u121 Z2952 121),Z6723,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4707,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1177 u95 95),(R (R Z5359 u100 100) u117 117),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2186,(R (R Z5784 u42 42) u117 117),Z2186,Z2186⟩,⟨Z3425,(R Z6848 u95 95),Z3425,Z3425⟩⟩,⟨⟨(R u45 Z615 45),(R (R (R Z4992 u14 14) u42 42) u100 100),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),(R Z5445 u100 100),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R Z2451 u109 109),Z6072,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3718,(R Z7193 u95 95),Z3718,Z3718⟩⟩,⟨⟨(R u65 Z856 65),Z5099,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1675 1),(R Z5530 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R Z2716 u100 100) 116),Z6392,(R u116 (R Z2716 u100 100) 116),(R u116 (R Z2716 u100 100) 116)⟩,⟨(R (R Z4096 u14 14) u48 48),(R Z7538 u95 95),(R (R Z4096 u14 14) u48 48),(R (R Z4096 u14 14) u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4112 u14 14),(R Z7604 u95 95),(R u1 Z7 1)⟩,⟨Z879,(R Z5105 u42 42),Z879,Z879⟩,⟨(R u65 Z1698 65),(R Z5541 u38 38),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6420,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4366,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 Z1009 116),(R Z5218 u117 117),(R u116 Z1009 116),(R u116 Z1009 116)⟩,⟨Z1963,(R (R (R Z5653 u38 38) u42 42) u100 100),Z1963,Z1963⟩,⟨(R u121 Z2961 121),Z6735,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4732,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1198,(R (R Z5366 u38 38) u48 48),Z1198,Z1198⟩,⟨Z2198,(R Z5796 u48 48),Z2198,Z2198⟩,⟨Z3447,(R Z6853 u95 95),Z3447,Z3447⟩⟩,⟨⟨Z631,(R (R Z5003 u14 14) u38 38),Z631,Z631⟩,⟨(R u28 Z1395 28),(R Z5451 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2489,Z6092,Z2489,Z2489⟩,⟨Z3754,Z7199,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4182,(R Z7777 u95 95),(R u65 Z27 65)⟩,⟨Z906,(R (R Z5128 u42 42) u100 100),Z906,Z906⟩,⟨Z1758,(R Z5581 u117 117),Z1758,Z1758⟩,⟨Z2830,(R Z6500 u95 95),Z2830,Z2830⟩⟩,⟨⟨Z291,Z4462,Z291,Z291⟩,⟨(R Z1072 u117 117),(R Z5268 u42 42),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1995 7),(R (R Z5692 u48 48) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),Z6758,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z440,(R Z4935 u14 14),Z440,Z440⟩,⟨Z1222,Z5389,Z1222,Z1222⟩,⟨Z2230,(R (R Z5849 u48 48) u117 117),Z2230,Z2230⟩,⟨Z3524,Z6884,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5036 u14 14) u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),(R (R Z5469 u42 42) u117 117),(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨Z2560,Z6176,Z2560,Z2560⟩,⟨Z3806,Z7247,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4288 u48 48),Z7831,(R u1 Z43 1)⟩,⟨Z942,(R Z5155 u42 42),Z942,Z942⟩,⟨Z1808,(R Z5606 u38 38),Z1808,Z1808⟩,⟨(R Z2874 u117 117),Z6612,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4528 u38 38) u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1109,(R Z5317 u42 42),Z1109,Z1109⟩,⟨(R (R Z2052 u38 38) u48 48),(R (R Z5716 u38 38) u42 42),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R Z3259 u95 95) u123 123) u128 128),Z6788,(R (R (R Z3259 u95 95) u123 123) u128 128),(R (R (R Z3259 u95 95) u123 123) u128 128)⟩⟩,⟨⟨Z519,(R (R Z4955 u14 14) u38 38),Z519,Z519⟩,⟨(R u57 Z1248 57),Z5415,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2289 u100 100),Z5956,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3594,Z6903,Z3594,Z3594⟩⟩,⟨⟨(R Z754 u95 95),(R Z5063 u42 42),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1554,(R Z5495 u117 117),Z1554,Z1554⟩,⟨Z2633,Z6248,Z2633,Z2633⟩,⟨Z3841,Z7329,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4323 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z972 28),Z5190,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1871,(R (R Z5634 u48 48) u117 117),Z1871,Z1871⟩,⟨(R u116 Z2917 116),Z6692,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4662 u48 48),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2112 121),(R (R (R Z5770 u42 42) u48 48) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨(R u28 (R u12 Z556 12) 28),(R Z4977 u14 14),(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5433 u42 42),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2426 u48 48),Z6028,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3651,Z7046,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z814 1),Z5087,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1614,Z5515,Z1614,Z1614⟩,⟨(R u116 Z2696 116),Z6324,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨(R Z3927 u100 100),Z7470,(R Z3927 u100 100),(R Z3927 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4130,(R Z7634 u95 95),(R u1 Z15 1)⟩,⟨Z888,(R Z5115 u100 100),Z888,Z888⟩,⟨(R u65 Z1704 65),(R Z5550 u42 42),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2809 126),Z6436,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4371,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5224 u38 38),Z1023,Z1023⟩,⟨(R Z1972 u110 110),(R (R Z5662 u38 38) u100 100),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6740,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4909 u14 14) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1205,(R Z5373 u42 42),Z1205,Z1205⟩,⟨Z2207,(R Z5800 u48 48),Z2207,Z2207⟩,⟨Z3489,Z6858,Z3489,Z3489⟩⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5008 u14 14) u38 38) u117 117),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u28 Z1399 28),(R Z5455 u38 38),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6112,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3776,Z7204,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4232,(R Z7787 u95 95),(R u65 Z31 65)⟩,⟨Z910,(R Z5135 u100 100),Z910,Z910⟩,⟨(R Z1762 u100 100),Z5586,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2848,Z6516,Z2848,Z2848⟩⟩,⟨⟨Z295,(R (R Z4472 u38 38) u100 100),Z295,Z295⟩,⟨Z1076,(R Z5275 u42 42),Z1076,Z1076⟩,⟨(R u71 Z2010 71),(R Z5701 u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3120 u92 92) u123 123) u128 128),Z6763,(R (R (R Z3120 u92 92) u123 123) u128 128),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩⟩,⟨⟨Z483,(R (R Z4941 u14 14) u38 38),Z483,Z483⟩,⟨Z1226,(R Z5400 u48 48),Z1226,Z1226⟩,⟨(R Z2239 u123 123),Z5855,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3534,Z6888,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5040 u14 14) u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u28 Z1416 28),(R Z5474 u48 48),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6192,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3824,(R Z7261 u95 95),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4298 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z950,(R Z5172 u48 48),Z950,Z950⟩,⟨(R Z1816 u100 100),(R Z5612 u42 42),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2878,Z6632,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z326 71),(R Z4568 u42 42),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1121,Z5325,Z1121,Z1121⟩,⟨Z2058,(R (R (R Z5734 u38 38) u48 48) u117 117),Z2058,Z2058⟩,⟨Z3319,Z6793,Z3319,Z3319⟩⟩,⟨⟨(R Z541 u76 76),(R Z4960 u14 14),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u121 Z1271 121),(R Z5420 u38 38),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5972,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3611,Z6920,Z3611,Z3611⟩⟩,⟨⟨Z788,Z5073,Z788,Z788⟩,⟨Z1563,Z5500,Z1563,Z1563⟩,⟨(R u116 Z2640 116),Z6268,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3860,Z7411,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z141,Z4334,Z141,Z141⟩,⟨(R u28 Z978 28),(R Z5198 u42 42),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1898,Z5641,Z1898,Z1898⟩,⟨(R u57 Z2939 57),Z6714,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4672 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1149 7),Z5350,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2125 121),(R (R Z5775 u42 42) u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3382,Z6817,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z4981 u14 14) u42 42),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1341,Z5438,Z1341,Z1341⟩,⟨Z2435,Z6040,Z2435,Z2435⟩,⟨Z3668,Z7145,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z843 65),(R Z5091 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z5519,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,⟨(R u116 Z2703 116),Z6340,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨(R Z4062 u14 14),(R Z7492 u95 95),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4144 u100 100),Z7662,(R u65 Z19 65)⟩,⟨Z895,(R Z5120 u48 48),Z895,Z895⟩,⟨(R Z1735 u38 38),(R Z5569 u48 48),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u126 Z2816 126),(R Z6460 u95 95),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z247,(R Z4406 u117 117),Z247,Z247⟩,⟨Z1038,Z5242,Z1038,Z1038⟩,⟨Z1977,(R (R Z5669 u42 42) u100 100),Z1977,Z1977⟩,⟨(R u57 Z3019 57),Z6749,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4919 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R (R Z5378 u42 42) u117 117),Z1210,Z1210⟩,⟨Z2214,(R Z5840 u48 48),Z2214,Z2214⟩,⟨Z3500,Z6865,Z3500,Z3500⟩⟩,⟨⟨Z683,(R (R (R Z5014 u14 14) u42 42) u48 48),Z683,Z683⟩,⟨(R u28 Z1403 28),(R (R Z5460 u38 38) u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u57 Z2512 57),Z6128,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3784,Z7220,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,Z4256,Z7798,Z35⟩,⟨Z914,(R (R Z5141 u38 38) u48 48),Z914,Z914⟩,⟨Z1787,(R Z5592 u100 100),Z1787,Z1787⟩,⟨Z2856,(R Z6572 u95 95),Z2856,Z2856⟩⟩,⟨⟨(R u7 Z305 7),(R Z4480 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1088,(R Z5295 u48 48),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5707 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6774,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4946 u14 14),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1230,Z5406,Z1230,Z1230⟩,⟨Z2250,(R Z5864 u117 117),Z2250,Z2250⟩,⟨Z3550,Z6893,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R Z5049 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,Z5480,Z1464,Z1464⟩,⟨(R u116 Z2598 116),Z6212,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3828,Z7267,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4308,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,(R Z5177 u48 48),Z961,Z961⟩,⟨Z1822,(R Z5616 u42 42),Z1822,Z1822⟩,⟨(R (R Z2902 u54 54) u64 64),Z6652,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4594 u48 48),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R Z5333 u48 48),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2072,(R Z5746 u38 38),Z2072,Z2072⟩,⟨Z3326,Z6799,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z547 12),(R Z4965 u14 14),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u121 Z1279 121),Z5425,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u46 (R u45 Z2304 45) 46),Z5988,(R u46 (R u45 Z2304 45) 46),(R u46 (R u45 Z2304 45) 46)⟩,⟨Z3633,(R Z6973 u95 95),Z3633,Z3633⟩⟩,⟨⟨Z800,(R Z5078 u42 42),Z800,Z800⟩,⟨Z1569,(R Z5505 u117 117),Z1569,Z1569⟩,⟨(R u116 Z2646 116),Z6284,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3868,Z7437,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z164,Z4350,Z164,Z164⟩,⟨(R u28 Z987 28),Z5206,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5645,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6719,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4699,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1167 71),(R (R Z5356 u48 48) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,(R Z5780 u42 42),Z2177,Z2177⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R Z4989 u14 14),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1350 28),Z5442,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R Z2448 u109 109),Z6056,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3691,(R Z7179 u95 95),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z851 65),Z5096,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1663 1),(R Z5527 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6360,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨(R (R Z4082 u14 14) u42 42),Z7508,(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4168,(R Z7769 u95 95),(R u65 Z23 65)⟩,⟨Z902,Z5124,Z902,Z902⟩,⟨Z1746,(R Z5577 u117 117),Z1746,Z1746⟩,⟨Z2826,Z6476,Z2826,Z2826⟩⟩,⟨⟨Z287,(R Z4424 u100 100),Z287,Z287⟩,⟨Z1049,(R (R Z5248 u42 42) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1987 7),(R (R Z5687 u48 48) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3029 57),Z6753,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4927 u14 14) u42 42),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,(R Z5383 u48 48),Z1217,Z1217⟩,⟨Z2222,(R Z5845 u48 48),Z2222,Z2222⟩,⟨Z3506,Z6877,Z3506,Z3506⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5018 u14 14) u42 42),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1407 28),(R Z5464 u42 42),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u121 Z2542 121),Z6152,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3791,Z7227,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4274 u42 42),Z7814,(R u1 Z39 1)⟩,⟨Z926,(R Z5151 u42 42),Z926,Z926⟩,⟨Z1791,(R Z5597 u100 100),Z1791,Z1791⟩,⟨Z2868,(R Z6588 u95 95),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4500 u100 100) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,Z5310,Z1103,Z1103⟩,⟨(R u71 Z2023 71),(R (R Z5712 u38 38) u42 42),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6784 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z492 u76 76),(R Z4951 u14 14),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1234,Z5411,Z1234,Z1234⟩,⟨Z2269,(R Z5869 u117 117),Z2269,Z2269⟩,⟨Z3583,Z6897,Z3583,Z3583⟩⟩,⟨⟨(R u71 Z740 71),(R Z5055 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5491 u48 48),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2611,Z6232,Z2611,Z2611⟩,⟨Z3835,Z7286,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4318,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z968,Z5184,Z968,Z968⟩,⟨Z1829,Z5623,Z1829,Z1829⟩,⟨(R u116 Z2910 116),Z6672,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z334,(R Z4650 u48 48),Z334,Z334⟩,⟨(R u7 Z1135 7),(R Z5341 u38 38),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u100 100),(R Z5758 u42 42),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3352,Z6805,Z3352,Z3352⟩⟩,⟨⟨(R u28 (R u12 Z552 12) 28),(R (R Z4969 u14 14) u42 42),(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u28 Z1290 28),Z5429,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R (R u45 Z2321 45) u61 61),Z6008,(R (R u45 Z2321 45) u61 61),(R (R u45 Z2321 45) u61 61)⟩,⟨Z3644,(R Z7008 u95 95),Z3644,Z3644⟩⟩,⟨⟨(R Z807 u76 76),Z5083,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1579,(R Z5509 u100 100),Z1579,Z1579⟩,⟨Z2658,Z6304,Z2658,Z2658⟩,⟨Z3882,(R Z7457 u95 95),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4358,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1002,(R Z5210 u100 100),Z1002,Z1002⟩,⟨Z1954,(R Z5649 u117 117),Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z6724,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4716 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1182,(R Z5360 u100 100),Z1182,Z1182⟩,⟨(R Z2187 u110 110),(R (R Z5785 u42 42) u117 117),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3427,(R Z6849 u95 95),Z3427,Z3427⟩⟩,⟨⟨(R u45 Z618 45),(R (R (R Z4995 u14 14) u48 48) u100 100),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R Z5447 u48 48) u100 100),(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨Z2452,Z6076,Z2452,Z2452⟩,⟨Z3719,Z7194,Z3719,Z3719⟩⟩,⟨⟨Z859,Z5100,Z859,Z859⟩,⟨(R u65 Z1689 65),(R Z5531 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2717 u100 100) 116),Z6400,(R u116 (R Z2717 u100 100) 116),(R u116 (R Z2717 u100 100) 116)⟩,⟨(R Z4100 u14 14),(R Z7598 u95 95),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41839 ok41839)
