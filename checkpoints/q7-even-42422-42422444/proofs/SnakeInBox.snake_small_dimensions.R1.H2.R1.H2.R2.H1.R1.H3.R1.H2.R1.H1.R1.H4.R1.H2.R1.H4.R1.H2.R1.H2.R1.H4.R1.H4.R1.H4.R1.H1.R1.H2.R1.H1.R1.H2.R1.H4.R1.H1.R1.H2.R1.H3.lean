import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s36328 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 963869285364187188) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 9371810772940340330536) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893214411) (lf 1008911877701107776) (lf 13893214411) (lf 13893214411)) (node (lf 15772475599) (lf 6272613637970259607564) (lf 15772475599) (lf 15772475599))) (node (node (lf 81000833945388945089052676) (lf 123154631229524) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 129205167038635) (lf 94564711563308) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670224) (lf 1008923970986836054) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1693419988264484952) (lf 8560081975002093977638) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 46732801122309) (lf 7527046286976412385308) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 8855401024664405458996) (lf 12148170899) (lf 12148170899)) (node (lf 630813) (lf 1103509461450686476) (lf 630813) (lf 630813)) (lf 3227961)) (node (node (lf 2214846491) (lf 8855401011470265925660) (lf 2214846491) (lf 2214846491)) (node (lf 12953460897) (lf 100063612010550) (lf 12953460897) (lf 12953460897)) (node (lf 15638257863) (lf 1103509466014089296) (lf 15638257863) (lf 15638257863)) (lf 3359103))) (node (node (node (lf 1335443) (lf 864791188308672523) (lf 1335443) (lf 1335443)) (node (lf 127005875298467) (lf 8634085125178692206632) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323595) (lf 1035940071327039564) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177937) (lf 8560036929110215540756) (lf 16175177937) (lf 16175177937))) (node (node (lf 385055) (lf 1035945571099918422) (lf 385055) (lf 385055)) (node (lf 1351106279510409228) (lf 1080958476622889004) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1761367) (lf 1080987063388242016) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 7969885246033140170794) (lf 3178761) (lf 3178761))) (node (node (lf 14429642899) (lf 8486313007608072929308) (lf 14429642899) (lf 14429642899)) (node (lf 1499191) (lf 8855491096656953032756) (lf 1499191) (lf 1499191)) (node (lf 14967038111) (lf 1103472079396962336) (lf 14967038111) (lf 14967038111)) (lf 3342667)) (node (node (lf 10625612834976808796176) (lf 8855491083462813499420) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5704884293) (lf 8855355991966666555450) (lf 5704884293) (lf 5704884293)) (node (lf 66528037642343) (lf 5903651732698609958920) (lf 66528037642343) (lf 66528037642343)) (lf 1008892087766876188))) (node (node (node (lf 10000375941) (lf 864793392096739386) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 810742496564248620) (lf 57727112241161) (lf 57727112241161)) (node (lf 6376005711) (lf 9371981929517390020684) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 8560262110191096102934) (lf 2007267) (lf 2007267))) (node (node (lf 2214731785) (lf 131950455947364) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 837768494790950964) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061571270) (lf 1080990362460094566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3211543) (lf 7969930296323065118788) (lf 3211543) (lf 3211543))) (node (node (lf 14563942537) (lf 837755298235498524) (lf 14563942537) (lf 14563942537)) (node (lf 8120705065) (lf 8855301946572114755638) (lf 8120705065) (lf 8120705065)) (node (lf 123709958062240) (lf 1103489671985922086) (lf 123709958062240) (lf 123709958062240)) (lf 3457381)) (node (node (lf 123708011454621) (lf 8264952085320225423400) (lf 123708011454621) (lf 123708011454621)) (node (lf 963883583311200390) (lf 1035930176930496570) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 132506789404841) (lf 7674593206973476683784) (lf 132506789404841) (lf 132506789404841)) (lf 864783491727163403))) (node (node (node (lf 9740061023700435124228) (lf 1035933476472012864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 128104447402121) (lf 8264979109117012951084) (lf 128104447402121) (lf 128104447402121)) (node (lf 6510223437) (lf 1144037459110920276) (lf 6510223437) (lf 6510223437)) (node (lf 8523800679) (lf 7231871364596804927524) (lf 8523800679) (lf 8523800679))) (node (node (lf 7674638256168252833928) (lf 6346436651858344083484) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751733905) (lf 8633995059783214399540) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967257) (lf 1103492968507588616) (lf 8120967257) (lf 8120967257)) (lf 3375405)) (node (node (lf 18143888236565) (lf 8486421093999130017820) (lf 18143888236565) (lf 18143888236565)) (node (lf 17114341563) (lf 8265105215404137693238) (lf 17114341563) (lf 17114341563)) (node (lf 55531981545509) (lf 1103490773510832196) (lf 55531981545509) (lf 55531981545509)) (lf 3457393)) (node (node (lf 15235080355) (lf 9371765736944066543656) (lf 15235080355) (lf 15235080355)) (node (lf 7047094341) (lf 1035933474257272896) (lf 7047094341) (lf 7047094341)) (node (lf 129207851638955) (lf 8191246156226359771144) (lf 129207851638955) (lf 129207851638955)) (lf 94567060373548)))) (node (node (node (node (lf 1106053) (lf 98962757812235) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 918826691014000680) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15772262603) (lf 1080969471202197568) (lf 15772262603) (lf 15772262603)) (node (lf 131957100691662) (lf 7969759128750899150860) (lf 131957100691662) (lf 131957100691662))) (node (node (lf 112710479126669) (lf 126453166162004) (lf 112710479126669) (lf 112710479126669)) (node (lf 1053944578930204810) (lf 1144008871808499756) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761491) (lf 117655798054998) (lf 1761491) (lf 1761491)) (node (lf 210015244697694) (lf 8560172046994641551398) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 99516339626131) (lf 8486276978811053899804) (lf 99516339626131) (lf 99516339626131)) (node (lf 12550824099) (lf 8486511179185817124916) (lf 12550824099) (lf 12550824099)) (node (lf 69825364418591) (lf 1103490770289606676) (lf 69825364418591) (lf 69825364418591)) (lf 3391803)) (node (node (lf 6375596055) (lf 8486511165991677591580) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9371981917422762115126) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 5534653800828964536328) (lf 15504007335) (lf 15504007335)) (lf 3473791))) (node (node (node (lf 872488965) (lf 963870385144250422) (lf 872488965) (lf 872488965)) (node (lf 1035927981128999046) (lf 1053934678895788072) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 130305886871693) (lf 1144026463994544204) (lf 130305886871693) (lf 130305886871693)) (node (lf 16174948529) (lf 7231862349700968775702) (lf 16174948529) (lf 16174948529))) (node (node (lf 1302673) (lf 117657073287254) (lf 1302673) (lf 1302673)) (node (lf 95119232770189) (lf 819754093865517108) (lf 95119232770189) (lf 95119232770189)) (node (lf 47834326425623) (lf 1035951067651424352) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 7305793455477668479024) (lf 3293449) (lf 3293449))) (node (node (lf 118209782145171) (lf 9371756723147742019612) (lf 118209782145171) (lf 118209782145171)) (node (lf 12282290327) (lf 9372026952319524274228) (lf 12282290327) (lf 12282290327)) (node (lf 140202699579551) (lf 1103500666699710496) (lf 140202699579551) (lf 140202699579551)) (lf 3424597)) (node (node (lf 10625756967207516209168) (lf 1144000075715772444) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 13691822274) (lf 102261292957754) (lf 13691822274) (lf 13691822274)) (node (lf 66527500754985) (lf 7305631303900850290696) (lf 66527500754985) (lf 66527500754985)) (lf 1053928083772227612))) (node (node (node (lf 13221666949) (lf 102262634921995) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 8486313016404165951532) (lf 2751766537) (lf 2751766537)) (node (lf 14027448523) (lf 1008923970718318676) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 8560172040397571784730) (lf 2023635) (lf 2023635))) (node (node (lf 5436088337) (lf 9329115236) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 8265006135112823734324) (lf 35737416605737) (lf 35737416605737)) (node (lf 9076798002144061472918) (lf 1144046255204139120) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326231) (lf 7969930297422576746566) (lf 3326231) (lf 3326231))) (node (node (lf 118757323341960) (lf 7527136358968959959068) (lf 118757323341960) (lf 118757323341960)) (node (lf 1405189058732654632) (lf 8265060179407863906358) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1859683) (lf 1103509463195516966) (lf 1859683) (lf 1859683)) (lf 3408231)) (node (node (lf 123708011454609) (lf 8855247895680004816936) (lf 123708011454609) (lf 123708011454609)) (node (lf 8486466157489704943750) (lf 1080966173204283450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 7674611221371986198536) (lf 131957033582760) (lf 131957033582760)) (lf 1008898684568207400))) (node (node (node (lf 1138699) (lf 105562176946240) (lf 1138699) (lf 1138699)) (node (lf 128104984289417) (lf 8633941012189639344172) (lf 128104984289417) (lf 128104984289417)) (node (lf 101553901350691461298487312) (lf 8053882964) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 8560054952304818077732) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 7527028272577902870556) (lf 10134659219) (lf 10134659219)) (node (lf 864788446778294416) (lf 963869282075836468) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14966939803) (lf 1103509461182251016) (lf 14966939803) (lf 14966939803)) (lf 3522861)) (node (node (lf 18143888187405) (lf 9371864809538799108124) (lf 18143888187405) (lf 18143888187405)) (node (lf 12550856863) (lf 8855401025763917086774) (lf 12550856863) (lf 12550856863)) (node (lf 13134550210374361710628) (lf 1103503967650562116) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3424627)) (node (node (lf 1351717) (lf 837761896379007016) (lf 1351717) (lf 1351717)) (node (lf 7046995977) (lf 1144019866924777536) (lf 7046995977) (lf 7046995977)) (node (lf 15906726061) (lf 8560262102494514708488) (lf 15906726061) (lf 15906726061)) (lf 94567329103916)))) (node (node (node (node (lf 1597573) (lf 1053941278180196404) (lf 1597573) (lf 1597573)) (node (lf 30239724216359) (lf 1053934678895657000) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634004080183119200394) (lf 1035933475465379904) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 112711552835717) (lf 8053751815) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131685) (lf 1008900881242652716) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728659) (lf 1035945570093285462) (lf 1728659) (lf 1728659)) (node (lf 2089207) (lf 8560226090190170095654) (lf 2089207) (lf 2089207))) (node (node (lf 99516339626117) (lf 6715425576528734748700) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187605) (lf 9371954894725486215220) (lf 3557187605) (lf 3557187605)) (node (lf 17114603743) (lf 1103478675795738646) (lf 17114603743) (lf 17114603743)) (lf 3350935)) (node (node (lf 14966595743) (lf 9371954881531346681884) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 1080963974181027894) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959)) (lf 819740903148535836))) (node (node (node (lf 1409392645) (lf 1035927978913873974) (lf 1409392645) (lf 1409392645)) (node (lf 2751782949) (lf 8855473075661373751336) (lf 2751782949) (lf 2751782949)) (node (lf 130305886822541) (lf 8486511192379956658252) (lf 130305886822541) (lf 130305886822541)) (node (lf 132506789224625) (lf 7453367393773962166294) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1302663) (lf 123154631262304) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 8486322028001467220020) (lf 130304007577741) (lf 130304007577741)) (node (lf 103367511405016791359471638) (lf 9372026976508780085344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162383) (lf 7674737344151785357360) (lf 3162383) (lf 3162383))) (node (node (lf 10134659209) (lf 7896026204447548293148) (lf 10134659209) (lf 10134659209)) (node (lf 3691421737) (lf 837769594302578742) (lf 3691421737) (lf 3691421737)) (node (lf 53332690018337) (lf 1103478676735262756) (lf 53332690018337) (lf 53332690018337)) (lf 3490135)) (node (node (lf 12953329823) (lf 774711501595705384) (lf 12953329823) (lf 12953329823)) (node (lf 112163408068740) (lf 963872581550260282) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129454227497) (lf 6493992579054663139336) (lf 62129454227497) (lf 62129454227497)) (lf 85769960259595))) (node (node (node (lf 188423) (lf 105562176651328) (lf 188423) (lf 188423)) (node (lf 7046832169) (lf 819749695819005996) (lf 7046832169) (lf 7046832169)) (node (lf 13893198023) (lf 1080981565829988436) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 8560036935707285307424) (lf 1728691) (lf 1728691))) (node (node (lf 11879456909) (lf 1144040758250029158) (lf 11879456909) (lf 11879456909)) (node (lf 91880723694654925561987088) (lf 8855301945472603127860) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5973401685) (lf 1103466580228128776) (lf 5973401685) (lf 5973401685)) (node (lf 3277089) (lf 8560262142076933308496) (lf 3277089) (lf 3277089))) (node (node (lf 10671595675) (lf 864776897073512476) (lf 10671595675) (lf 10671595675)) (node (lf 1414162721943142426) (lf 963870381587464246) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806307) (lf 1103500667370799146) (lf 6778806307) (lf 6778806307)) (lf 3391851)) (node (node (lf 2885984291) (lf 7527091329569755938856) (lf 2885984291) (lf 2885984291)) (node (lf 4765294601) (lf 918839883811356736) (lf 4765294601) (lf 4765294601)) (node (lf 199018786078762) (lf 7969786148149640167432) (lf 199018786078762) (lf 199018786078762)) (lf 92368037412904))) (node (node (node (lf 614411) (lf 112159514853452) (lf 614411) (lf 614411)) (node (lf 1044931881915957384) (lf 7896125292435443646508) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353741) (lf 126451891093588) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927))) (node (node (lf 12013723795) (lf 756690506016423964) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564830864) (lf 1053941275965423668) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 14899822746) (lf 1103472078054785036) (lf 14899822746) (lf 14899822746)) (lf 3309873)) (node (node (lf 86322065875085) (lf 1035913683047972892) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565600006302) (lf 8486511180285328752694) (lf 105565600006302) (lf 105565600006302)) (node (lf 57731273482311) (lf 1103500669249847366) (lf 57731273482311) (lf 57731273482311)) (lf 3375481)) (node (node (lf 55528894341157) (lf 864783493069537320) (lf 55528894341157) (lf 55528894341157)) (node (lf 7047159817) (lf 8634040102376557953088) (lf 7047159817) (lf 7047159817)) (node (lf 1080994218401956012) (lf 7231799293808627335180) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 819754097556504628)))) (node (node (node (node (lf 1597575) (lf 98964099989515) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952419553286) (lf 963862685945610280) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1080969471739166784) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723467824) (lf 6272586620770541846548) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7527046280383705464964) (lf 139647037456468) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1351106279510458404) (lf 94566053871660) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973385237) (lf 9372026971011221946454) (lf 5973385237) (lf 5973385237)) (node (lf 3293443) (lf 8560081977201117233194) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044682629126) (lf 810733700471226396) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 134152566751396) (lf 1144013269855141940) (lf 134152566751396) (lf 134152566751396)) (node (lf 123710025162911) (lf 1103500666028621846) (lf 123710025162911) (lf 123710025162911)) (lf 3457353)) (node (node (lf 1302679) (lf 1144000075715608604) (lf 1302679) (lf 1302679)) (node (lf 14161633475) (lf 8265006138411358617658) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243941) (lf 7305586267904576503816) (lf 62129454243941) (lf 62129454243941)) (lf 85770967351324))) (node (node (node (lf 9463472261) (lf 100064618807350) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 9372026945722454507560) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062962225558880396) (lf 1035940071327170636) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 811091) (lf 7674737329858134196246) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 1080987064931844192) (lf 1187857) (lf 1187857)) (node (lf 1062946280693907596) (lf 9371765743541136310324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 135804250415303) (lf 128650914381924) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 7674737355146901635140) (lf 3326223) (lf 3326223))) (node (node (lf 14563860617) (lf 8855256896282189807644) (lf 14563860617) (lf 14563860617)) (node (lf 8120623145) (lf 8265006136212335362102) (lf 8120623145) (lf 8120623145)) (node (lf 123710025179297) (lf 1103500666968145956) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 12953329821) (lf 7084360464600666636328) (lf 12953329821) (lf 12953329821)) (node (lf 118211393151171) (lf 1008908579166224442) (lf 118211393151171) (lf 118211393151171)) (node (lf 8121098345) (lf 8560027915313891016712) (lf 8121098345) (lf 8121098345)) (lf 810740301231980584))) (node (node (node (lf 1237127) (lf 1008911878707740736) (lf 1237127) (lf 1237127)) (node (lf 92919941079177) (lf 8855256905078282829868) (lf 92919941079177) (lf 92919941079177)) (node (lf 1695943) (lf 1035951066443415636) (lf 1695943) (lf 1695943)) (node (lf 8523817079) (lf 8560172043696106668064) (lf 8523817079) (lf 8523817079))) (node (node (lf 14026940553) (lf 131950724448368) (lf 14026940553) (lf 14026940553)) (node (lf 132503030833321) (lf 7896125296833490157620) (lf 132503030833321) (lf 132503030833321)) (node (lf 8120901719) (lf 1103475376321282056) (lf 8120901719) (lf 8120901719)) (lf 3227943)) (node (node (lf 12550660251) (lf 9371810766343270563868) (lf 12550660251) (lf 12550660251)) (node (lf 12550758555) (lf 1053942375477051446) (lf 12550758555) (lf 12550758555)) (node (lf 15504007331) (lf 1103496269726875696) (lf 15504007331) (lf 15504007331)) (lf 3285391)) (node (node (lf 12013838499) (lf 819747497869492264) (lf 12013838499) (lf 12013838499)) (node (lf 7047159879) (lf 918839885153534016) (lf 7047159879) (lf 7047159879)) (node (lf 130307900334283) (lf 7969876220142187741192) (lf 130307900334283) (lf 130307900334283)) (lf 810742500255236140))) (node (node (node (lf 1663115) (lf 1144026464598868044) (lf 1663115) (lf 1663115)) (node (lf 90067113590792198824411146) (lf 918828890037256236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670284) (lf 1144042956669141076) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1144050110474928310) (lf 8560226089090658467876) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 7748434236364146507923) (lf 6641602571436743295004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 8265105214304626065460) (lf 3959873587) (lf 3959873587)) (node (lf 794701) (lf 1103490769752735756) (lf 794701) (lf 794701)) (lf 3473717)) (node (node (lf 87971467575436) (lf 1144000075715477532) (lf 87971467575436) (lf 87971467575436)) (node (lf 139650460467358) (lf 9371954895824997842998) (lf 139650460467358) (lf 139650460467358)) (node (lf 13208400238713586106406) (lf 1103500669518282826) (lf 13208400238713586106406) (lf 13208400238713586106406)) (lf 3473785)) (node (node (lf 99517413499043) (lf 8486367057400671240232) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 1008911876358930496) (lf 1663051) (lf 1663051)) (node (lf 17114734823) (lf 6051225687487578062860) (lf 17114734823) (lf 17114734823)) (lf 864790093830291508))))) (node (node (node (node (node (lf 286725) (lf 963869285632622644) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 918826688598081576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 129206509478091) (lf 9371954901322555981888) (lf 129206509478091) (lf 129206509478091)) (node (lf 17114685647) (lf 7969732107153134878732) (lf 17114685647) (lf 17114685647))) (node (node (lf 81000834017446539126980612) (lf 9060515924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 129205167022243) (lf 1035922479140995116) (lf 129205167022243) (lf 129205167022243)) (node (lf 1080987069898653840) (lf 1008923972329013334) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 2007277) (lf 7305793449980110340134) (lf 2007277) (lf 2007277))) (node (node (lf 10182836931262867980292) (lf 774704903452196892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550856883) (lf 963869284357554228) (lf 12550856883) (lf 12550856883)) (node (lf 1567305452520833052) (lf 1103469879568367636) (lf 1567305452520833052) (lf 1567305452520833052)) (lf 3277113)) (node (node (lf 2214846487) (lf 963856090218020892) (lf 2214846487) (lf 2214846487)) (node (lf 12953452704) (lf 1144014369366769718) (lf 12953452704) (lf 12953452704)) (node (lf 15638257831) (lf 1103503968992739416) (lf 15638257831) (lf 15638257831)) (lf 3383707))) (node (node (node (lf 1597587) (lf 918834388602028086) (lf 1597587) (lf 1597587)) (node (lf 819747502366670982) (lf 1008898683561574440) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912724082829) (lf 1053954470104957004) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177905) (lf 8560172037099036901396) (lf 16175177905) (lf 16175177905))) (node (node (lf 81605370723245044590002182) (lf 1080981567373705302) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292645) (lf 1144008871808794668) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721043) (lf 123153356193888) (lf 52232775721043) (lf 52232775721043)) (node (lf 3211529) (lf 8191246174918057443370) (lf 3211529) (lf 3211529))) (node (node (lf 12282224791) (lf 8633886960198017777692) (lf 12282224791) (lf 12282224791)) (node (lf 3691307031) (lf 1053941276905127988) (lf 3691307031) (lf 3691307031)) (node (lf 17114587343) (lf 1103489671583268896) (lf 17114587343) (lf 17114587343)) (lf 3211601)) (node (node (lf 10625756950164884652048) (lf 1053928082765594652) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6778626117) (lf 918836586618650682) (lf 6778626117) (lf 6778626117)) (node (lf 7584161895) (lf 8559982879317617229832) (lf 7584161895) (lf 7584161895)) (lf 85770967482396))) (node (node (node (lf 11074117765) (lf 102263641767994) (lf 11074117765) (lf 11074117765)) (node (lf 3288670245) (lf 7896017206044386557996) (lf 3288670245) (lf 3288670245)) (node (lf 5302214727) (lf 1053954471044661324) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 6051252716781923729434) (lf 2007251) (lf 2007251))) (node (node (lf 3288473609) (lf 131950724382820) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 7527136372163099492404) (lf 3154468903) (lf 3154468903)) (node (lf 8191327264458147414166) (lf 1144040757646000230) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227927) (lf 8560226106682844512324) (lf 3227927) (lf 3227927))) (node (node (lf 87970997764232) (lf 8264979100320919928860) (lf 87970997764232) (lf 87970997764232)) (node (lf 1405158271735988264) (lf 864791192066850870) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 123709957996704) (lf 1103490771497566246) (lf 123709957996704) (lf 123709957996704)) (lf 3506533)) (node (node (lf 12953329809) (lf 810740298614734888) (lf 12953329809) (lf 12953329809)) (node (lf 1035941177349128326) (lf 9371981919621785370682) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16108036326) (lf 7969741112153366380552) (lf 16108036326) (lf 16108036326)) (lf 864783496760524840))) (node (node (node (lf 11342520453) (lf 1053947874981527616) (lf 11342520453) (lf 11342520453)) (node (lf 97318121808009) (lf 837764096744439852) (lf 97318121808009) (lf 97318121808009)) (node (lf 7583965261) (lf 126450683117652) (lf 7583965261) (lf 7583965261)) (node (lf 8523800663) (lf 8560036937906308562980) (lf 8523800663) (lf 8523800663))) (node (node (lf 1543675923) (lf 6641584557038233780252) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607913) (lf 8855355988668131672116) (lf 132504104607913) (lf 132504104607913)) (node (lf 15101272279) (lf 1103496267042521096) (lf 15101272279) (lf 15101272279)) (lf 3391789)) (node (node (lf 18143888236557) (lf 8633995046589074866204) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953510047) (lf 963870382527004726) (lf 12953510047) (lf 12953510047)) (node (lf 57731139018789) (lf 1103492972534120516) (lf 57731139018789) (lf 57731139018789)) (lf 3482023)) (node (node (lf 12013887651) (lf 837761895305265192) (lf 12013887651) (lf 12013887651)) (node (lf 5436383241) (lf 1053947873035190336) (lf 5436383241) (lf 5436383241)) (node (lf 1062978719843958954) (lf 8560181037701221892104) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 1080958477897957420)))) (node (node (node (node (lf 1138821) (lf 98965375451188) (lf 1138821) (lf 1138821)) (node (lf 810742502000967812) (lf 963862685006069800) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893198019) (lf 105561170149440) (lf 13893198019) (lf 13893198019)) (node (lf 139654084772046) (lf 8560054939110678544396) (lf 139654084772046) (lf 139654084772046))) (node (node (lf 112711552868493) (lf 128651921014868) (lf 112711552868493) (lf 112711552868493)) (node (lf 8633913990596238000266) (lf 963864884968865836) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14430134467) (lf 1144031961552814166) (lf 14430134467) (lf 14430134467)) (node (lf 25636626550) (lf 7674737338654227218470) (lf 25636626550) (lf 25636626550))) (node (node (lf 10537312389) (lf 8855211860285916020764) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 8634085131775761973300) (lf 12550824083) (lf 12550824083)) (node (lf 105785658228184424395685918) (lf 1103496267847827476) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3440955)) (node (node (lf 10805829787) (lf 8634085118581622439964) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 8855491097756464660534) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 5682227753418909384712) (lf 127008828350631) (lf 127008828350631)) (lf 3506559))) (node (node (node (lf 1409359877) (lf 1008906381149601846) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981061849222) (lf 1080956277062664232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 8855401037858544992332) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057856721) (lf 8560027923010472411158) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1695889) (lf 1144031962157006934) (lf 1695889) (lf 1695889)) (node (lf 130303739125901) (lf 7896026217641687826484) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641372183) (lf 1053965466160939104) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 7674728336952530599984) (lf 3178765) (lf 3178765))) (node (node (lf 118209782210711) (lf 7084369465202851627036) (lf 118209782210711) (lf 118209782210711)) (node (lf 16577388695) (lf 1144013269855305780) (lf 16577388695) (lf 16577388695)) (node (lf 9371954918370892693662) (lf 1103503965234642976) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3490133)) (node (node (lf 10805829789) (lf 6715389554328785485864) (lf 10805829789) (lf 10805829789)) (node (lf 112163408068740) (lf 1080966172667183162) (lf 112163408068740) (lf 112163408068740)) (node (lf 7047274537) (lf 7674566185375712411656) (lf 7047274537) (lf 7047274537)) (lf 1053928084040663068))) (node (node (node (lf 13221798021) (lf 1144016568994218042) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 810742498980167724) (lf 7046766629) (lf 7046766629)) (node (lf 14027448519) (lf 117654455763028) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 8560262112390119358490) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 139647037456484) (lf 5436219409) (lf 5436219409)) (node (lf 62125695672361) (lf 864790091213045812) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 1103458883646619656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 8560226107782356140102) (lf 3178785) (lf 3178785))) (node (node (lf 118757994446984) (lf 864776895999770652) (lf 118757994446984) (lf 118757994446984)) (node (lf 1531963) (lf 918834386253217846) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 1103489672254357546) (lf 6913040483) (lf 6913040483)) (lf 3424615)) (node (node (lf 8265006124671624773776) (lf 810740299956912168) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5436399685) (lf 1144016568390189114) (lf 5436399685) (lf 5436399685)) (node (lf 16108036264) (lf 7231916385199915925512) (lf 16108036264) (lf 16108036264)) (lf 92368037249064))) (node (node (node (lf 106507) (lf 105561169854475) (lf 106507) (lf 106507)) (node (lf 792726454291169416) (lf 864785694508711980) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 123709085573325) (lf 139646433263700) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 7969786163542802956324) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 756690504942682140) (lf 10403094675) (lf 10403094675)) (node (lf 1080969475564863656) (lf 1008905279020630068) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14161633435) (lf 1103464381473275916) (lf 14161633435) (lf 14161633435)) (lf 3178801)) (node (node (lf 2214830101) (lf 963856087936303132) (lf 2214830101) (lf 2214830101)) (node (lf 17114292407) (lf 963870383869182006) (lf 17114292407) (lf 17114292407)) (node (lf 1603336999258325028) (lf 1103509465208782916) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473779)) (node (node (lf 29140078370853) (lf 837761897721184296) (lf 29140078370853) (lf 29140078370853)) (node (lf 7047159889) (lf 8265105220901695832128) (lf 7047159889) (lf 7047159889)) (node (lf 16175177933) (lf 8560289124092278980616) (lf 16175177933) (lf 16175177933)) (lf 819754091852234759)))) (node (node (node (node (lf 1138823) (lf 1080962875676033076) (lf 1138823) (lf 1138823)) (node (lf 56628540153895) (lf 92367030485032) (lf 56628540153895) (lf 56628540153895)) (node (lf 1679437) (lf 9371981922920320254016) (lf 1679437) (lf 1679437)) (node (lf 62129454063665) (lf 8560172032700990390284) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552966797) (lf 9060679764) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941055131661) (lf 1008900882584829996) (lf 26941055131661) (lf 26941055131661)) (node (lf 5704933445) (lf 9371981935014948159574) (lf 5704933445) (lf 5704933445)) (node (lf 17114783967) (lf 8560262118987189125158) (lf 17114783967) (lf 17114783967))) (node (node (lf 810733704834072708) (lf 6862999529118679597084) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557072917) (lf 1035926877187637300) (lf 3557072917) (lf 3557072917)) (node (lf 15101321375) (lf 1103489670912180246) (lf 15101321375) (lf 15101321375)) (lf 3522881)) (node (node (lf 10671579287) (lf 1035913683048103964) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 9372026953419035902006) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 5682272789415183171592) (lf 135805189808295) (lf 135805189808295)) (lf 864776899422322716))) (node (node (node (lf 2483134469) (lf 1053942377423388726) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 1035920281325846568) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062963875027697860) (lf 8855446073854818779212) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1085497268139327664) (lf 7674728322658879438870) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 8633895980591412068404) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441748167) (lf 1144037459111116896) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211535) (lf 8560181059691454447664) (lf 3211535) (lf 3211535))) (node (node (lf 14563860629) (lf 8264961085922410414108) (lf 14563860629) (lf 14563860629)) (node (lf 8120623157) (lf 7527136373262611120182) (lf 8120623157) (lf 8120623157)) (node (lf 53332689952801) (lf 1103489671851704356) (lf 53332689952801) (lf 53332689952801)) (lf 3195229)) (node (node (lf 15100813471) (lf 774711502937882664) (lf 15100813471) (lf 15100813471)) (node (lf 13691822212) (lf 8855401027962940342330) (lf 13691822212) (lf 13691822212)) (node (lf 8121032805) (lf 7231862342004387381256) (lf 8121032805) (lf 8121032805)) (lf 85771236081692))) (node (node (node (lf 319495) (lf 105562445086784) (lf 319495) (lf 319495)) (node (lf 57727649128457) (lf 8264961094718503436332) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 117655797940308) (lf 14966972619) (lf 14966972619)) (node (lf 1108019663920054450) (lf 7305793446681575456800) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14026940557) (lf 1080992562758418538) (lf 14026940557) (lf 14026940557)) (node (lf 91882494582086001678942224) (lf 864790092555223092) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 66526426882133) (lf 1103469878763061256) (lf 66526426882133) (lf 66526426882133)) (lf 3195173)) (node (node (lf 102814874558611) (lf 8633941003393546321948) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414162721943142426) (lf 1008906378532257846) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 1103509463463952426) (lf 7181492323) (lf 7181492323)) (lf 3441003)) (node (node (lf 2886000675) (lf 819747496795750440) (lf 2886000675) (lf 2886000675)) (node (lf 5973352519) (lf 8486421113790339317824) (lf 5973352519) (lf 5973352519)) (node (lf 199018785882154) (lf 8560081958509419560968) (lf 199018785882154) (lf 199018785882154)) (lf 92367030124555))) (node (node (node (lf 1155211) (lf 112159246712908) (lf 1155211) (lf 1155211)) (node (lf 1044931881915941000) (lf 8265060173910305767468) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 123709085556881) (lf 1144040757645852756) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 8560172045895129923620) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161207443) (lf 8486258964412544385052) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1080962874132299828) (lf 1466419) (lf 1466419)) (node (lf 14094516378) (lf 1103473177566429196) (lf 14094516378) (lf 14094516378)) (lf 3375413)) (node (node (lf 88521223348365) (lf 1053928081825890332) (lf 88521223348365) (lf 88521223348365)) (node (lf 139650863153334) (lf 8634085132875273601078) (lf 139650863153334) (lf 139650863153334)) (node (lf 57731273252903) (lf 1103503967784779846) (lf 57731273252903) (lf 57731273252903)) (lf 3408249)) (node (node (lf 88253503491431971867082756) (lf 7896071247040891846696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12101532535098593296452) (lf 8855401031261475225664) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16175161575) (lf 7453160222693544607756) (lf 16175161575) (lf 16175161575)) (lf 837768495797583924)))) (node (node (node (node (lf 1204363) (lf 98965375615028) (lf 1204363) (lf 1204363)) (node (lf 100616656707747) (lf 963862687287787560) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535388872717) (lf 1144019866925072448) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792259289136) (lf 6051252713483388846100) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 7527046286980976582794) (lf 1008923973335646294) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11068262641749675245580) (lf 1035922480349102124) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972254741) (lf 1144031961552978006) (lf 48933972254741) (lf 48933972254741)) (node (lf 3318163) (lf 7674728333653995716650) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238822162438) (lf 7896017197248293535772) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 134152566751380) (lf 8855473082258443518004) (lf 134152566751380) (lf 134152566751380)) (node (lf 140202833862863) (lf 1103509462121775126) (lf 140202833862863) (lf 140202833862863)) (lf 3490121)) (node (node (lf 14966579351) (lf 8855473069064303984668) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 8633941019886220738618) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 7674521149379438624776) (lf 66527500755045) (lf 66527500755045)) (lf 85771235786780))) (node (node (node (lf 10000343173) (lf 100063611633675) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 1144006672785539112) (lf 57727649128487) (lf 57727649128487)) (node (lf 1062963875027648652) (lf 112158239916108) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 811059) (lf 8191246163922941165590) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 123154362990688) (lf 1140957193) (lf 1140957193)) (node (lf 1062944631225090188) (lf 837768492375031860) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441649815) (lf 131949449314404) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 7969885260326791331908) (lf 3195157) (lf 3195157))) (node (node (lf 10805747849) (lf 819740902141902876) (lf 10805747849) (lf 10805747849)) (node (lf 4362510377) (lf 864791190724673590) (lf 4362510377) (lf 4362510377)) (node (lf 123710025113761) (lf 1103503965503078436) (lf 123710025113761) (lf 123710025113761)) (lf 3375461)) (node (node (lf 15100813469) (lf 7527082322370501181480) (lf 15100813469) (lf 15100813469)) (node (lf 127007486173379) (lf 9371954898024021098554) (lf 127007486173379) (lf 127007486173379)) (node (lf 66528037642281) (lf 6494001586253917896712) (lf 66528037642281) (lf 66528037642281)) (lf 819747500218302504))) (node (node (node (lf 1368199) (lf 1008911878976176192) (lf 1368199) (lf 1368199)) (node (lf 128104447402149) (lf 819749698234925100) (lf 128104447402149) (lf 128104447402149)) (node (lf 1827023) (lf 1053965465221333076) (lf 1827023) (lf 1827023)) (node (lf 8121147495) (lf 7674737335355692335136) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 1144046255808168048) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 8265060178308352278580) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510288981) (lf 1103478674856214536) (lf 6510288981) (lf 6510288981)) (lf 3260711)) (node (node (lf 12550627475) (lf 918820091528314908) (lf 12550627475) (lf 12550627475)) (node (lf 102816283967642) (lf 1080963973643927606) (lf 102816283967642) (lf 102816283967642)) (node (lf 15772442819) (lf 1103500667773452336) (lf 15772442819) (lf 15772442819)) (lf 3375473)) (node (node (lf 15235063971) (lf 8633895973994342301736) (lf 15235063971) (lf 15235063971)) (node (lf 5973270537) (lf 963875879145603136) (lf 5973270537) (lf 5973270537)) (node (lf 130307900137643) (lf 8560172030501967134728) (lf 130307900137643) (lf 130307900137643)) (lf 819749699241558060))) (node (node (node (lf 1155085) (lf 117656804573268) (lf 1155085) (lf 1155085)) (node (lf 90068884478223274941366282) (lf 9371864818334892130348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1008921229322190992) (lf 131949449314388) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 8121147497) (lf 8560262117887677497380) (lf 8121147497) (lf 8121147497))) (node (node (lf 1220629) (lf 6715389547731715719196) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 963869283015376948) (lf 12282405043) (lf 12282405043)) (node (lf 794653) (lf 1103496267310956556) (lf 794653) (lf 794653)) (lf 3522869)) (node (node (lf 86321998758028) (lf 8265105201110486532124) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581121) (lf 1035927976699265078) (lf 1581121) (lf 1581121)) (node (lf 15638257891) (lf 1103509465611436106) (lf 15638257891) (lf 15638257891)) (lf 3187075)) (node (node (lf 99517413531813) (lf 8633941009990616088616) (lf 99517413531813) (lf 99517413531813)) (node (lf 12175202411205714526218) (lf 8486511185782886891584) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16175128783) (lf 6272586616372495335436) (lf 16175128783) (lf 16175128783)) (lf 918833289358835764))))) (node (node (node (node (node (lf 286739) (lf 1008905281637974068) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 8265060171711282511912) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 13758980291) (lf 1035933474257403968) (lf 13758980291) (lf 13758980291)) (node (lf 17114652879) (lf 8560027917512914272268) (lf 17114652879) (lf 17114652879))) (node (node (lf 112709673787525) (lf 9328951380) (lf 112709673787525) (lf 112709673787525)) (node (lf 837764100167843978) (lf 1080958476085788716) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1728595) (lf 9371954913417183887446) (lf 1728595) (lf 1728595)) (node (lf 1999084) (lf 7674728331454972461094) (lf 1999084) (lf 1999084))) (node (node (lf 10537312403) (lf 8264916049926136627228) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 9371909858729212428340) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1103478675661520916) (lf 1826911) (lf 1826911)) (lf 3309881)) (node (node (lf 6375612447) (lf 9371909845535072895004) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 8634112154473037873206) (lf 1597507) (lf 1597507)) (node (lf 128108608413863) (lf 1103509466550960216) (lf 128108608413863) (lf 128108608413863)) (lf 3408255))) (node (node (node (lf 1597603) (lf 100064618512438) (lf 1597603) (lf 1597603)) (node (lf 1035920284480454790) (lf 9371954888128416448552) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 1080976068271833164) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175145169) (lf 8560262109091584475156) (lf 16175145169) (lf 16175145169))) (node (node (lf 1187979) (lf 1080981567642140758) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 7084369478396991160372) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775721031) (lf 1144037459110953056) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227913) (lf 8560181056392919564330) (lf 3227913) (lf 3227913))) (node (node (lf 14429708439) (lf 8855247889082935050268) (lf 14429708439) (lf 14429708439)) (node (lf 12282388647) (lf 9371999930721760002100) (lf 12282388647) (lf 12282388647)) (node (lf 17114587295) (lf 1103490771094913056) (lf 17114587295) (lf 17114587295)) (lf 3375445)) (node (node (lf 10625756967207516225564) (lf 9371999917527620468764) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 6778691653) (lf 963872580610719802) (lf 6778691653) (lf 6778691653)) (node (lf 62129454243881) (lf 6125039683181291503624) (lf 62129454243881) (lf 62129454243881)) (lf 85771235917852))) (node (node (node (lf 13221601413) (lf 1080966174210916410) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 8264952087519248678956) (lf 26940786647049) (lf 26940786647049)) (node (lf 6375989323) (lf 1080976068808933452) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 6272613645666841002010) (lf 2007219) (lf 2007219))) (node (node (lf 5435957257) (lf 9060679780) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 864790090139303988) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571222) (lf 1080992561483350122) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277079) (lf 8560262135479863541828) (lf 3277079) (lf 3277079))) (node (node (lf 972865490509791368) (lf 8855274910680699322396) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405189058732671028) (lf 9371810780636921724982) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 1013431976446263456) (lf 1103496269055787046) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539301)) (node (node (lf 15100813457) (lf 8486313014205142695976) (lf 15100813457) (lf 15100813457)) (node (lf 1035945575395639430) (lf 8855491099955487916090) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131957033582760) (lf 8191102041038283653128) (lf 131957033582760) (lf 131957033582760)) (lf 92368037117992))) (node (node (node (lf 11342585993) (lf 1080969472745799744) (lf 11342585993) (lf 11342585993)) (node (lf 128104984289445) (lf 864785692092792876) (lf 128104984289445) (lf 128104984289445)) (node (lf 7584096337) (lf 128649974808660) (lf 7584096337) (lf 7584096337)) (node (lf 8523800631) (lf 7231889378995314442276) (lf 8523800631) (lf 8523800631))) (node (node (lf 1812111379) (lf 6715371533333206204444) (lf 1812111379) (lf 1812111379)) (node (lf 132503030800529) (lf 918833288083767348) (lf 132503030800529) (lf 132503030800529)) (node (lf 15034163414) (lf 1103500665089097736) (lf 15034163414) (lf 15034163414)) (lf 3440941)) (node (node (lf 15944730714125) (lf 8855355975473992138780) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341559) (lf 8486466144289054965814) (lf 17114341559) (lf 17114341559)) (node (lf 1603338648727339076) (lf 1103496271069052996) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3359091)) (node (node (lf 15235113123) (lf 7896044225443127574568) (lf 15235113123) (lf 15235113123)) (node (lf 7047159877) (lf 1080969471202066496) (lf 7047159877) (lf 7047159877)) (node (lf 16175177963) (lf 7969930263337716285448) (lf 16175177963) (lf 16175177963)) (lf 94567060668460)))) (node (node (node (node (lf 1204357) (lf 1035926879402246196) (lf 1204357) (lf 1204357)) (node (lf 810742502202318980) (lf 1008898681950863400) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 15772278987) (lf 1144019866924908608) (lf 15772278987) (lf 15772278987)) (node (lf 139654084739278) (lf 7969786150348663422988) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 95118293049477) (lf 128652189450324) (lf 95118293049477) (lf 95118293049477)) (node (lf 1053944578863022218) (lf 8855401020266358947884) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14430134419) (lf 8634112172065223917654) (lf 14430134419) (lf 14430134419)) (node (lf 210015244697694) (lf 8191246172719034187814) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 12147990677) (lf 774704905868115996) (lf 12147990677) (lf 12147990677)) (node (lf 1482805) (lf 8855446060660679245876) (lf 1482805) (lf 1482805)) (node (lf 15101321431) (lf 1103509461987557396) (lf 15101321431) (lf 15101321431)) (lf 3473723)) (node (node (lf 10805829783) (lf 8855446047466539712540) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1053942376416755766) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 6124949611188743929864) (lf 16577781959) (lf 16577781959)) (lf 3539327))) (node (node (node (lf 2483101701) (lf 100064618643510) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 92367030616104) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 963882478497087564) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057856689) (lf 8560081966206000955414) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1302667) (lf 1144031962425442390) (lf 1302667) (lf 1302667)) (node (lf 97318390243469) (lf 8264961099116549947444) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151174) (lf 9371999954911015813216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195149) (lf 7969876242132420296752) (lf 3195149) (lf 3195149))) (node (node (lf 7896026205551422750854) (lf 7527091322972686172188) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1107986125593821334) (lf 837769591886659638) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1843297) (lf 1103509462792863776) (lf 1843297) (lf 1843297)) (lf 3359063)) (node (node (lf 106113677910173) (lf 7084324435803647606824) (lf 106113677910173) (lf 106113677910173)) (node (lf 112163408068740) (lf 102262635135034) (lf 112163408068740) (lf 112163408068740)) (node (lf 66528037642341) (lf 8560009900915381501960) (lf 66528037642341) (lf 66528037642341)) (lf 1080949681804935196))) (node (node (node (lf 7231862348606289805445) (lf 918839886160166976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 9371756731943835041836) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966989007) (lf 1035945568885194836) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 7969732118148251156512) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 126452897874022) (lf 9731940489) (lf 9731940489)) (node (lf 62126769446957) (lf 8486367063997741006900) (lf 62126769446957) (lf 62126769446957)) (node (lf 1777753) (lf 1103463281693196296) (lf 1777753) (lf 1777753)) (node (lf 3211553) (lf 8560262136579375169606) (lf 3211553) (lf 3211553))) (node (node (lf 118757994430600) (lf 7896071240443822080028) (lf 118757994430600) (lf 118757994430600)) (node (lf 172627285393450) (lf 8633995060882726027318) (lf 172627285393450) (lf 172627285393450)) (node (lf 7181475939) (lf 1103490771766001706) (lf 7181475939) (lf 7181475939)) (lf 3457383)) (node (node (lf 1335331) (lf 9371756729744811786280) (lf 1335331) (lf 1335331)) (node (lf 5973270597) (lf 918839882737614912) (lf 5973270597) (lf 5973270597)) (node (lf 1925227) (lf 7305703361494888349704) (lf 1925227) (lf 1925227)) (lf 92365687947275))) (node (node (node (lf 221195) (lf 105562445381696) (lf 221195) (lf 221195)) (node (lf 1044931881915957412) (lf 9371810775139363586092) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 132505178595533) (lf 1053968763756265556) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114783975) (lf 8560081973902582349860) (lf 17114783975) (lf 17114783975))) (node (node (lf 14161191059) (lf 7895963154052764991516) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 98962758074420) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14899888330) (lf 1103466580496564236) (lf 14899888330) (lf 14899888330)) (lf 3211569)) (node (node (lf 88521223397525) (lf 1008892084881096732) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114292383) (lf 9371909859828724056118) (lf 17114292383) (lf 17114292383)) (node (lf 1603338648727093284) (lf 1103492972668338246) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3539315)) (node (node (lf 55528357437477) (lf 9371783751342576058408) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352457) (lf 963875880085143616) (lf 5973352457) (lf 5973352457)) (node (lf 16175177901) (lf 6051198665889813790732) (lf 16175177901) (lf 16175177901)) (lf 819754097288069172)))) (node (node (node (node (lf 1204359) (lf 1080962875944468532) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 1144006672785244200) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 1053947873974894656) (lf 44535388921925) (lf 44535388921925)) (node (lf 202317723664464) (lf 8560262104693537964044) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 6346382602072256233604) (lf 8053751819) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 9371954890327439704108) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933397) (lf 1053959968602800214) (lf 5704933397) (lf 5704933397)) (node (lf 2089183) (lf 8560289140584953397286) (lf 2089183) (lf 2089183))) (node (node (lf 1237015) (lf 7084360458003596869660) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 1080962874132430900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025162959) (lf 1103490770423824406) (lf 123710025162959) (lf 123710025162959)) (lf 3547567)) (node (node (lf 1302683) (lf 1080949679992897564) (lf 1302683) (lf 1302683)) (node (lf 14161600707) (lf 1144014369366933558) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 5903633718300100444168) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 864776899690758172))) (node (node (node (lf 2483200005) (lf 1053942377691824182) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 1053934679835361320) (lf 57727112241189) (lf 57727112241189)) (node (lf 936861435992506508) (lf 1008918474770874444) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974947) (lf 7969876227838769135638) (lf 974947) (lf 974947))) (node (node (lf 1695903) (lf 1035951068926492768) (lf 1695903) (lf 1695903)) (node (lf 792728653582860428) (lf 8855256909476329340980) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122610110881991) (lf 1080990361923141732) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244303) (lf 8560226095687728234544) (lf 3244303) (lf 3244303))) (node (node (lf 10805764233) (lf 819740900799725596) (lf 10805764233) (lf 10805764233)) (node (lf 4362526761) (lf 864791189650931766) (lf 4362526761) (lf 4362526761)) (node (lf 53332287299617) (lf 1103490771363348516) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 123708011454623) (lf 9371720700947792756776) (lf 123708011454623) (lf 123708011454623)) (node (lf 1630279) (lf 963872582892437562) (lf 1630279) (lf 1630279)) (node (lf 66527500738601) (lf 7305649318299359805448) (lf 66527500738601) (lf 66527500738601)) (lf 774711504212951080))) (node (node (node (lf 581639) (lf 963875882433953856) (lf 581639) (lf 581639)) (node (lf 7046766601) (lf 819749696892747820) (lf 7046766601) (lf 7046766601)) (node (lf 1695947) (lf 1144031961552699476) (lf 1695947) (lf 1695947)) (node (lf 2007221) (lf 7674728328156437577760) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 128650914381835) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766697) (lf 9371810779537410097204) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510288983) (lf 1103472077786349576) (lf 6510288983) (lf 6510288983)) (lf 3162407)) (node (node (lf 10537361555) (lf 8855301932278463594524) (lf 10537361555) (lf 10537361555)) (node (lf 12550824107) (lf 100062269702198) (lf 12550824107) (lf 12550824107)) (node (lf 15772475619) (lf 1103489672657010736) (lf 15772475619) (lf 15772475619)) (lf 3457387)) (node (node (lf 11208532131) (lf 7896026211044618059816) (lf 11208532131) (lf 11208532131)) (node (lf 7047094343) (lf 8633995066380284166208) (lf 7047094343) (lf 7047094343)) (node (lf 1630361895557480490) (lf 7305793433487435923464) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 92368305848360))) (node (node (node (lf 1269899) (lf 112158239719435) (lf 1269899) (lf 1269899)) (node (lf 1400875) (lf 918828888695078956) (lf 1400875) (lf 1400875)) (node (lf 132505178579089) (lf 1080992560946430036) (lf 132505178579089) (lf 132505178579089)) (node (lf 16577781943) (lf 7674737337554715590692) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013756563) (lf 8633832917002489233436) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 98964100251700) (lf 3691421747) (lf 3691421747)) (node (lf 122059885199514) (lf 1103478675124649996) (lf 122059885199514) (lf 122059885199514)) (lf 3391797)) (node (node (lf 720662262378037388) (lf 1080949679992766492) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 139650863153310) (lf 8855446061760190873654) (lf 139650863153310) (lf 139650863153310)) (node (lf 13208400238713586335814) (lf 1103509465343000646) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3424633)) (node (node (lf 95119098552483) (lf 8265006128515753967656) (lf 95119098552483) (lf 95119098552483)) (node (lf 12101532535097922191368) (lf 963875881427320896) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 17114734827) (lf 7674521151578461880332) (lf 17114734827) (lf 17114734827)) (lf 864790093561856052)))) (node (node (node (node (lf 1335435) (lf 1144013270459334708) (lf 1335435) (lf 1335435)) (node (lf 127004935774371) (lf 9371909852132142661672) (lf 127004935774371) (lf 127004935774371)) (node (lf 5167947789) (lf 1008918473160163404) (lf 5167947789) (lf 5167947789)) (node (lf 1657386792259289136) (lf 6272613642368306118676) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 253969) (lf 1008923973604081750) (lf 253969) (lf 253969)) (node (lf 1351106279510458380) (lf 8855491092258906521644) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704818709) (lf 1035951066443448416) (lf 5704818709) (lf 5704818709)) (node (lf 3482023) (lf 8560172049193664806954) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965446) (lf 8264952078723155656732) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1098977826827436180) (lf 1035926878395613236) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967038159) (lf 1103469879971020826) (lf 14967038159) (lf 14967038159)) (lf 3162443)) (node (node (lf 1826975) (lf 1035913684256079900) (lf 1826975) (lf 1826975)) (node (lf 8338874188302428700867) (lf 864793391090106426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7047274597) (lf 8191029983444245594120) (lf 7047274597) (lf 7047274597)) (lf 963856091224653852))) (node (node (node (lf 11074084997) (lf 100064887242806) (lf 11074084997) (lf 11074084997)) (node (lf 2751782921) (lf 6715425585324827770924) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 8634112166567665778764) (lf 5436465227) (lf 5436465227)) (node (lf 1666396739890462770) (lf 8560181045397803286550) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 2214731789) (lf 123154631426144) (lf 2214731789) (lf 2214731789)) (node (lf 1062946280693858444) (lf 8264979113515059462196) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 118211661586583) (lf 139646433427556) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 8560181070686570725444) (lf 3227925) (lf 3227925))) (node (node (lf 14563942549) (lf 9371765730346996776988) (lf 14563942549) (lf 14563942549)) (node (lf 8120705077) (lf 8486367065097252634678) (lf 8120705077) (lf 8120705077)) (node (lf 123709622460577) (lf 1103509463061299236) (lf 123709622460577) (lf 123709622460577)) (lf 3391845)) (node (node (lf 106113677893777) (lf 810740297540993064) (lf 106113677893777) (lf 106113677893777)) (node (lf 127008023044291) (lf 102262635266106) (lf 127008023044291) (lf 127008023044291)) (node (lf 7584161833) (lf 7231871349203642138632) (lf 7584161833) (lf 7584161833)) (lf 819747494782369803))) (node (node (node (lf 1630343) (lf 105562176782400) (lf 1630343) (lf 1630343)) (node (lf 97318121824393) (lf 9371765739143089799212) (lf 97318121824393) (lf 97318121824393)) (node (lf 1712209) (lf 1080987063388209236) (lf 1712209) (lf 1712209)) (node (lf 8121147479) (lf 8560262115688654241824) (lf 8121147479) (lf 8121147479))) (node (node (lf 14027071633) (lf 139647037456504) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607917) (lf 918833286741590068) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769429) (lf 1103489669972656136) (lf 66526963769429) (lf 66526963769429)) (lf 3309863)) (node (node (lf 6862900449933387776138) (lf 8265060165114212745244) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953542839) (lf 100063611879478) (lf 12953542839) (lf 12953542839)) (node (lf 15772442787) (lf 1103503966308384816) (lf 15772442787) (lf 15772442787)) (lf 3408241)) (node (node (lf 11476983971) (lf 8855256902879259574312) (lf 11476983971) (lf 11476983971)) (node (lf 7047012361) (lf 1008911876090396736) (lf 7047012361) (lf 7047012361)) (node (lf 15772442827) (lf 7674737322161552801800) (lf 15772442827) (lf 15772442827)) (lf 864785695515344940))) (node (node (node (lf 42334217805837) (lf 117657073008724) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 963864884029325356) (lf 102815948431523) (lf 102815948431523)) (node (lf 1080978823360118928) (lf 1144046255204073556) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 8121147481) (lf 7231916401692590342182) (lf 8121147481) (lf 8121147481))) (node (node (lf 46732801122323) (lf 6862963500321660567580) (lf 46732801122323) (lf 46732801122323)) (node (lf 12550840499) (lf 8486466143189543338036) (lf 12550840499) (lf 12550840499)) (node (lf 696397) (lf 1103500665357533196) (lf 696397) (lf 696397)) (lf 3178809)) (node (node (lf 87971467526284) (lf 963856088875843612) (lf 87971467526284) (lf 87971467526284)) (node (lf 4362477601) (lf 1053942375477182518) (lf 4362477601) (lf 4362477601)) (node (lf 128108608643271) (lf 1103500669920936016) (lf 128108608643271) (lf 128108608643271)) (lf 3219847)) (node (node (lf 95119098552453) (lf 8855301938875533361192) (lf 95119098552453) (lf 95119098552453)) (node (lf 99740291179273090748661770) (lf 8634085138372831739968) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114734799) (lf 8559982881516640485388) (lf 17114734799) (lf 17114734799)) (lf 98965106884660))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281906409524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 918826689671823400) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 129206375243971) (lf 1053947873035321408) (lf 129206375243971) (lf 129206375243971)) (node (lf 139654084772070) (lf 8560036924712169029644) (lf 139654084772070) (lf 139654084772070))) (node (node (lf 95118293082253) (lf 126452897726548) (lf 95118293082253) (lf 95118293082253)) (node (lf 1053936882281627786) (lf 94566053740588) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5839167571) (lf 1035945568885309526) (lf 5839167571) (lf 5839167571)) (node (lf 2089087) (lf 7969876236634862157862) (lf 2089087) (lf 2089087))) (node (node (lf 12147925139) (lf 774704904525938716) (lf 12147925139) (lf 12147925139)) (node (lf 12282388627) (lf 1008905279289163828) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701911) (lf 1103489670777962516) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 2080595991) (lf 1008892085149630492) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1035927977907241014) (lf 4765294659) (lf 4765294659)) (node (lf 15504007367) (lf 1103509466953613406) (lf 15504007367) (lf 15504007367)) (lf 3441023))) (node (node (node (lf 7158066364012550996100) (lf 963870384875814966) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 1035920280117870632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 112713566560397) (lf 112158239785036) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175145137) (lf 8560009908611962896406) (lf 16175145137) (lf 16175145137))) (node (node (lf 1187975) (lf 117656804851798) (lf 1187975) (lf 1187975)) (node (lf 130304007577771) (lf 7527091336166825705524) (lf 130304007577771) (lf 130304007577771)) (node (lf 52232775720983) (lf 8855473106447699329120) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260681) (lf 8560262121186212380714) (lf 3260681) (lf 3260681))) (node (node (lf 14429905047) (lf 810733702887145500) (lf 14429905047) (lf 14429905047)) (node (lf 12282388631) (lf 1080962874669400116) (lf 12282388631) (lf 12282388631)) (node (lf 140202699579599) (lf 1103496268653133856) (lf 140202699579599) (lf 140202699579599)) (lf 3391829)) (node (node (lf 10625756967207516225552) (lf 1080949680529866780) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042086981) (lf 1008908577555513402) (lf 55531042086981) (lf 55531042086981)) (node (lf 8121032807) (lf 7231844327605877866504) (lf 8121032807) (lf 8121032807)) (lf 1035913685262712860))) (node (node (node (lf 11074183301) (lf 1080966174479351866) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 810742497637990444) (lf 57727649128485) (lf 57727649128485)) (node (lf 6375989319) (lf 1144026463994839116) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 7969876230037792391194) (lf 2023651) (lf 2023651))) (node (node (lf 3288604689) (lf 8053882891) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 7896071253637961613364) (lf 62126769446959) (lf 62126769446959)) (node (lf 9076770979996205891734) (lf 1144042956669255786) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293463) (lf 8560289157077627813956) (lf 3293463) (lf 3293463))) (node (node (lf 118757994446996) (lf 837755300651417628) (lf 118757994446996) (lf 118757994446996)) (node (lf 1405189058732671016) (lf 918834385179476022) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123709555343520) (lf 1103500667102363686) (lf 123709555343520) (lf 123709555343520)) (lf 3359079)) (node (node (lf 15101075617) (lf 8633886966795087544360) (lf 15101075617) (lf 15101075617)) (node (lf 1035945575865442438) (lf 1053944575440011322) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15638249640) (lf 8560036922513145774088) (lf 15638249640) (lf 15638249640)) (lf 963862688294420520))) (node (node (node (lf 756683911430455428) (lf 105561169854471) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 128104447385737) (lf 8265006130714777223212) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 131948912345172) (lf 7583965201) (lf 7583965201)) (node (lf 7986798679) (lf 7969759141945038684196) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127763) (lf 7084306414808068325404) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607889) (lf 9371864822732938641460) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967005339) (lf 1103503963624030216) (lf 14967005339) (lf 14967005339)) (lf 3457325)) (node (node (lf 1946378261) (lf 918820093944234012) (lf 1946378261) (lf 1946378261)) (node (lf 17114341535) (lf 8634040096878999814198) (lf 17114341535) (lf 17114341535)) (node (lf 1603338648727339044) (lf 1103500669115629636) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3391859)) (node (node (lf 8338730055520019054755) (lf 8264979106917989695528) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973254153) (lf 105561170018368) (lf 5973254153) (lf 5973254153)) (node (lf 15906726093) (lf 8560226073697495678984) (lf 15906726093) (lf 15906726093)) (lf 94566053412875)))) (node (node (node (node (lf 1335429) (lf 1053941277911760948) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 92365688307752) (lf 1368103) (lf 1368103)) (node (lf 15772246211) (lf 8634112159970596012096) (lf 15772246211) (lf 15772246211)) (node (lf 139653682086094) (lf 8560081960708442816524) (lf 139653682086094) (lf 139653682086094))) (node (node (lf 112710479093893) (lf 131950724382804) (lf 112710479093893) (lf 112710479093893)) (node (lf 1417261) (lf 963864886311043116) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 8855473100950141190230) (lf 1728707) (lf 1728707)) (node (lf 25636626526) (lf 8560181054193896308774) (lf 25636626526) (lf 25636626526))) (node (node (lf 12147925125) (lf 9371720694350722990108) (lf 12147925125) (lf 12147925125)) (node (lf 3557187621) (lf 1008905280631341108) (lf 3557187621) (lf 3557187621)) (node (lf 15101321423) (lf 1103472078725873686) (lf 15101321423) (lf 15101321423)) (lf 3522875)) (node (node (lf 1319071) (lf 1008892086491807772) (lf 1319071) (lf 1319071)) (node (lf 14161584323) (lf 9371999931821271629878) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 8559919828922833928200) (lf 16577781927) (lf 16577781927)) (lf 756690508365234204))) (node (node (node (lf 4630585349) (lf 100062269456395) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1144006672785375272) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 1008918473428697164) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057660081) (lf 7305793441184017317910) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1695883) (lf 123154362826848) (lf 1695883) (lf 1695883)) (node (lf 130304007577765) (lf 819754094939258932) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511432038939215151126) (lf 1080987063925211232) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244301) (lf 8560172052492199690288) (lf 3244301) (lf 3244301))) (node (node (lf 10805764245) (lf 819740899725983772) (lf 10805764245) (lf 10805764245)) (node (lf 4362526773) (lf 8855274924974350483510) (lf 4362526773) (lf 4362526773)) (node (lf 53332690018385) (lf 1103473179177041956) (lf 53332690018385) (lf 53332690018385)) (lf 3424599)) (node (node (lf 123705863954589) (lf 8264916056523206393896) (lf 123705863954589) (lf 123705863954589)) (node (lf 13222035588) (lf 1144016568389894202) (lf 13222035588) (lf 13222035588)) (node (lf 7584161893) (lf 6125057697579801018376) (lf 7584161893) (lf 7584161893)) (lf 85770967646236))) (node (node (node (lf 73735) (lf 918839886428602432) (lf 73735) (lf 73735)) (node (lf 3288670217) (lf 7084369473998944649260) (lf 3288670217) (lf 3288670217)) (node (lf 1712335) (lf 1053959967663112276) (lf 1712335) (lf 1712335)) (node (lf 1859763) (lf 8560027928508030550048) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 126453166309478) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446953) (lf 8633941016587685855284) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287348821) (lf 1103464381204840456) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244321) (lf 8560289158177139441734) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 8265006121918684200988) (lf 1269787) (lf 1269787)) (node (lf 172627285393434) (lf 918834387595395126) (lf 172627285393434) (lf 172627285393434)) (node (lf 6778806339) (lf 1103496269324222506) (lf 6778806339) (lf 6778806339)) (lf 3359083)) (node (node (lf 2617548835) (lf 7084369471799921393704) (lf 2617548835) (lf 2617548835)) (node (lf 7047012421) (lf 8265060184905422045248) (lf 7047012421) (lf 7047012421)) (node (lf 199018786078794) (lf 7674638242969750470664) (lf 199018786078794) (lf 199018786078794)) (lf 92368305684520))) (node (node (node (lf 352267) (lf 1144019867529101376) (lf 352267) (lf 352267)) (node (lf 1044928033423917192) (lf 918828887621337132) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353743) (lf 1080990361923141716) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783959) (lf 7305793448880598712356) (lf 17114783959) (lf 17114783959))) (node (node (lf 10403111059) (lf 8264898035527627112476) (lf 10403111059) (lf 10403111059)) (node (lf 1080969475564863632) (lf 1035926877187506228) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14899888282) (lf 1103469879031496716) (lf 14899888282) (lf 14899888282)) (lf 3244337)) (node (node (lf 88521223397517) (lf 85768618541084) (lf 88521223397517) (lf 88521223397517)) (node (lf 17114259615) (lf 1008906378800791606) (lf 17114259615) (lf 17114259615)) (node (lf 1892455) (lf 1103496271203270726) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 55528894308389) (lf 7527136365566029725736) (lf 55528894308389) (lf 55528894308389)) (node (lf 7047094281) (lf 8486466149786613104704) (lf 7047094281) (lf 7047094281)) (node (lf 15906480301) (lf 6272559594774731063308) (lf 15906480301) (lf 15906480301)) (lf 819754091852234763)))) (node (node (node (node (lf 1335431) (lf 98965107179572) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 8265105207707556298792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388921869) (lf 9371999937318829768768) (lf 44535388921869) (lf 44535388921869)) (node (lf 202317723664432) (lf 6051225691885624573972) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 7526974222789667537028) (lf 9329115220) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 1035922479141126188) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973385285) (lf 1080981566367072342) (lf 5973385285) (lf 5973385285)) (node (lf 3260675) (lf 7969786166841337839658) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856606773254) (lf 7527082315773431414812) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 98964100382772) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202833862871) (lf 1103496267982045206) (lf 140202833862871) (lf 140202833862871)) (lf 3408201)) (node (node (lf 14966579355) (lf 85769960849436) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 864793388674187322) (lf 15235342531) (lf 15235342531)) (node (lf 1908841) (lf 7231799291609604079624) (lf 1908841) (lf 1908841)) (lf 918820095219302428))) (node (node (node (lf 4630814725) (lf 1080963975187660854) (lf 4630814725) (lf 4630814725)) (node (lf 3288670247) (lf 1080956277599633448) (lf 3288670247) (lf 3288670247)) (node (lf 1062963875027697804) (lf 9371954907919625748556) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 974899) (lf 8560172038198548529174) (lf 974899) (lf 974899))) (node (node (lf 927828394321723526) (lf 1053965467167572064) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1062946280693907620) (lf 819754096281436212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122610110881943) (lf 126451891093604) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 8560262124484747264048) (lf 3293455) (lf 3293455))) (node (node (lf 14563942551) (lf 8633895967397272535068) (lf 14563942551) (lf 14563942551)) (node (lf 8120705079) (lf 7896071254737473241142) (lf 8120705079) (lf 8120705079)) (node (lf 123710025179345) (lf 1103496268921569316) (lf 123710025179345) (lf 123710025179345)) (lf 3342687)) (node (node (lf 10805813393) (lf 6715425583125804515368) (lf 10805813393) (lf 10805813393)) (node (lf 6912925767) (lf 1008908577824047162) (lf 6912925767) (lf 6912925767)) (node (lf 7047258153) (lf 7674584199774221926408) (lf 7047258153) (lf 7047258153)) (lf 810740300963545128))) (node (node (node (lf 1122439) (lf 963875882702389312) (lf 1122439) (lf 1122439)) (node (lf 97318121824421) (lf 8633895976193365557292) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972615) (lf 123152013983828) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7969876233336327274528) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 131950456012912) (lf 11879456905) (lf 11879456905)) (node (lf 97318390276241) (lf 918833285667848244) (lf 97318390276241) (lf 97318390276241)) (node (lf 66526963769431) (lf 1103473177297993736) (lf 66526963769431) (lf 66526963769431)) (lf 3211559)) (node (node (lf 12550643867) (lf 864776898415689756) (lf 12550643867) (lf 12550643867)) (node (lf 12550824091) (lf 1035927976699134006) (lf 12550824091) (lf 12550824091)) (node (lf 15504007363) (lf 1103490772168654896) (lf 15504007363) (lf 15504007363)) (lf 3539307)) (node (node (lf 11476967587) (lf 8264961092519480180776) (lf 11476967587) (lf 11476967587)) (node (lf 5436399625) (lf 8855355995265201438784) (lf 5436399625) (lf 5436399625)) (node (lf 15906726091) (lf 7674728314962298044424) (lf 15906726091) (lf 15906726091)) (lf 1144006673389568040))) (node (node (node (lf 1400971) (lf 112159515148364) (lf 1400971) (lf 1400971)) (node (lf 58827831877675) (lf 8633995055385167888428) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353681) (lf 128650914381908) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577650871) (lf 8560181053094384680996) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161240211) (lf 756690507358601244) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 1144013269855010868) (lf 3959857203) (lf 3959857203)) (node (lf 794709) (lf 1103489670241091596) (lf 794709) (lf 794709)) (lf 3424565)) (node (node (lf 87971467575444) (lf 85769960718364) (lf 87971467575444) (lf 87971467575444)) (node (lf 139650863120542) (lf 1008906380142968886) (lf 139650863120542) (lf 139650863120542)) (node (lf 13208400238713586335782) (lf 1103496271471706186) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3449251)) (node (node (lf 99517145063587) (lf 864783494143279144) (lf 99517145063587) (lf 99517145063587)) (node (lf 12101532535098593280008) (lf 9371909865326282195008) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 16175161551) (lf 8559964867118130970636) (lf 16175161551) (lf 16175161551)) (lf 864790088797028363)))) (node (node (node (node (lf 1597579) (lf 864791193073483830) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 1008898682219397160) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912724082885) (lf 112156897607756) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177961) (lf 8560027921910960783380) (lf 16175177961) (lf 16175177961))) (node (node (lf 385041) (lf 117656804687958) (lf 385041) (lf 385041)) (node (lf 1351104630041640972) (lf 1053936878858616876) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12544182333624451366932) (lf 1053965465221365856) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 7674737340853250474026) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 810733701544968220) (lf 12282159251) (lf 12282159251)) (node (lf 134152566636692) (lf 9371981916323250487348) (lf 134152566636692) (lf 134152566636692)) (node (lf 17114587351) (lf 1103490770692259866) (lf 17114587351) (lf 17114587351)) (lf 3195211)) (node (node (lf 1318945) (lf 9371981903129110954012) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 918836584202731578) (lf 1613893) (lf 1613893)) (node (lf 57731273498665) (lf 8559964864919107715080) (lf 57731273498665) (lf 57731273498665)) (lf 1008892087498440732))) (node (node (node (lf 13221568645) (lf 1144014369970962486) (lf 13221568645) (lf 13221568645)) (node (lf 7046766631) (lf 7084360466799689891884) (lf 7046766631) (lf 7046766631)) (node (lf 5436465223) (lf 1035940072535146572) (lf 5436465223) (lf 5436465223)) (node (lf 2023669) (lf 7674755344256643710998) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 1144037459715145824) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 837768493448773684) (lf 3288719403) (lf 3288719403)) (node (lf 122609976533143) (lf 1053968764695822438) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162391) (lf 7969903274725300846660) (lf 3162391) (lf 3162391))) (node (node (lf 14563844233) (lf 7084387479601361141788) (lf 14563844233) (lf 14563844233)) (node (lf 8120606761) (lf 8633941017687197483062) (lf 8120606761) (lf 8120606761)) (node (lf 123709958062288) (lf 1103478676869480486) (lf 123709958062288) (lf 123709958062288)) (lf 3424613)) (node (node (lf 123705863938193) (lf 7896017203845363302440) (lf 123705863938193) (lf 123705863938193)) (node (lf 127008023109831) (lf 8855473085556978401338) (lf 127008023109831) (lf 127008023109831)) (node (lf 8121032745) (lf 7305658325498614562824) (lf 8121032745) (lf 8121032745)) (lf 864783496492089384))) (node (node (node (lf 1122313) (lf 105562445217856) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 837764094328520748) (lf 128104984289447) (lf 128104984289447)) (node (lf 7583965263) (lf 123153356161108) (lf 7583965263) (lf 7583965263)) (node (lf 8121147447) (lf 6494001601647080685604) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027202705) (lf 139646433427467) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 8486421107193269551156) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120901717) (lf 1103490769484300296) (lf 8120901717) (lf 8120901717)) (lf 3195179)) (node (node (lf 1286173) (lf 918820092602056732) (lf 1286173) (lf 1286173)) (node (lf 12953542815) (lf 1144014369366638646) (lf 12953542815) (lf 12953542815)) (node (lf 1053968771877191842) (lf 1103509463866605616) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3441009)) (node (node (lf 12013854883) (lf 819747499211669544) (lf 12013854883) (lf 12013854883)) (node (lf 5973352517) (lf 105559827841088) (lf 5973352517) (lf 5973352517)) (node (lf 15772246187) (lf 7969885227341442498568) (lf 15772246187) (lf 15772246187)) (lf 864785695783780396))) (node (node (node (lf 80999653353768227677749252) (lf 123154362794068) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 129204227498147) (lf 1008900880974118956) (lf 129204227498147) (lf 129204227498147)) (node (lf 8855446076609906966672) (lf 139646433427540) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 8121032793) (lf 7969786164642314584102) (lf 8121032793) (lf 8121032793))) (node (node (lf 46732801187861) (lf 7084324429206577840156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 8634040095779488186420) (lf 12148170915) (lf 12148170915)) (node (lf 696349) (lf 1103503963892465676) (lf 696349) (lf 696349)) (lf 3211577)) (node (node (lf 1302559) (lf 8486466129995403804700) (lf 1302559) (lf 1302559)) (node (lf 175926222913568) (lf 1080963973644058678) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577798375) (lf 1103503968455868496) (lf 16577798375) (lf 16577798375)) (lf 3416479)) (node (node (lf 99517145063557) (lf 864783495485456424) (lf 99517145063557) (lf 99517145063557)) (node (lf 113813212455107) (lf 8855446067257749012544) (lf 113813212455107) (lf 113813212455107)) (node (lf 17114685671) (lf 6051252709085342334988) (lf 17114685671) (lf 17114685671)) (lf 98965375320116))))))
set_option maxRecDepth 524288 in
private def p36328 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c030421580a60852041c06b010501fe035807e87fb01c41fe421780a6085a10cc0530431046602881188237014408d411d80a204721fdc07107f5020603580808e7f1ddc3b447398eee1d2a397c7770e5d1c763bb873e8dc71dfc37147018ede1c0235ec76f0d791ac63bd86b08e2b1dec38e47138e2a1c4a387c7150e1d1bee38a86fa8dd31c5437447318e721cc2395c7390e551c6e39c871a8e9b1d8c3aa47478ec61d3238cc7630e311d063b187408d331e0c34c47378f061d3a39ac7830e8d1c4638887368e0b1cd438247038eb21c0a368c7590da1140e3be85028da71df4369463d8eda18f2399c76b0c791a663b2863c8a071ccc28140078d32001a34bc697000d0686060804f03413da60298f689f03039c0288f809f67112c7d94ef780ba3bda77dc0d91df53c2606e8f08813301cc04c431d8caa0c72111c05b0445104603c84108457016c115422780b6089a112c05b044908a602d8228851b01dc146428580ee0a12143c077050d3bce03b8ef2851701dc14543c380ba0f0a096c0590259025e0398096812b01cc04a409b80e6026a18dc65506350c7e32a831e82bb01d40ae43c580ba0f121e3c05d078d0f0602e83c09e2b195478a4f0f87263c3a76fc05b1dbd06860d080609fd7156c0134fe98bce1a12373c7630dcd3dfe0618f7e8de310bc34246df8de21b7a7f3c5ef08653f9629e8480879301741e44005847200127f1c52b1fc3122427947218e221c8208bc0e3022d3f7e011800d075d3f7606b806780ae019a782c03d1e093f6e0c680b69fb307541034fd781be3f5622580b69fa7037c7e8c44d016d3f3e09c84c09f9b034c0be4fcb816e034406d817c9f67016c7d946c38d86069a7b4c2c31ed11c7e3be871e9f9301dc05b46b585be02da051c0a30d6a04627e3c4e30a8d3f1601480829f8711d405b46b98d72028a358c6b10145083610682168ecf1dfc3b3863c800b030c0024f7983ae0af236ec04f046600b40304005809e3e1c39a86dd042a00140018f789f0f013c35486c71f0d1b2e05186cb034d3f060eb82b89f7f034417441a19f3606827dec0a905d13eee35286ae84f301bc13c4fb98f0a1c263bf87088d871b0c3674fb780ae00ec06b80669f6b034415682e89f6716141e34f9380e603441568f929f6306e40bb4faf838e151a7d6c4cb026e13023bac7770ee93eae39887390f151c9e3bf87269f530bdc1a74fa796b213dc5b94fa58cc6141c3464fa3832a0de27d0c1b902f93e7e17c834e9f07033c7c14f9d826a09c27b2c44f016d248606689208d6702a40568f6484f709ec05186b30dbd1b663b786d89f371b3c352c76f0d493dfe02982391efd1c1e3c187069f3302d41bc4781865a0de2356c77d0d591bae37582d28d3f1cec34f87810d193e5e773873a9f2b159c7b9c63d1ee61cea7c9c04301293e26037805303a63e2413d86d70efa1b7a7c8c1c107053e3e0298f889f1b04d41c14f8b817e0a5c169492180e600e404a4909921224840f889929f13074c10b4f8780c2000408b4f03807a3c0a7c2c6ad0de31df437646c38ede1b0a35ac6c30ede1ad234dc69b0de13e0e03981731ec91afe3bd86be9ecf01840518f670d413dd60dc83828dab3dd436a4f81830e045a7bfc02b00c13df63bd86d48d671df43594f7b87020dd2365cf670d951b1636287590db53de608b80611eef1afc7bac77b0d411aee0d081030d9a1df435d4f738f061d92144c07705113dc602881169edf0c4c01a81f29edb1a6c36e4f6b8382150a3a8c7850d6f1dfc3a8420d8dba028c34d86b6840b0814007820c9ed3074c10a46eb81461bac7b3c77b0d613d9602080949ec702a41bc4f6180b607541114f259e4a1a2a7afc05b03aa08923b0c7890c2e1a7634e87609ebb05041c14f5b8cb23d663458ee99dd21a0277cc03f1df13d5e06b82ec9eab11742194f53838e0e0a0f0c1df03c2194a79ecf3d15213d46032814a9e9f049c1964f4d8cb6169c3404f4b8cb21a327a4c1b702f93ce679c87068deb1dfc37a4f47821a3d0e32a8f429e8b199c1db84ac9e870bec18d4f419e22009a79fc043040d3cf627b8a808ed31da431e47298eee1ca279dc0dd07053ce63c187709e6f036c174472d8f061cb237bc7770ded3cd617380b69e67187c3424f318042008c2af4f2f811206fc0bc4f2d837a02240bc4f2b8c821a12794c5e7081210ca793c6891e4b1854241c7810f061d6a23cc4790156120a791c00d00460eaa0ecc1d903ae0d6a790c35b1e3f01dc0eb82868633195418c4f1d9e3a37941ea8dde9e3b3c646f383d91bb93c6e16986d50ef61baa78cc3eb07a6378a78bc7590d893c5617e83189e2702bc05980269e2307640ed8652898719cc261805d08a20f0a787c05d08a20f02786c45b016d11a621e84689e17029c05881ca9e1314ec783c44d09013c1602b80d704c6019a781c05704ce019a780c0db05dd3bfe08381f9004d1326264864909853bf602e838b07853bee22584809df3015c06c80669def112c1e04ef58c861a12779c1dd05093bc63b9873d8efe1cf2777c6431ddb17bc3424eeb8ca2192410f832c9dd31dc4773c7830f013b96326864904461652771c2cd0c393b8617c834c9dbf07741154edd89b213845f54edb89b213845b04ed9866e0d044ee4ed7859a0a6276ac46308ca30d2769c3b707e5) (ReplayFast.packedGroup 6 0x150a8b5c3f90b9d45a632d8680a2cf19dc3295165874a458e2a68564a2c3049c33b915f891213b485584caa2bb0e8c2d98564a2b7173c3a88688a2b31964340515782f205dc0208098a2ab102421c50a98a9a42a42e751538a9a454639d87370b9d453e2a985cea29b17bc04982b8a29707b416482a0a02b01e403b9014a2931c743af514782760e0a8a2c07900e6007c00583af0869450e45e84f7112d398640d80ff0f6538a671483231cc145060f6856ca27f1414278513b88c618526fac07900ea13c26f8d13b1bea10546f8513b882e10647194fff83023ffa003c705000d22361718f528f5744ec88e87ab111a13fc4408dfb227e140470e8870a27f1734057860a911b44ec88e87ab227e223489b850110e144fe89d911d09fe1eaa89ecee70d1544de03c8073003e002c89b47ab80f201cc00f800b0f421e6c27e8797227a1eac89bc5e7226d44f627e87971c3a02bc2e68dfb0c1544ee27d911d09ee1e6a88ec07300ea447289cc5e30bca183270ec5eb1c3944de1d78438a26b1d0437c4e4580e601dc16e8e449bdb01cc03a913482c7386c0b18dec9c3b01e40398471086d38062a685669bf701e403a851109e137be03b8dfb1bde058c0b28e1c9bdf37ec03980771bde05847005135838205e2899c5b10acd44c60148060a25f15ec329512d8d3a1852895c073001601dc00e868505720aec16a904c9c8b17b415c4e198e9a1c326fdc07300ee01d46fd8e4502d2386227ac07900ea122428f84f4a25302b400d911f0259449e7828382a24b145c2a05123890210da890c01b00161954089511f80f201d47f0511d837205e288dc07300ea44660dd8178a22f01cc88ac07502f1444e0ee8224a223075412b8224a21f283c1d18a02a21b18d431c84aca217078c0f28652a213037c23f51078466073c0f95105821e0c7a881c0d1054a0262880c6610d1543fe06d90fd831e02da87dc0db21f3064405b50f788b20f1a87ac2a321e7075c14250f1a1e2374c11e8e80a1e3094411b824f1b8d439602c90e4a1df122483f50ed8a9a15aa875cfc9016e01d41ad50e98c2e439e34e8778a1cb017426450e38b2208aa870cfbb00fd028e02880a2a1bf012c01350dd8aae19d432950db81561a5430550d985b617bc36fc08b057109e615f82d10dbe09e286bc00f00cd435625d8193832603bc09650d3896a434622b83c6a157114485550cf832a0d641b850cd86b20a12865c25d05d943260688098a18f024c0be50c588fa150a861c5bb0b5a270a860c9c90b6a2c5285ed0bd070542fe22d860ca17b3f4c2a350bb8a96159a85cc577216f1cd439d4f958a963e5285ac10d063542ce2da8680a163122427750af81d60572856c5e50d0942ae1c983c2a153159438e8752876707a418c43a9875200441d950a781a60262852c045084e0e341d550a3874a1592846c659211942862049036a13f0bf41ad509d85fa0c7284dc2fd0635426609390978cee132a84ac2fb0639424e39b86e0a123055c847c40909e542362d98680a1171954342508985020d6a843c50509dd42163228684a10710242765081880a13b283fc15709dd41f632a905ca0f70b8c1c1507983f6409a83bc1bf0a8541d62fe80b7037e41ce23b8542837f06fc0d780b6a0d7102483584eca0e31b9c386506fa0b2150a836c5b90d0141ae3218fe8a0d30b741c1506785ee0d42832c07100de417a831c7750ea541862268477016d417e2a685d4a0bb17a4342505b88aa18227d1c3591f45416603980cf016d415e0068202a0ab3cb405b807302f1407606e901ca0a7064406e8fd0a09f00c402880bd209e045c828c6bf0d55413e0b4807ea09b1954104504b8072025a824c629208f113c30450458a3a410e24484eca083064c077815ca07f17bc21c503d815618342aa860aa0770ba4177862704dd401e80882ec834701fc80381a2a07303d417e815ca057035c01f902aa06f122428684eca06b04b425b814c82db03ac0c5816d02b940ce102820705fe0c6a07bc15d01ee13b2818c63f0d093fae2ae8fea8b0f161c2c68652a05f145c29f502d872e0e54329502b84d2019a814c4590785409e17d8318a04b01640cc80b6a047179c2f14fdb80b23f6a810c54b0ad518be3178684a03f0abc342501d8a76072a80dc35f016d3f4e0ce8fd2a033067478650178c1a182c80ac5550bc5404e2fb80b6a02317ac342500f81d204b2806c02b00c1402e0cc80591ec940260d18081200f1ab43665005807a019a801c391075d3ffe014816303413fe622d8ff89fe7115c7f946bd87160f02357c4571ffd040e03f81030d7a1aba7c0c5550b291b161918f810d8a0862800c5e50bc53ffe25f83c69fe70e2c7f94ffd9f36068a7fdc45707813c6678c8f689ff31a543064ff786463e027fac2f706993fce25f83c09fe300941044fef82321a5e78b86969fdb18ac3424fd7871612d41e04f119e22081a7e2c5e30aba082a7c4cf1104153c762f482b69e331b6c38183429dff1a541bb478386461dfe7b486c51f011df606680668ef7034c21680988eef0e2c1d7476f8bd20ae21c8c391071e194a159c043056610c404c476d85661a123b5cf6d0d5201823b4c0dd08f50836029820c8987130c2624765821e3bfa3b1c5971e39045e0c181168eb301747eb475580d63f123a7c2c31f111d2e1f68f1880c3)) (q (ReplayFast.packedGroup 6 0x2aa2922d24515954a9e9468ac8a54b06ac05b52a388ba1852950c4df0d014a7e33984c0a53b11742a1529b846215da94cc4e309814a5e2d09168a52b16847ad5293867a2f82948c32f17214a3e06e8480a51b0cdc556528b8b5a185a944c4550c154a1e19e8c08a50b0f342ba52838d6e4a063ae8614a4ff1984344527d8a9a3a6a93dc0df05e149e613882a304dd1d8e24686528e971d8c3a5527786722ab293ac33d18bd49ce02583aea4e30cbc5ac526f86760cf451a526d8682238a4fdc33913f549ae4718339122149a61d28d66a3ef47dc0a55267867a49961978838a41b48343fa52639dde13ba930c3b70ae9497e2d68ee8a4bb4564340865d1609496e26d8af8a4b33bd4277525798160cbc5c05211867a484292ac32f1719494e4a883371269494619e8beca4834904606524f867a2fc2926c32d06ed492e3c48fa4a493174c923c74d0f121a2a922c337155d490e19e8cbaa4830cf465e523f88e248f60e38542a477317c19e8bdca4730cf445d523799560cf45fe5235867a2fe264ec5a7193948ce1998b6ea46332ac1998b72a45f15cc774522d867a31da915d06322d148a619f89faa44f16bc8b2522586662cea911c337122148860ee828ca43f02a4146802102b948761998b58a4372b4455a8337164d48664bb8333125d485e6968d870a66360290ac89306662092909c97724130cf44a54d2b9f721a2a29ad2090a5e14d4695521186662cfa907c7f5102e483619b87eca4170cdc55c52099a5214cc6c146b181821ac21d6c04b0759068e05e81a2a06b066c81a50b98b3242e26d4c0bd1b5147163308574800b0b0400251a988ba46a28dcc5e92389020e0198082a36b014c8dc4ffd87ba3ff28d9d1b32369441e01691069b5700c46d550cb81ae432a903c59921753bfe0ce8efea03b064480e411780a2045a3aac0bb0ea91df601c877c9faf3f5c9008098a40b010c1055203882200941cc907f051548060078286a3ff055c27851fd82ae44ce277865106b501b6036806f20cd3f5e0558287004a10427b6c4571fad3a7e0f8829e9d3707bc8994dc9858a0e0a14ec7570dd20a722cfc59f03da42ea113c1d5044d1dae32785948d8f002400c8dc8813f0c8c11e80e30056027c7b880a1013a1dac10c409f805608f43638f171eda1a9c10c809f00c1372602e8e9f00ae37241e883af1d3547ee328832ca3f3095c7b051f7a01e05328fac4550bbe18228f9c51f216147c60238112a3df206c46487b310ee03fc1d38d06a3db199c32e8663198547ae2d791e6a35f16bc2d185b9196d46a61eb91ba8ec746a43b1474ba352379c3a58de8a35346bc8d451e98cee12fc19651e78b7a16e45164c3d874630f28f2ce131bb6438601490e0a3c715b48f0d1490c2d412e066904aa3bf075c10351dd832e42ba8edc559004d3ba632c8ee90d1147661c58ef6a3af0d6c1bc51d58b0240a28e9c1dd050d438605d90e100c147460608060920f47448e988f903de241a8e9c1eb03da247a8e8c8e111e207c447151cf85d217b417851cd8056030c03051cba3962f742698c00a397133c26b8be6a39306641bb51c783aa08aa8e2c281056d42e62a590b92175470e0228094a383470443f84d710f5470626e84d3113546fe321863f0995187e059861f0c1536a60188da8a21b073c88651bd90020edc40643ab883e0eaa8ddd1bb07c60fa476551bb9d720fbc75e500987d235826d5c169017a02026d4c1692011369e6d38dab079636a28dcc06b058202fc35c51a780ba016c33985949b370f2c6cd4ffd87aa469a388d0e70c291b2600a800902251ac67fe806081070a5c0414215839e0852285c2771dc1028e36487110a150006061823905821ac405186a1000201828dbc3d907ca37528dad1b51d760fc475e51b587ce0fa476651b387a20f741ed8ec4a36335bc1f18d60a35f0f6c1eb83dd1da108360e9820c9f1f0b0c7c746ed8da61bb28d6cde3079a376a8c0c5ed0d09443611791809cab44342ba462b8166029c315842108f9394e72983d71ca946ae7fe86dca35346a41f683ef1d9946a676483f11d95469e1e78dd6a34b193432384c69ba7374c6e351a38c5a172a8d0c54b0ac9467e2f780930875467600c80090bd60eb28cac0b3003246528cdc38907f546663f2881703e223128cbc1f10ad946562f585e50821464e00c8009075d46460a58149021a3c2a8c7c0b30162017402c852b0912131a8c6c0b3014e12042f5847a9ba708bc6e9518b82ae05da8c4c2a305d1461e02d805905f60cb28c2c4f71049460e02d9183049e092472f518380b6015c6dd82431b5d4606160820ca2ff193432881e6a2fb3c4c1e141e183c2088a8bdc48b191f0e6c3294bbf814e02941c68049004d2e8607984bd025922962009044908b196c32f88a50a2e323c8bd8bbf108e21145978bab0c0a0dbc05b84fd174211cc0e28542a2f7229432f836b0a2e45ec8778938a2f7197c1b584ff16b545e632a8eeca2db07248b64c8f8696229428b86571bf61224858903708aa138c647517788aa17741cd8410991f145c89284c521ca06fc8204c2b891245d2452c65b0cba197c5b488a3114a323c288836f0c0a02dc62884ff09fa30aa8bac6370c6a13bc276814f07f20d3c70c85cea2e7053c1fc84f0985730ac4c0847320ed45c60448436a2df0cf4580516d88e6) (q (ReplayFast.packedGroup 6 0x4d1e3d4888b06c22b141b58aa9066e2bd299fc4f7126549d619e893aa4c31de43a38574a497084c731522d962e167458e488b91161ea420e86df07f248b423892ed120625cc48c915112dd48b61fc87a91116498491692ed12ee252c199835d125d48b61fc87a91116498491683f90f52222c930833d12ee31fc6348c5f21de47f42a68c5304ea492c2ea526195e2246457b8aed15d643bc8fe8ae904ea417c925c74d2495424e2a9926091171ea420e84010dbe49d4238853f099a150c03c83f921264d1c9ab935903e24d44445933f17c54d66238854311064cfc5ef535788e2150c3f0933f14c94d1e23885430ffa4cfc5625093a12648b49ab833d18d245460f89150a1274d645208af115da2bd42a693470b2e45643b9873d0d6e424c8a781ed15de17044de535995ee0cf463f52758f5249d49ac84fb18be2f741ae833316a54d663d49354a4eb4d5427d9274a6af0cf4543535589f62baa9a9c4fb18c14d3e18193498cea0cb2275c4eb0ca51ea627f841d0dbe1ea49a792ed2692249c48681f113464d4623883f922a315348a8534f8f5213fc976934b89ee263a9a4d2ed132d4b8627b8caa8f5313fc20e840100f24d24970934b08e2150c97687a9067a4cfc4a9534ba5da13dc4c552e1a69213fc20e84010dbe01e49a5934f25da4d442a6847107f24d4c9aa92e0a6a715349a9935583e245468a89092a6a70d7447f535188e2150c4a887a3267d4d3e9a5934909fe4bb49a784f7066624ca9a7c4f706ba253a9a5c33d269313fc9a492ed12454d2627f934907f24d2a9a6c4f712394d2e8a99320a6934bb448f5347833e18cc16285cf0eae1c4c1bf50938a9a43b42b3839f0b2e10ec319807b058a173c84982a0a68b02240db8178a68712249a0c677024e131299fd16d036a02da99ec4710a854cee79a8382949f0cf4527533788e214fa995c2e5016d4c862d99164883b1b7c20e836b06c24c849959337125e252c1978918a66f1074995933706c20dac99d8b3506662f9a99dc36b0a020cbc5a353398a02307a99bd32b266b140456b532b8dbe107427f932b06d60d84990933109fa0cbc496533389fa257a998c4fd12914cae99084fd122d4c868fe85fd2405484e19b8aca883b10748fe932b26422464909932f86ba4862909c41d23fa4c84909932b883a4c842808ad723fa309c19e932525ef0d7497b5321a3fa13f427f891723fa13fc27e896709fe13f497a9320a6470ccc5aa52f786662d1a971c33d17994b760e38540a49b0cf44a852018666295a647c399191d41be0a784ee9faf134c26e8c80883b1b7c1fc827525ba4bdc97181e3083a25ca0f1d06f24023f5c8e9920302ae05e405a840b1e2613bc0bd81e30c9204bc0dc924c883b240c4ad896f03e2417c3a987570e3a1ba4876841d053d4bde0af8501264629bc56b8c1f184e153482f81f10ea61c742d98566a5bb13f427f92dd25da259a96ec6df1fae13f427b84ff25ba4cac97692f6a6573f5c900906f09fa13dc27f92dd23a64c84901815702f202d42058f1309de05ec0f18649025e4932990c4ff260313f497f52dd922e4b7456d52e384ea0fe456b8af115da153482f875315ea1c748ae52e1866623ea96fc455016d4b760ab9118a2671924277506f80420a1a36fd06f22660dac1b0836d0d0a190c277835902ae1b7c96e92e30ff94b7627f87930f5e0cdc3c85133a0de100496e913302b24b7c970523ba4762baa970c07925c14b768378eef264141be97692dd06da1a1432184ef06b241bc60ed301183a256c27c896c983b13ec2808c1ca60313f427b84ff12b94b76976932b25ba4c02996c043012d4cae342864326430d642775301a6024c94990932992ee4c9e2808c26a64b2f34280894aa647308c2808972a6434c8419e8918a643140498fc33d15ad4c0627e84ff2602245a98ed2b915ea4bac5f352b9a5724aa2909d21312314c6e89a8314a0df01e42fe8411003202dc35a847720de0ae298cc32f16ed4c5e2cd9168a62b0cfc4fa53138892150a974c33d25d14b7616e8455056e0ae42088043004a025c069863325ba183a988c33d24d94c3e2b28ef122b14c3632e8bf68abf0e6c2af530b865e2d3a911d22312294c2619c89b8a60f2b0c19b8aa6a4530cf4914530584e6412c15e530386762822980c949067a259a97fc33d12912f4e19e8bd2a5fb0cfc4f752fb868226ea97cc49102b613ba97bc96725eb0d74199892ca5e7112420852f1867a2f42977c30321b911461c9845108214bb60ab92588dbf01e422a86dea5d70cbc5ae52e98676288a973c9cb066a2ada972c33b11ed4b8e428833d112548e691c8858a5c31a14322863f0dbe016402d924ca5bf100403c868505ba436432182b7057213bc211809102b218cc05b860f002e4b762e082088dbf1ad436f80b6a5b7003c1d752d989b21a0296bc66f0ca54b562248480a5a716fc2d38a26a5a3112429f5063a29e418c94b52cf867e2392966c333067e2772965c33f13b54b269129256a4df49bc60a52c786662dfa933c7530e3a458a907d20f24ce4b164348333103d4b0e0ca8374a583306419d8a36a57f0d044de52bd867a0cfc50052bb8022082295cc33d06662cd2912c33d24494ade604833716fd4ad616a82bca567122c01352b1867a3032957c33715994ab6332868aa5572bd4954cac5066e) (ReplayFast.packedGroup 6 0x30d49a293a7a83a4e9aa1cc157004a0d7c87784890a3a13cc9d38f2d082150de5958c1b065e2e52985d30b17b150d68e5865106064eac83f94338a420ddaa01c13d280550c633b8f4ea85f17ac21d542b89ee504aa13c48b21b9504e8e58c5f284e4f7c57a941306ba2d72a09cc7718fe15340ab8893112e0d7c27c8c271e5a02dc20088a509e6314c24294130f0e3e923a8d3d50ea21742a13cc5f27be2bd45f38893112e055c27c8c27065e2d74181835b06d24d147e48401203247fa8e5d1cb284e50ac9f28b07285e0ccc1ae8b6ea85f472ca15942727ca50b691a8b06a8570d84a1391cb09ee2f7c9f29429867a2bb2a13d1cb284b328c27b8c68a3974c248e554239ee642eaa00d4011dad4c6698c8b0ea6af29ac9ab8a4aa5234a44593530ba6162b92355c7150d554bae0ff831ca5530cf45325267a4ce501a946c5eb0871472e1b091caa47716d4a1051cba7ca4aa491d91cb25d60cf41b593e5255248ec8e5928d25d732ac5498c83161e07c4975836b16ed4bae17a866b2831472e6008a6717fa2fac56481f123961974a10859b0b5a2fec2fc8bfea55313dc9f2942325d60dac19e92a8a5d72bd41b592eaa8472f9c5ed8ac514ca2f8c8e5865d03e250842cd85ad17c217e45f254218d023bc4700541f85de034406d8178936b07c44da53fd82ae0d8479688af27fa19441ad835f1f925076200845b23fd506e89e875aa3c316c416791e11c0150662a684870d321cec37990ed093a0c52a0bc08f02f94ffe0ab840527fd505627b8c6aa8270bd4335873ea82313dc63c540f89ee2bdaa06cf971c0126d64da8a4ca817501c3a8868ea81316bc8f15247a48e501e2a685d0a80b07c414f9401a8023802a01c12f098d4ffe9ff939283c7055c0f184f0a757055c83f84f3033a4eaaa00c6e90e894ffe085808f02f54ff60ab84f320fe10049fdc19d0a554fe62148178a7ef452430e53dd82ae4f729fac5530cd2084c2bb53f38a46100427853f183e23afe2ce90ba879340b41e44e1187423b0475f84171c214fbe853905302f14fb6055852aa7bf055c9ef53eb90b20cdc41553e9876e3b329f3c33716e94b5e24592d69eab0fe47aa50e785964564873861ca7cb0bf485a52e1a5c231da9f1c48b0ca54f861fc839f08654f7e17e93dd9e423c529edc2cd0c2d30de63084fd186d30ce27e8c32a7b307542ca53d795ca13f457a53d389ee13e456b4adb95d613f456d53d1a7a64f429eac6650d114f4e27b84f9184d4f4662f84fd18694f3e2298410a79b0ccc5a853cb89124e0a9e4c32f17e94f1e0dc907aa78b05dc0bd80cf01314c2628f90ee936f26dc19b9308936f26dc1a08aa4a787197c32d8b56a783138463053bf89b62dda9decb5d0662284a9ddc33f0666274a9dcc33313ad4ede2708bdca76b4ed458784db15e94ed627093b389be2baa9d8c4df16a54ebe4e7938da71a0cbc19889fe939f0cf419f8333139d4eb619e833f13e14eae229852aa24701cc03c80a5015e448a9d0c05700b2052a9ced3a109b613849ce53a7802e02da9d0d3a709be4e829d4c1b902ee064c0a353a79892136462f53a580b2015c0a453a380ea00749b153a189a2320a9cfc33310554e7626a8c529713196432f865b17114e6e2a985d0a733118c38852e7a5ce2b4a9cbc18f02ed430e06882eca183430c86053958b722c828a8d15115a94e4e184830b004d4e4603a807302f54e3e2328ee2a71b277c19d8b42a7170ccc41f5389871a10429c3c5a10c294e1698c8333067a2ce29c1c595270311641e0537f86662de29bec19f06fd1ca6394875e98b7316c27b84fb12e5316e62d84ff13154dee8cb91491dc54de62f88684a6ef0edc8e253758a96481c39d87411dce1cd43bc927f238a129494b5373808202529b8c6e30ee54dbe19e8b24a6db019c0a5536b8c760c529b4c6750ab2194a98cd31918014d9e02080d101294d961a089bea6c70a1c1ad520ba4162b529b0c333067e27629afc5b309c2159c9aecef10d014d6e1f583e507b23ae29acc4fb0f5d4d5e1978a5aa6a308742ac81e692bf4d4427c84fb12bd25264a48bcf0a02253a4a4c4f909f625229a8cc2f0a02261a9a3d34715b6140448e534789f213ec48b532f85c609b28a7d14f0ea24402993c2d9057948ae8a7859b24554c1e0f881ef13594c061998b82a5ef34cc34252e3871a49ca955c33314a548664e18339155d29761998a5ca4130cf46015151868227323d4c0cf01291b7e19e89f6883b10742f685eb0f521b7c1b5927106c2454490c8918a2a34aac993850125c51b7e8a8841d0bda17ac36f87a925ee25dc9979208a5ef4bdc20e87a90a0217ac61352f7a2a21ea420e85eb0a024bdc97152f58a0229ba8a8c41d0bda17ac36f87a915ae140448c47a9883a17b42f587a924e20d8427f91510bd64bd497fc4fd12cd4bd62f59300a4e347f422a9202a2a30d842f5836b22a213f4572515189fa4c1a4b1c4fd12c51ea627e87a9083a17b42f586df09fe17ac4b385eb25ea4bfa7e1c4870d3126d60f789b4920313fc48047a9883a17b42f586df0f51222e00782228f5313f42f584ff122d1b7e0f191fc883b1074445836d268e0d843d484010dbe01e41fc915117be2f8c53288511f85454620e888b268e1ea41b586df24e20db41b58401065e01e41fc8a5116aa20947e1cfc322a1)))) (q (q (ReplayFast.packedGroup 6 0x173a14ec59d1981078e0f281e3053a19443228685232a07940f1829d0c8a1a1432881c1274e17c214ec1e302ae48cc88141e3a74612bc14e81571e5e078a52eca5d066e29a619e8ab294bb4844567429da16a480c0ab84af1e420d6c938827523a601eca0f93dd09fa0a7452e93ef14d21dcc9af86e316423a7c54e4a698cb245648598597067a09b44e44a5d95a22f5c912833306d22d0214ed203216a055c257835b04ea49c403d93dd09fa16b4534829d1eb64dba14ec5ad095e3d6c14e8a7b244a0da452e429d82ae0d6c13a84af059a501414e8ae694d316b45368acf182e29a474f937122b14fbe19e8b2894db16b47ad8ad5280a29b29eed3dd27f24fbc9e653f9867a2bc29f7c5ad1eb62bdca028a88a7bb2b145f28be314ca16b4a0253cd867a2bca9d9d43b06314eae8749158a6f32f9419b8b5aa407079490186510c8a4de434293a3232b055c279919527552de607d8b78a75737b40e0907f0a26143c99d5379a40619149bc86450ca207949d181c10d0a4e9e0ab93f909e54e8e32893a3264607929d1c3030ca2079483f851306ed4d1627e8af0a647144483f50ef8a1a43ba901d34524054c6e55081f1164d4a0639e9280a5570e94a045271a2320792922c3ef19a9480e25792452406055c881c1e503824d8c1ad8179001e440c1c1520382ae078e1ad920306ee07940ab9363001e4f141ad91d3004a005c9d181e30376143c9f78547082204cc27986490659480e0f280b50a26480c8ff5245895e48cc92252558cc629643445245a48a3054912836924aa42d45914f2f8bd607940ab8f2f002e4d8a922d24503ca055c1ad8275244a144c1b491ff07f2417c3a687890d16497e331866516d549160f288dd248a17ac797c15725da0d6c797850f0a263f22922caa318363324166829d83ca055c1ad8275244a144c0d791ff02f20fe403d829d20bd37266e48616a46b14147b5523386be48969d181e502ae4d8c7978017016e100428791fea3973dcc9034fd7874a16dc8a04f3f88e611ac05b44af83ca4e8c0ab851126c60db48ff801724e23cbc9f980b688530ccc58341e583ca12bc6518f3f03ca12bc65193dd160e3f5c9a284289faf0d7491a442983ca12bc62b91cb09fa30bc9fe84289e7f0bf41819233160d30d627b8c64895f13dc257830305fa30d40f28fd69e5b075c79f44afa74612bc0f284f709f2307c0ab93631e5a0d7c9d34fd7a6462bb2257cc3503ca48949a291cb186a50cc27b81e51fae31ac625815727561964283835b090a19248e9868d0f0e1cbc257811506593f5e7eb84d7189548c627b8bdea44b0c0c17e91dba44a49125bcc07b02f907960f282fd0606476c5bc923116152de69d98b79186a476c0f2830305e6497c1998b53092e126498d525f83ca4ecc61a91db06064aaa5bcd3b3186a472c8ed81e506061914328907f0a0a0ccc5a98b7909fa497c5a4901116e94ece61a91db03ca0bf41818aad0cbe472c588854d0ca2055c83f84f30a0a0fe48ad532f89ee2bc298dc1f1263643b28edc1e523b6447c61a932f02ae19442798303066613dc27c882527fe2d1a997d1db223e4c240ab81e50ca213cc87782fd0c964cbc266918f27fe4f4a997c1e523b643bc2829309186a0bf432284f727a62bdc808925f15e54aa634e938ea3b7079432891db286a07928edc361275542362d78cae96e719cc32987518aae476a0f2c1e50ea230d484692a906660d745b952a983ca1d448469236a4133e5c7a5508da4124234a1c939ca413472c8468c350ea2055c1ae835b04ea3c840f2833f06662de44eb935f22b2165c2d6932f16e942368e58c3503ca1d440ab934506b609d49ce920926be423290ed369004d07963a881e5216a2c2a0f2cc350ea242d457581e5243a134ca1c8af8a43b1d445228c35243a19644d589c1037241ec586923b8b5a3d6a0f2c751216a30d49d990b50ea230d49538751216a30d4522921d0cb226ac4e0868702ae4d149b1835b2756009410d827503ca19249af931722b22c242cb9382a43b1d448e593dd16214806012820694b33eac25749ab83da48ea3a8d2a928724aa461a9413216a055c1ae8f2106b61d444d584d709ba4f324d5c35d243a480413a815706ba4d7c199833f22b226ac2cb85ad265e296290ec35d0cb207c427b921d06ba5084199833f0b2e16b44e9932f16b51d461ae827509ee2aa45748af10a0e15343a8540ba0f626fa9afc7730ee21adc773905f1e960fe489f52a9a5524d160ab848921de4d8c27985210a3a005c0128411268a43aa954d413281630d49af84f725514d7e32c81f109ee0cf45f1854d26bd502ea0990b502ae0d6c13a84f715e22ba4283940aa867504c343943d286643baa1ed4130d0e10a60ab93ab06b60ddc321819d031e13c40f1817908521a12a1cd3a302ae50e49b1543b83ee07fc013542b93e20cdc4e9541389ee504a52eca5d14994cbe8e9932ea83b273419989e0a827472ca098c3502ae0d747908b5f06663c5457b520ba4160ccc19e8b44a82730d48e584f702ae3c845f48f1527bf0cf457b4c35a84a504ca1593df0ca222f445d815709e613f49ff8c349f873f0c39d53dfa83a50ac9ef8b0f239632cca098a9303e222f4655815706ba4d8c5bb82f50cca50e4a0c8c82a83b50ac60093df161e22f4a098157065e4d8c5bb836909fa) (q (ReplayFast.packedGroup 6 0x542c4578597117654342ff88bf22b21dcc39e856d074a21faa86c79f1136542c45785971176184433980b3116e182ca10865f1056461c1b29238aa1722ec3cf889b29fe1f2402e805b00b2015c8d3826f0aaa4694a8488af03d222dc266882b0b5a197ca105239a4722012a84c05b00b2541e32786470659541617b8698aa0709bc16a820a8f3f1e7c25084e4aa0322ec34085ad115d1e7e02c80570296052443f9501021a1e7aa80c8bb002a00244028113067a06e442c54ff91760cfc19c880510563d1ca7954fda80e07a413a82b6a9f7025c15e54f98cea461aa7bc415095d53d685a94f390fe1e7e27f879ea9e312848e08893099e22eaa74c591044946ae7a18208a173198485c40058646001281fc093207d020e05f8082a2ab179c8aa40c1818246aaa46c67701e60cb49f1948ca9cf060c08c46db8db61a9c001c0610006085a9f4c03d1e81484616d80b69da713f45ac4a6983f60c6241ac4e3224920ce53494e916b220d441983671e7e13f45a64a69967e2e34a74845d24220d0455989db14d213342718b5916ce1974a7894e717161de42fc84710e322e145a685a707423b4a534cb8d29d229a4892845d16ce1364a788b8b0bf218945c290f70b4e4fa2a78c65d0b72136434087790d3a3b8c52b81fb288624daa77c12d06020c6aa76c4cd0a8d53ae03280b6a9d329a4a6a54e78d023d342dc8b850bf22e2a534ca691719536e06e8f6494d314440c794db06e22cfc41a8833038a02dc227853f027a426c53454e58392535aa71c1b3038a538249bc93709fe2d62a70c5fd016d537e0fd8f14a9bb100427654db83820d8441988350392535c28d81b508aa536607b84f0a9af0d9c05b54d58a22150aa69c045009205d2a68c0ab0c15533e05a860aa99b01cc03c8438a99701d403c84f2a8fb46cc6ec947d1bd104a609484c729061312a2fd45128bd532603a8079015a3f8c6fa539389ca051a08fc11f0659054e12c832c81f34e4c013810502a6123407c54c78cea087c9c154c5819a0262a61c14102f953060e0907aa97f4e1495354bd866e0cf455c54bb8436079aa5cc1bb02ea05340a184e30325465632c91948b1f163c32954b7838205f2a5ac19d06e9411627684f3208a065c05b54b38cea1652a58c1bd07054efe092814aa7634ec49df54af832a05e2a56c5f3051951ee88f947b004d52ae0c781748243122c1ce40f9824203e2a54c30328614f8e33b93e2992747b464954a7831e0dda981d30315c94bf697e8ac2a94b0754a18546ba8d64ba2a51c2fb21b9528613b82989c67137c71954958a1a42c21fbc45d07ed4af60ab81788ec719cc3b14f49866a296a735c07500ee0d6a026c10b009930de95e8c369ccf01e4a4a4e0d821a3d22704c4f71429380e7018e971c1a0a547354e039c060a4414b8e089c07380c1498e66a93f51448b3549d94ca13dc533549b889a14aa9e5c64927954f7e0aa93dea2cf12248b354999fc613c2a4bc1d70515415e0109056a92b0e34013411981c60462a49c2dd057952461dc839ca91f116426553b189c24ec2a46c059004d46568f69194a91711c48535489a31e4392a43c89309ee22eaa42c2252861520e22b83c2a8c35184551548193a613dc4eb547f85f6459a758c40508653aae086817693c30d0419b89e09b9f373c75583d11d6151f61e78ddea8f712440aa947b279e13caa3dc4ed09de10440aa8f12a8f3054427754778cea51443295471a8e22f9aa3ac7370ba151ce1c5945aa8e313dc600546fa06a050aa36ca1b06762fd2a35c4f7257d51a69b28ac728cf0cfc4f952bfa75a4afc56240f3865a03cc329546581520dd2a31cac104ee2c8aa30ccc704ee2f2aa2fc6770ec5517614285e282130424013545b85fe0c040135451860a51423bdc0450ef5516654984db150d515e0cd814aa8ab047c0a254538156183aa28c307004d11ee226847aa89f367c2558de2a7fb38b42558eb2a72f05bc0b8814c8003014c0005365867a4d92974d2e927f94af627b84f9185145460a893969477454495e8a3b0676306aa26c677091a0c1c329544ba76a0cf4a1e53c189be4f02a24c1272682132424583c2a88f50d45f35445812610daa21c10d063d510684c84e4a87f4ed4a1e833d065e4efe9df8b5ca87b4edc5f384db18014ede26f93b6a87306ec2a24b8997121a02a1aca1306762bd2a19c15109e5507e0959096a8270d347dc868ea1e343c412a8251047e36ea92fc65924bd4a960db92a4a813063c1ba5405942613f450453ff97b213f45f35151a2a22caa98acab906722732974d2e9262a30029fecb0f13820d04564538d88c24e329fcc0b106e94fbe0438178a7bf12442774c938cb6324a973c9b725cd4e361d084db1d814b9e9c692e6a7bb2b4c59382cf1395273e9ef8be8936f273c4db53cda71620729d3c48f08212a762388a9ca7474f345f2537187f210da9afc1e3099a07940dd815702f24d7c217842326df3bd4901535f8a8e0792938c7850e7a458a53ec4df09b229f2627c4df09b2313a719c4d917b538be21086849b2f38cc6cb83d71c5d49be8ac8681067a4c3264cc6590cba32625c9c6590cbe2e4a919c19302ed480e0ab84f2a32b1984648510381520dda859ca9b03e22c72797d26f16452b9e0f881ef13652a760dd854694f70e2c1e24a6d88de11dc87544af8a9a) (ReplayFast.packedGroup 6 0x7741115485840a3f649cfc2fb008e0c6a9c5c5ed056d4dd628884eea5a3143c96884eca61f4c3c599833d154d4c3e19b833315854a16093814aa4f30cb413882e120494996751945128614526025820a9317262c53c4f39a8b6009c083831a9d47155c1de85949c770beca529484931716cc53a496d83d2409a1cdc64d09de13cc1cd93ce92bb194432584c492671954a514905a50238023edc6152292159231dc98f0c76262471d8f39130e152c482898d0b421f6c94285e70e7a25741d18564920b17b42f28905130e262c2cd92650f0a440231dc8ef1c763ce44a78687131e18ec17185c120f609b40c7821f06f224cc78a8ea28c7738ec79c87db0bce25742f48905131e26344c385ad0cb20e8c23192790c3a25b4340930f0ee618ec39e8709232e15b448e82911e2a0d344a1496d92da263a93cc5ad0ebe1dd493c52858cb24a123edc98f131a261c2d6865913161f6c2f7890524ca4a163c2868aa4cb1cf435b8e01280e07c413b891d1e2a250a3edc98d1316263c4c385ad0cb2257434587850f121cf435b869d0fb548e610f94b308b2182a79cc98f130e16cc4b68659130e07a48ac94210ee6262c39e85e70ada0e8c4ae4e3b929e23bc71d8f38a41b16b41d284df0ada3bc48364e3b930e07a471d92651312263c32c9239241a263291cc98f0cb241ec2e0818f2471499671d9265131d4a0e3bc9316a4f325b434052658a9619643458f5b0f0a1e1c39e8739250a15a291cc2e30f42004c319844f016e1a2c23a878512ba1cf471d83a30ad9483634587850f0e1e2439e87750d3a15b434083df0c2944ce2d093749e73253c47789871e72261c4c7898d0b5a25b47ad4f398d0e3ce448e90271e2a414683d818f06f13ce6171898f0cb21e84009833312663ce41b1905104d601941ae8943016e17dc4c5924704ea09dc15b8904a0a317044c4854b041e166c32c85771fa31d1c3c491009ef701248014f3985c618cc139844f01b20d8c05b496d89be25b2751c33312393a3620784ec9c7716cc4c74de1a2023e5c9034dc98a9a1d043a694fd0acd367632c868b0f121a746e445cfa506173a45dc04b1ccd22be28f904291472e1c608832f1639226e829844b0981062e0c5815c90971c841fd4843831e3dea41fc0d900ae06747e841179b56414408b48378bbe182a418c32d107120ae16c820a902720ac009805900ae005400484e50296052408981b9102620b627b885090270cf444d45718ae2229a402c4f700251f6e30a94f722c51cfe02d80590e7d1e7e2dc88128e7f4fe4181832c8ae30cf442a44a9802615c439f84dd0952470442880130ae21cfc26e8677066e209239fc57129e21cfa349c6490d2641fa2b8c571290d1cfe2548869102e229c33b92648ae312a439f87f50ae2004c3cf88550a0e21bc33892c48f3f19dc962473f867a15c400984a9241a19dc33888bb100115c6254873f067a0cdc3f686750ce220342b8881c8e7f1fd4199881f0cea19c4430886f0ae3169c77444a9a90e20148e0882d029e20143ed883f0952004ca4386570ae21e7c1ae868d0f0a1c247d484f7108515c64558899090e195c9c5867506ba234442582f71f521c2c3ba872f0e7e1a042b884ac905b02cc40280b10fb614ac89947db8026521c254880511461f6a411c4f709f61e623edc66d0ce222843b9873d0c7e1a141998831115e1f6c27c88230bd620dc41681f1240d22be2f784f91045228e338801309ae367241fc4a90026521c41f86710f3d22867a688ae907f201445084a9290e192400984d70a0e0ccc41f867511a20d7442582f71145371627b889891471414277814f1e9a3ce41a748a18a0a12a4a43864900b2015c4558333104e0cfc3e3835d114205240a5816d09dd228602d88050cea2284a43863f00ae002400b84cd252a228c171826b2302082a6cec333104d12a634884a8917f121c25644a9a90e004c402880109ae02cc058852b103a141c254805b00ba3a3402b8de100b238ec1bd8017064608f43f687b71e323a8c1ae82851dd2165c93c44a980262014400881d0a0e02cc058852b290e135c02d8057095248e46e244a98cae016402b922f101a19d43f688bf0952367491cc3dd1dd122fe7a5832314b122ee283881c91730f4476148b38e120d3a43fc015001221fa457c333106120160098805113713dc4494805900a20ae00984f70ff9201600986770f3f0ccc8c2401391761e7c44d882b100a004c33b939e802722ec009882b100a194402d8059065a4e7a43fc14b029206e408940139176004c45c887f11661e7c44d805d00b2131c26584cd0a0a22bc94b482b802622e445d887f1166196c3cf889b00ba016441594f50ca2131c26584cd0a0a5404457c7711dce49fc3e488be9057192ca7a47c98cde017402c8489116d004e3cf889b115e20ac33b9187115e20ac00984cd0f3e226c33b88bb29fe1f2402e805b00b2015c91c82e3065a0d941388651117e165c84c93eb8a0a3ba2009c79f113619dc02e805b00b200240098017234a131c3218651291922de28f84ca915f22eca7f87c9066e216483d81b929e521fe3cf889b117653fc3e4805b00ae21fc45c85c1234e09c4a8482e327d521fe02b94ff0f92542c457887f00b6543ca8681e904d60b142cb88bb25163d6c3ae88bf0e7a17fc99088b6aa1f22ec26f887eaa1b))) (q (ReplayFast.packedGroup 6 0x172c0be84db0a8e3be43188d332ac633daab2c169120d136e32a93b501fe136c26f898eaac705a415e8906aac3195401e820903ae0814341877d1e0a0ae2aafc6310b95555621180d3089211f2817d02f224a0644a6d52b9838215027b9cf730ac93c0e1998aec8cff064c1ae90408933126433f8145099a03ec3228655257255540329561276a4e74aaf85c30b0a3c0c134943107064ec409a83131a5e0c8c687555f81f61334aaa956100c61ddcaaf8d6aaac3071c53e8146aabf3bec1ef8d80aaab133407d8655029205340c681c703864ed49ce95152252555467483131a7a0f9caaccd6b2aaf012c3bb5555a73a01742e183bf016d54b61348382a57312640a284cd01f61954a9692b90706051c782826914fa555c69e552d8932133407d863f0c8654ec0a4814d2a5a071c0e1939d2a2a13048949018a573133431f8643038e04d4263939c8933556403195550eee4ae424c84cd0c7e190caa984c718a54ae6266863f0c864ae426f9553098d5556aac806500ae19fc0a284cd01f61a0caaa8d6b09360f341ef95531aea36040a38efb089611f40d994cd1e7d5556aac80650caa3c0c13082692abe55541898ac509be2b4aaafc63f0c8a1954699849b2aa60cb498e5555aabe0c4caaa555f8c8a1954a18955f09364c72aafc6551a823554189931d06fa137c6918ab7026a0c8c689555d87ce0fb46b2555b839e0b0410b5559899a03ec0a484992aa5555e18993b4aaab195495c8b02aaa7195498e81272572314aaa8c0ff15c9553e3568080aa67195458b80ff132d4a4632a9290a4af195492b8b16aa5f1954a97497d8caa25f457d552daa6a54b2626c01f2a6519fe626888d0cfd54c60d985190a814b4628a846f0a7d4ae67198655067a137c574473f89be4ae233fc4cd0cfe3134a98954b0e7e1444968554d867a200a968c4cd2a8e05142a093370a7e06ec1d486252a5a35aca6d849b10f91cfe2668c4d2a62551c31f873f06ea133462695470cfe19143218e6b25a202daaa5d5470c8a190ca9a93410a2e14548758374aa63133462695470cfe1954aa4920f2a6155263228e6b06e1551e0d9819d0a8154bea978b02aa6353841bb552f98a603fc4c15061931e03fc62f4c4da73a19fc26680fb0c86532ca98954491370644a9a863f0c86226c05b467f899a19fc23b8c4c8cff19fc03284cd01f619549ce9515287d19fe0e1907a828b54bc830867f02895516a9a863f0c863c3405b953f88b21302a98c1250322051a0a2d53f07b20fac1f883e51faa1334a98954502893f566b28ce31ade00fc3bb41459cc2133407d81452a8e41ec7ea8146aa8f1334a9a863f0c8604d480c84c49fab1954093943e828b54d40a28fd519bd55160328cdd19c611d41d45531aa62019423b8ce2aa633984a9a95452a6214faaa2c63f0c8611c41d48cdd2a8a04d429d84c4aa8b14342a05543816a3c32aa0d2a5016e065c0bb553faa7e1264a9e553f893216cc2dc8c66aa7b31a42d78c7a832318fc3218191031a1312a9dc1b9029954e6a9c85a10b5a318aa9ccc670b3631ba0a2c63f0c86049426281910289398607d86552722398444b55358c7e190c02c805d098d54ce341800b00f210dc1d8506181f6195433f8b0318a603fc4c188a7191222a4266939d037616bc2a0854702ee325c0cb906092fb03fc4be552faa66126ca975533aa5e137ca9984cd2a5e19544e580ff11ee03ec26d8a23037654d2a99c5b72a6554de2fd92a4aa6b05f43be814caa671334a9780fb0caa137c26d83f123d62c5c6518cbb01fe265c0dd817d0a8e1df423883a919b954c628c8f0caa5f54bc2db85bf18d154be50785b3142531360e2854692ff19544bf8afd01fe3132624c643299525ee32a897b15f203fc624552d8caa21ec3ce80ff100154ae32a8bdb158e03fc4a6435185ee09dc1a8540da81a1a2aa94c2810506081aa93c2d7057954961628dc8a80309dca0041df8446077c18c5523896a3c3a8eec4f323ba13b2a2fd45f004d43ee22d90faa7ef4fdc2b65521881247fa740c4fd1481374e7408dd31b713a067408239046639b2740ce63048a3a02a8fc04f00a201546cc551d830e06046ca46ed81860afc0e8802d0522091416886ed03e5546e33b8127098d296624386631f4a141c2678a58a98b00e4a6255198086429aa8bd32109be4d72a8ac127029113ae275835aaa27116c305551181d603b4277550f8b321984793550d88e210caa85c5df050d540622583c684a35404128824b047e397aa80d5010462090c74055019cda08dc73154f7843e09b268ec53f01ba1502676d4f71a3a05a467654f782ca05846774f818c163e043064a7d80b2151c2a083831fa654042a08547089a049c02c819b2a160e0c19583652996190c32680d9001653dc03347e994fa1fa2a85c0d91dee007c05b5501aa020e0a2d4c5a929fd289e51689cb03e226ca2ddc1eb03da2c5a2d4c5a90b7628ac2d08a26aa0301642a3854122523f4a2ddc59b0b5a28c22d4c5a90b6a16ec65a54ffa9fa28b42d78a36a9fb16f42db8cbaa9ef18bc12e82690b2a1832a7ac8c90fd207c440d54a5805a5292a79c19506b203daa78d10b05093e6e7cd8060a94b091403054a381be11f2a46c0a9016a11f2a43c19702b909e60e8829104f1436e2f585e721b53dc606b83828d87060c3618f7083bb) (q (ReplayFast.packedGroup 6 0x469a3cad3910f2955be05581b701aa25544739575074a170412d8d3319aa34dc77e953f87ae34d2a9cc33d0666136ca9c5341867a0ccc26d93412a732fb459d885f17be03fc4a881b7234d4d06308833f067a0ccc18984db0c7e19142d6934117b627c459a88531e9e54dc8d380652ae94d060a283130b5a184427b849d2a7235f46c28d391ace172c025877704ce4d02a9cc33d06660c4c26d8655026e0504aba9441166e138ca5f54418c7e1914a9b832ca68335c41eb8ce4a50717d4a8b8ace9587545c56784f7159213f481b8409158548be9178505210545f62a585690e824a0a2cdc1671f51136e2cd818f0c7e19140e381c309b63d3c093836500b655bc31f86451e9e063c32191a700ea0074005801b003e01e40578fe3288216448be51a78c7e19147a7805b024e063c45b80b689b7070c2cd87ab09b6165c8d39573066654e28d3c18f0c82469c05b83bf20324d02a9cc5a70b662deaa9bc5cb28db087c2e153418c7e190c7d644db8b36063c0a286450caa3d6c26d93cd268201d403b91d6a683070c8e0c18f220f02dc4bdc63f0c8602cc4bd90192a7d25ee09b88b7816618fc3219019291d136e0e1818f0c7e190c4bd81370f5622dc26d80b6916f18fc321805d116d25ee31f86430d2a1314260912908b23f6a2cdc49b031e051432a897f1afa356c2cd859712f63d6c0e381c30372204c88387ab29c1441e32a8b0518aa03fc4c2497b8b96170c065897f028a19540e381b912f63e749a08fb588ca2c027cec56f045a18fc3228321043e351c19682c1043204d47be8ce50d4240322cdc97f0936051434186330b3636124bfc1c709c9166e31f86451c22441c0dc93410b36087c7ce832c8b3725fca9c859b12f9384632a8afb0b5a2c02626cef1240d126e0a28fb528da126c6268e11026e4702708ce111cc205147da946d09363134189863f0c8a04dc0a095752af655dc19688392a6d55de06d864300b647e4abb9019213155ee66a8d371a1e09540629579a01a3dde0718f77023554de7308b8116ba16742d780ff170e2e44a9b893aaaef017488883bf21fd55d66c08d3d19d255661eb83e32ab235d279bc3d71ae938460a28fb5093631340a0849b067e0ccc0a28fb5189a38446c08ce9018a403435086bf2ad204dc68d4e1189360cfc19e8333028a3ed4a368c4d0626384479b825719aa34dc062900d0d421afcab481371a1d3cde31f86450b6616e47a78b7f05c62cea708c5b3070227da626c3131b0a35f469c8f0507de339224dd46d028a126c0c880db2a8a1a0c32a807300f23134a6687ff1c221fea24dc64329963cdc7da946d0c82195424d9573234e16cc2dc8b150bf643faab9c6552ae316cc2d38b1289373ed46c0946d093608b409b81411a3633a407180c5201a1a8435f811b23830c848e05567964e559cab88d8108ca138c58755718caa16bc58b55678caa2c5c2d78d849e6f3984a3680db1e6e1954a36954b95ea138caa4c4f7161d3cde0c895448937036c07d8f370322126c3d595449e6f036c07d863f0c8a195432184e307024b9c7a7818f03963cdc178805b27221ad47868459213151b632a946d160655249b29566aa9308b432a946d16063ed4aa481370282552c6c08d1b19d2038c01580c500c21a8435f811b066e559e1c08ac6aa97195458185b315f5552632a8b0315f605142d98d84a8db51b4aa0cc532a5e06ec27b8c82a8db0cf41c08bdb2a5606ec8e4c4f717d5441eaa9946701fe441c19f81b911d9441e0dc952e9f6b47241c08fb5220e5504a33d46d067a519aaa0c3130c7e1914132825f1a1e0cb4697934106462daa883c63f0c8a19545818ac726ca0cdc12f832d15553ed61c091c901b6051432a8137026a35f467280c500563ed45818ac726ca0d04132825f00c234e46a386a30da6441c147903a9f6b051432a83131a7209947da9553040a4b9c67e80ff051e0ca4870823d1a8d4ef61eb8d70a6830ccc19e8b51166e03fc0dc8930a393126412f826504d2036c0a280fb0c8a50c49a08d7d2a6a351c0a48ce51a7244a406286dd06261a8c3699107051e0e048e490ff0bfa0bba9a0c49904be1914a1881372381496e0228436a383036c31f86550c86063c1c09549241e02dc1bb84db8a4e523a24dc63f0caa19149738f4f00b6552c9a095408933189c2e5414581f6133424c81452ace470492d934109b6049c24d53bb8caa4eec9de8af4a7774eec32a89bd95520ce44de5277867e49da26dc0fb099a4d04aa081c3032255ba24dc655276a136c24d556f8c7e190c26284c708ae532c05b55418322195497381cb024e03540a453418c7e19543219391037206dc97381272682131c22b9540a4b7559c0a284990caa554c92d956f03724ba426e946caadf1264aa995672add4706ab384cd2a6a4704453525b8caa496c574556f92f61374a97556d818a030c6ac556b89c22832ab4c0e30235559e0a281c5038e126426686552ace552c9735567828a06ec0e384990caa54bc9b2952a828b133407d814502993fc60258ff1075d558e156820494fb195457481271551051624c80fb028a29f2aa9c6551416314c19f8ae89df30cfc4e94a7d899a051c32a955314fa4e749da812709374ec419883331425051624c8145099a03ec24d877d02fa136c2a38ef91a4635ac24d84cd01f61a0c32a877d2ac2) (ReplayFast.packedGroup 6 0x126e04f81450caa126c2a184db15b222dc5658ac9123a26e497385b51652485a48ec5430caa2b2456582691e2d22de06b80570c7e190c45b806305aa09a4708891d00ea02dc6768139098236141df957299db18fc321948e923b150c07d865502ee2484676891f123a3c5e2d992169c2303ec31f86830caa190c0928195099605dc3bb8921087633b4675c91709fa246245bc0fb0caa22dc1b1819502ee1df4676926a916f035c02b863f0c861eac05b88b708b23f3a594c63f0c8a190c7a790990b0a171a56cc0d700ae150c32a864310062ba457d8ac715f22ca490b8269137e0ce4555836506c6497405b87730e7a13b4200840d15b22bfc1d3916289b7027c24d8543028a03ec0a6814309b61392594c65515f638442da940a89b7016425d8127024a44a47bb84db0caa16cc2df85b9138641ec58a44db8caa2ca44bd84db1eb62c62594c5430caa190c5948aa9155a485c26d8ab90cb213f4a8b8aa721062aca594c65f0caa25ec26d86810ef21a7416286271eb64a2c594497b99d23cdc6c044db8c4e172c2e182e10c0a02da24dc09f01f6126c26d814d123712dc0a148318b6604e46c244db81ae015c32a84db0ff2406226dc0d709b6049c894851d2049136e06b80fb0c7e19143418655028e138c26d8f4f04ba1df4033817d007e10ec9a344db833a035c02b864509b60de4735851d2035136e29387ab29ad126e04f80fb0caa2b1c24d84db0285126e32a880301f6190c24d8177123633b4068902508a613ca24dc19d01f6064c1ae904102fa034424d44db833a035c24dc6551002200c78641b799a60df466d411b88aa183204fc8311f3a136c08d849b028a25ec04f8c7b01fe269c0dc8c191e2e4a4204fc1450936046c26d8f9d106225ec18981b7028204dc2718f170b86172c2b7809f19d606e4232938499d71194830409f99c634dc68b825b013e35120dbc14502363e74418897b1cc20644a9a8ceb220e06dc0e18be701fe255a675cf9d2a6a06440a2811b106225ec73080fb06f60cbc675910701fe06dc06a9515127525ee7308655164e40bc0e28b0f12f611946be47559f761d52817c655102e25ec0c8910692f71954aa54831823620c44bd811b1f3a20c432a88171cc247024bdc65515ea0714aa44831823620c47ce8e6112f625dc67581c71fb713ec62f4ceb86263e7426d811b093618fc322865517ce4c74197833b19d650d24bdc8930c8a19540db81b9035625ec98e48319f3a046c730864501fe20c44628997036e06e40d5925712f753840938375116e43aa418c0ff06261a0c7ce84db0b2e046c32184f7093a15b439d8737106212bc1fc903727a2263c21b816f09e520c607f831309363e7426d811b1cc218fc32288310f5e268c4bd8957065e0cec49d88f719d73d3c093825b04c233aa4bdc1c30362404a418c1b910620cbc434897b182920c60db863f0c8a40bc9528fdb00b620c2817c6430bee116422d909917193e7608d954092f717dc95244db8236550424d86830c66046c0a284db062625ec6c281412ae925ee341863309b60c4c31f86432a7a25ec0a081351afa356c2638d390c2600f465d877724d125ee18986830c6625ec1f78d371a230fa41f783dd1aca555c6b7497baa7a338c66d8cd50c2632ec1d283d519ba555c66f44db8caa559a08dc49b028a1a0c32a84db22fa25ec5638acb0b66046c3198d851b022b4656884e308ca2b2208dd17d0caa136c4bd87f9158e126c31f8645268208b47bb83211e9e049c1a1825b04c21bf467591a70d7e033cab4811b1a213dde32a8acb0b662b14561caa50cbe2b0a580cac509ee2b224bdd17d09b6126c0a28655066e25ec3088b010b2e3c5c98e920f15561fc427184f715591fc619b86550fe235f42328f5b254e40bca5e4f178b96170ca2081371afa356c0658f9c960325ec3088337068245f424d81450c7e191432a8f1726ca2aac7088d85026e2c041964f17828a195478b8f770b7236146c090c189c611945564f778c7e19145808f4e9e2f184432a90c11b0a360423284e313812c060a2821f2ae62c024bdc34122fa126c0a286830caa25ec3198b15139216cc580cd85028255d40f4827292f745f40a286550b2e25ec9b28ae915f62c042e08afd0cb6545c7ad8aff0bea2c124bdc33722fa18fc322865512f62ad4740d5371e9d25ee26d93410b2e0cdc8be81450caa190c2e0897b263a2abc558865b0a9645a4a8b87730ef22acc39e87470bea45742ba8577297a48bc987497b8936136c9a08337068245f431f86451e9e049c02d825b04c225ec67580350236336c688956d1eee0182675ccd52ada55ba08dc683057a195467580e302361b0478b86ad0d4e47347408cca99d7345c66780cb201a1a8c3568cea92f7063c03980cf12f64162675c6830caa0af46758e8181060a5c740556f99aa55e468753418c7e191432a92e70b8e160c7a7517da6820cf426d849b0d0645f42cb86332a7316cc604517da6820cfc19e83330626136c24d863f0c8a1a0c8be8bdb13e22cd44298be51e9e049c319825b04c2469c66a8d0f017255e28bed53926820cf418984db0936051407d80ff0f2a45f4ab785712a562fcc0db81ab29c23d6c5fb517d867a0ccc341865525ce2d041d286330b8245f459e556f81f6136c19e80ff0f2a54e49a0833f062618fc3228f4f2ade))))) (q (q (q (ReplayFast.packedGroup 6 0x1de22b8d34b12ed126e27d84f712dd098e21d8437073e0fe485441538802143c2764117850246e415d80c981a2025a063c1fb056d027e78a909b008e54a201ac14501f6195404f80350626054c199833d018e032408b8a7d0fd6098c5ad907b2639098e3f58b550b5a3f1c3f587f116a5045e5ed955318962d4483d836518a248ec62a40c9818e00d40a9833f067a0ccc189809f028a03ec07f811701921e542b8952b02fa05dc06891c90a86065c78640c9828a027c01a831302a60ccc19e833f018e03fc08b80fb019220a4498882702ee065427b8fcb09362d82064c0c70d86027c83d8145006a0c4c0a98333067a0cfc07f811706ca03244c0898512fa196490640c9813e0d941ae80c70d860b5483d8145006a0c4c0a98333067a0cfc07f811702020b1407d939102fa05dc03d814f0cf6098c69080c91a6d098e17082d50c8218fc32286830c86095c1318265008643d493c80990802178c27692390a0a143c4018c8b252a321a401c5ad1dd213dc642467b951a263c5d940c981920cfc19e88030cf616b46458bb10d163ee47d448039a7a09a466a84f712391b0e04f8145006a0c4c0a98333067a0cfc06380ff022e03ec4ea88ed06ba0d940bb89e5143a053c7d485b58cb234aa174c78d0d15045e07d8fc705d216d408b88e51236275a2dacfc7058a1fac83d84f716de4aac5ba42e99f8e03ec2da87eb05d116d632a811725cd031e01a8153067e0cf404f80fb0706031c9d689f301fe200c0be88e6818f027c07d8383006a054c19e814506260ccc2da952b02fa2f6c07f80fd02022fb419f85b3074a1b0c4188d6b1a4635540638d6704ce139466e852d123b3e6c0d4483182fa010c32a83a9075e431c01292048d8734c46908d391a6e34cc06584e5008a1ddc2968d350d860f5c687813919a916d61c186831f8e24742da88310c6634f46988d370c2654e248ec655263a0ba627b8b3882a7027c0a982e907062fd47e394709007195448e92e685d3054c01a8313013e0ba46298be7100629f608b93ba90073f1c62f907b18f654f43f8c4651b02099469b42e9858a054c01a8313013e03ec07f87f105d2098c0a188032a5e2fd40be817705aa01ec0a78193151e0d745da898f854241c47d4480381f6098c0a1814d04ca095c320863f0c8a19547e38f4f097612dc2ca880302fa0ab40219205004a0ebc4bd898f24ae41ec8d78cba931f0e946888ffd1ba9200ea99898f133a167490b42e9806a0c4c0a28d390fe208b407f810102a6027c07d880302ee54bc1748a7c900734dc69080c9045a200c19083470e021b3c27b81a8900729f45b58193100529f6690822d1f8e1a5c4018139096e335469d81850341200e0a18d0f04ba0c8c69747f1806a03fc189809f028a03ec3f888031f8e29f4198893b12362dda53ecfc711ee288c48dc17d14fa348469c8d370a6634ec3be891a94fb1954ab1480394360cc45b547f182a6398401a8313013e051407d8655022e54bc4538bf502fa0d8c06880b72ac634e4272849b8a1e150a08bc32101f6049c0a180d72ac2019c3be8d211a6e343c01f8cf11a66106c08b4153806a027c07d833b0fe2054c24d80ff05d205f44018a1b123b049c3be81429007027c07d803506761fc40a9849b01fe0ba44018313028a05f40688e610fd6229c69c84e52032150a401c153013e03ec01a833b0fe2126c07f82e902fa034473088311e0a229c0a6814309ca048c78685428937195462987eb28690ba607d952f0fd623da0a9c7f1006a0cec189809f05d2200c0a2849b01f620c46298c892a5e286c0be83a50086054c0db83d7116e0df469187771a4922de6aa87771aad054e31f86450272054a418c63f0c8a3d3c093814304b25582401cd3106fa34823f8c035065e0dec04f865516d64c747e3869789ee2dda01ac655006a2c0c04f86551f8e1a5a3f5c63f0c8a3d3c093825d02851a5e587865509b713dc57a449b9ab60df46944035813e051401a849b0caa0e0c56382e926ca200457d8ae9100616cc1d2869706fa34a469184e50a8614140ce8f6d1dd2136c69246978caa2ba457d83a50b660e0c56382e926ca20044018d5b1aaa13942a18505033a3db47748d5709b72c141eb851b29d606da24dc09f006a0e0c07d86830caa126c5658341066e0ba44e18aaf024e16d40a3863309c62c542328b068937027c01a81450b660e0c07d86830caa126c9738127028655843be93411a7a05f415e8d012aca34b224dc3830d06195424d86331abe34b46c08d8506fa2b4224dc3830caa16d498e84db1586126c17444db8706195498e85c109b62a9432f8f5b25062b5226dc3831eb6136a2dac63f0c8a3d3c09382610285136e19b8655263a2ac4a5e865b0bea545c559449b866e195424d8ab5066e19543f690c10fe1126e31f86451d010ba6693837d1ab100d604f80fb0caa126c1bd8337006a05340a18a7d05d2138c09384f7254d0ba624d865515f6027c07d8035029a13942d985430a0a19540a28ee90a222c1201ac37b06820cdc17481450c7e191432a806304ba098c13480351e9e0cb44188afa806b0cdc1bd81450caa4c7455787ef0fd616cc1d28d851a9234b469e8d6b0272073c01a83af1a360e14071869729cd0ba607d8655137e4b9c95f89c3024e050c06b877d00ce0ba401f83a5051e344c691904f19ed) (ReplayFast.packedGroup 6 0x1cd6333872d0e6a3952887c05d28e538c66f88e30940f4d948878a06a73f40b41e046b183061ac2887c3a1221d399614b82931cc94d961d2910ea6b30114801534b84ba08929a3c179008205da7b3c047008605ea027c04f04720b047b35341814a02b40e5532784ee4e6a98cced11d8a4ace1f18de881db03b49594f5183863d4296fc5150a8a112c264526189b20edc9308f4c8ba3174470c834ca43b0bec499921c812f033c0208096a55b52fc98c4fb59f6a2be28d7c23f13c932d68d7829d0b66169c65a429da35e0a7465d52a793ca08f41188db8a523144ca3c429da35e0a72941d15d0b664d7293cc025050949ae2ae912ea4d300840068206a4af17a414082ba8a6736b42998dea9d33044474c52418bda07f4993523b8bda0b743195239a73e409a919c2fb021e0c72917c12709c6473410f8221204e48bc24583bd098d48be8d59217808e00f40a451ab804e041c8d551cd85f650c287cc5ef05793a66100909c9c1f01e402d92de88a701e422990f885233a647078e050522382a8e0c3b70af1377e68883e31bbd46ee2aa85c28fb717b42f7847c858716642a587da841b0b0c1064f0781be3c1a8dcc2f703e20d4413b8e9f02ca0c528d3c2d5070545f69198142a2bb16cc2b651398bd20a042f1512f8812408a7edd359002515c62b884ff1fb5441e0698094a1bf17bca2249558aa62552860c8130952522274cd0c11d320a5473650c1852e0a4c734509f832a52aa830c62905dd413e21190a700224bca817c5ef08753f3e303860d08aa178a169c2bf05a53f2e776847c9f77107c23e4fb980ba02dc00f83c285a70a441694f9d81ba18942278fe49f37160c2e14f77871647527b2c0df1ec9164e2c585930ca5163e2c4858e9edb09a4aaf4f4f8b02434a151c1d705460a1a79bc62909013c5e885828c9d3702d405484809d0300941e14e6381865292730c5910789390e0cc812c83a307441618233042d386e02b80d7016d385e8168ef69c230e4486f4dff83aa0964112488b84ba222c033420d80de08326f7c57f225d374e043817c9a2334446ec83d71d8134461e583d11bc9343e9208b18818f17b416c80c6897312e4259865297672ecc1144c8b866e2e0a643cd371a66106c6784bb3a38e09ca5d8cbe712ae03fc569412b825619dc2624ba78b2243da5bac65503aa08225b0d3bd1af92ca619e93d095b3049c27246df8dbe270a568c04102252b260248112954b20ac15d424b8c4e092a16fc63f0c8a0cb2125c2d905be092c5688aa50c5236046b28d6f07ba338c559c03f00cd2a963148aa50f422b24568824b05be17b46718d651a220ea456182bb156610da568cad107d22a961258aa495a3092c55283cf04962b443148d6e95a3092c564862919c52b2612582d905be019c01f8ac90c523592564c2d904960b7c0338aa5001e18fc322865505ba0f943148d7d29d204e419692e6954b18a46c0424b85b20b7c22e824b07c20f2c1f18d7519d2019c01d80111a1a00d4250938084970b64125877d154a2b0c6b583ef19b92b0e0228776954b1174546c97b07aa0fbc66f424b8bda117432a82d905be092c1d48a8d086e0aec2ef9193071a11547e483af001e2a941464ab38bbe195402e845907161ddc05b9029001e52b4552c19d0839092e32a8d6b19ee0fbc1f58cdd1ace558403381411a6600ec691824b02fa341c189816911c52a361d4804b113927964f28e6304aa36ba4f2c2490496371a4dcc19506b5234e0d98544849b06cc2a0424189ee13ec475423b94fa02da07ac0f502b908d66e98235048208ec6e98235048236c2123c9b9260e27da11acdd3048e093411a8dba847708ec6d748c387ae0f2c6ed48b5875222761d7838d086d22261f08ec89103003c43ec025075d213e27f850118411ffe19e87b88ff71fec19e884e8f371e6c3ff47ad85c609ca3d0c7a10f5a21c63cb8815821a4e423efc7d9067a1f7a3d0c0750f4201cc005801b10fa05e408947a190fa006c00581130f4206ec0dc881511a6216c27b879a8f4322040dd81b90f42279443888d2910321f400d800b022521f63d693910f2d21c6438885b867a216a438c4f909ee21c2429c07900ee40023f1c7e309a6137444e47e390fa135c44047ad91a616cc2dc88c28f43234c70e8a7d0bf2169c44484f711691e6e19e885282eb01cc03a81750f5a1f8c6f747978f2e13fc28084fb10e2387444047978f3613f427b87971c3a1e8240ac8d30b722052415c00b003a20ac1044279819609e2469c8d3228529f605794c893cb201c27b87fe931f13f444b49818bd24052469c8d3015e007c1e08075292925f67dc92ac92ab528413b94750dc1252e10f827092871ecc27f88969283165c1ee91ba82c7058c70b491d9bfe390c0b28e1a84830904129824d1cbd246e056891c8ed7192c3b548d391a6246a46cc0af00f201dc89c48d391a602b403c807700ea165c27986490c9a19442ca91d7043e2364464491d8f560dc246cc5b70fa9234e46c88c8908f01dc03a909e8fc71f8c4698277108d23662fc85af11b1246e467859d119123b600f800b076121660fd9442906320c44a184f7128120c627d84ff174d20a6011848f100713cca4384ec8fe324544aa8e9b11cd1fae5ee84fb12951e5642c84fb0f251b0e9ae91628cf716cca8b45ad8b5a196434093ab2a4a)) (q (ReplayFast.packedGroup 6 0x1dc78640f5832a0d5c07a54e998420e9461c4e27830a06247134a4d83da07bc52654e7865208aaa71c48909894ca60f88de0a5ff426c7a183728bb34ca427f92fe8527103408141658c9a176427941038a1e13c205fc031017e0a4c07281650205210e0c7838110860dc417d86710659383618f831b03f61df480280a91c1a40e2a64c0df090152fea728382a97b11c4319843701a252b621b91c3086552ae22e94d4a5cb4b944ab4f8b899a051a7c2c0831f0a3e2aa52c0d52009527e8929493831e0dc2095c5190255523e03982b4a913008c0088112968b16cc4fb4a01968a0ce45005275a4ea24429a9c1f503fa009a791cf23159144c605d9130a5e316bc4d3494fa6a625e23f5c7eb09fe13dc4a74adda5e22b7297eca2d18160cec58b52fba5fa0cf497d548788e218ca5ebc33d17ad130e81b850d098551fe2869336a8eb122426184eca083122428f91f30cde41042625437832a0dc2985d30f2615130e24490b12082130a9f4c4df15e545de8bb84eca7974f2c8af52439812490c58a53cb896e410485852c7962a4b1c65d5087829e421a78bc64b0c8a3c5a9cad2c716294e2e0788e42a6d3192c78bc6511e2d2db632f865916d94d1692f866b1729377e06e8dde95e33fa457848c387aa230a414c405105143ee32690faa337110c8cd4f3781be3cda861c2a521853cb61548f2c9117035c445506181be4182997c6952a254b4e2f5950ca4b7138ca98522985ba4e2a751c6731d4520de22a8836a437016c7e451958d0e46528fdc5ed2925025e0b98096a3df015c9f451358caa47ba822c489208903ce18380f2a1f7123c9e549b5861a26d27ddc65528fd324e32c8c929e830c149b44eb98b664b4a688cf0f23b210da592c0471e812c8e2248fba9643177c78f4b0b8c9247ea3b0c7611a220f6c1e983cd1bad1d863b08b0b07ce0f7c6ee4b0b9d720fb46ea47618ec23aea57fc2c508ba1872578ceed03c9203e407932f16152b8611081e6901f203c5914923837605da407c80f1246143457f492395e2134c4918b25101e141457093951dd1248e288880e8c333c3c7f344838d16120c30c48118376150a407cb23101e11744918542901f203c2668ae11642138c57f865d20da1de434e8ae116424e5430a480f9022203c68ecd1d0a8214fc6efc44f21f92b866ef8ae0a147538c99e4ddf9bbe4cf4491c1bb124613fc5784ddf9bbe11c45704ddf9646377c282880f1022116c87d84cd0a222c9477485970a2618cc8518f0ca1f72c8c6ef8505101e20442a390fb0b2e44d457f8517164a2bc426f8ee8a26b151c408880f1bbe43ec2cb8b230a0a44d47748511164944d626c8b22a1473cd417289c69d93152c8514ddf8bd62b869a28ae08ec3377c76445a1859a16843b0927e90fb012c43e820a9e5f0ea492d83ae959f159c89a9364938f3cbc91489c706822b3a5a0d21b286e2d0419e8b90a86f0cbc1998c18a417482ca1b4f37889e3cdaa39d2391e71517630180b6a88b180ca6b5441a08a103405b93f58a4251e29dec5550ab20a32940d28122c543ee87d863284f701bc13d53ad8a7a1da29b5c049075d16962d293f4a6cb0bdc18a534382ae4d8a953c22b04d547a60ca8376a35f13ec481512d8a3e4d0a88ac2f90ecd4336282927ea07b147c8b0500183d2510a6f7ce3b204d2eee7a19027021e3f625d7c1f10e7a1bd49b58566947344bc326908e93db135ca1046219fd640022bdd1af254d0c9622d819d02f201d49d6857b26763fe419286410c7e1914341857b222a4eb434a817900ea116c31084e9202e055c7d18383033a0b8490885cb1de647a4a5946219ff201d434a819d08b613a40ab901707060b8490885cb1de643342bfc02527050c960ce869502f20c949de4353874a0e8c61243258af644540ce869502f24eb40be80eb029e01d422d850506ba139c1a993fb26ca1a1433a86210ca60bcc19282fb26760e0c16282e101ae037c90885470b9615fa3c0c7610d1d15fe26682050afe1e048d78a370b6628aa3c0d2a7146e3ba451c457fa3d64a9c30b875d0eb61c24773868f069e27b21a9c19d0d2a05e49d6817d0af6445403a845b0cee0d4c99d8ff9207a459c1928ea30216527a1a9cf330b2e19dc0ce869502f24eb40be80eb06ba143427484e70af644540a7807508b614147fc9513207a16046f782f3064e0c1426384cd021604fc013839d0afe09d4866921101c211743c094411dd22ebc8968352975f2ebc27b8bbaa88344b41a9940b975a13dc5dc512da25a1c323c0c781231f31ec43cc4f7195d1e067748cb109ee31f22bfd12f075115ee0ce869502f24eb422d8505281615fc29584e702ae0de433b918f099a1e042bd887928fe3ccca898f330026165c34283830bd20b14a208ee91b8921e602d8645286115fe0bc93ad281615fc3c0cff90c4e0e0a2bfc19d0d2a05e49d6940b00b601642bf88790c8a055c3c04879a75a1a540bc817d2816165c053845b0a0a1a14799861f0bce17a41c182c508fa151c266810d28823ba444c84fd10f1510646b88c511264664955540b80ba016c00b8695033a116c274815706f20e0ca8494b31ff2183c16e862328b94ef60ab8378a75b067434a817902ae0dd29b2c69508b63fe4856860e8c431d4481e803b0c42188c0705115a22a406231ec54b0cce18f272ac5830451) (q (ReplayFast.packedGroup 6 0x1fb416f86850706080c2f681a88f3312a402d805900ae2074272879902961fcc127823d070239fa40ec0130672461419f84a900ba016c02c8365239a2c2c84c881d276a14142df8ee8904b002400b87a70f2a081a40fc8270d0120062548009002e2004845480d845e335a400c3830feb0abc10347f380ae016c6e184a9274208dc1c08dd0840708b4053805b00ae002400b82ed040618b42bd47dd8bd6422a3e4c2df0d091e9e004801704110b7e02d805905bd06a62548365016617a430541a58fba08f48c1409d835202740d247a387a2396a32bc4a900b2015c0dc86568f3b12a402c8057038e052a3c9cef123411e4604990f88caf04340a1462b80ba016c02c8b0b212d12a632b862b0f260cdc25488250f3a13fc3c8479d80b2015c0868143037620123c9c62b095202c41b882fd216a1eba315c4a9230e19c431593f90f263d1c3d747939e2a53e42668f470c7b18f444384ff0f4d18f67a687730e7a18f23c7c78f09fe1f1231ec1e91d7e220c27f87a28c5712a43158f470f5e53e402c805b161654247dd87930c7a1e6626f84d910f518f68c3867129f213fc44c863d110d1e4e02e801900121e643d3879d09be0edc1d787a3074a3aea315c05900ae052c31581bb0cae1e4c3d7c7af09fe224a3c9c3370e4b1e4427f88248c5712a402c8057232112a6254805900b6483c58580570292052c315836b0d8e05b49ba462b80ae12a402c814b0292005400490c10376044a254c05900b6483c32b862b27f24d3c181832d0cee12a43e4833d11ba233445388930f261fcc3928ee722011fce24384cd093e0e9446247c9899a207440b880d0c7b169c7ad462b8cae18ac40b83410d8e205c1b587f300b60164338832d05e62c2c266882d1002197431e85970d021dcc38488b5069d18f63db87f300b2016ca84832100ba015ca59826f04e220348de90f50b4e3d347528e3d1d1e1dcc3bf88b28c57016c02c8671065a0bcca84865700ae006419d833d0fa21b1c41688a71126121c3c9862b298e09bc46681e9062a1bec31e88c48c571a5402d80590ce20cb4322836b161602c400a937509da0574408862b0d091e4e02c805701f603fc0a181bb0f5d1b1e3e488128caf195c80e805b10ba07a436387f500ba21a4962881f2a1252cc43046578d8e1fd402d80590b2e21a49628b0b0f2620b442a865d09b21a043b987090cae0dac53488408caf21a436387f5258a1e4c416885509b2016402d865710ca21bc9fc9295269e2182416c05900b62c2c02e94a92132145c9fc4793905a004a363c6c70f251f7602b918304621efe11b8db08f271efc32b85ca8d8f195c43290e510ba07ec3ee81e900b2015c3c9909b02864e9442090f31fca21440098f0b08ca13e485a86c7109a193c13b912f10c5214632b886509c621544348851233b19749064fe58166029c7f24793821a1e4a872d4430f25207e32b88650fea016402b92070e761d143a083331dce1bec3bc881f252e13340a4910101f621bc9b295408f7f195c053805b00ae1efc17890f0a03b016c02b826f0af61efa3cac5ed2115195e0588657258a1fd41b882fd2a91195e02d80590cae0cb4181884101620dd48c387f5161621a43ca88610cb6169c02e85f50d2a218c265855310aa204c1db85750e921c24534cfa9116b053c9ba47958162016c02c8795103e4d3c2fc83748f2b195c434805d00b6015c32f83390f7e17042ca826f04e215540f4862910ba218c3a585b3099a508232bc86900b6015c32b879510c219d4339881f10aa0ce426c87bf0b8209bc42e85f303d216cca1088628f2b22d4254864b216a1e5245ac64b10d2029c02e805900ae0024aa588550cee207c96283390fea1efc53484e3216a052c8728095203a1d848ce88b4aa9721a42d384d92a9619c47ad886eaa97192c96287f52a9342d43c9c79309fe2142aa0c36b108154f62a585990ac94fbe0de93eeaa6b1944718828385060d6aa7fc73b0e8a1c1c37486fb2371209e32e865f104d479e17091ce9187012c81945ab918616ac2db8cb6918728b42ce8a329173230c6f388b91d95210e78288430285473e0e18382a353193c325865103c216527d0c5cb0b29378ea7885e2918746a44618de291a7138c46941639e1e13c20b0c16102c537e67d091ce923b16bc5e44161923a05a40b08df89bff4e746c24df38dd25282515d4ff0b66479c2df8a2a96eb32bc26f8c5c84b3075401e82590446019c6ff8675014a2dd402b85892a6a37ca444c3cf111154e678294a5070554de7628ecd07963b426f9c1d504b237caa9ac2fb0ca554ce25589f2a8bf01d432953e3815a211c1ba51a58cee131c8d286511c7d2a8616482cf15412db632e8b6c9c7f4f8ca2f49f39c7e54cc5fa833913e554ce19b8335143538fe4ea8b6b06822cda4f6c65d13d924ce03c893328e5194e3298e318922123c01349f793ee2e044ec8341167527de4fb8a2d066a302a4fbc339066e27da472c8e51c6224ac19c89569c630cd41a0893a91cb239447b833711cd37ce01e820892670e644994df19be238c46f9841b1c7d4c0e9818bd8942f134c26e8a16aa6328dc4d982cd13fd54be12491d0aa57036c1c082eeaa3b115489c5515961e4d945dc551380ca0714070544fa89e37aa6c9d51d1b42060c6c9550d8a6e11e2a75c2810edd3c360fd831e86af) (ReplayFast.packedGroup 6 0x1cde39d8737280d3f968f388ca903b147c40e4fdb85ae02da7e9c543291a0dc27e6c527016d3f261b2891b11953eee06f8f909ecb429c2a3478f8c0a1e3a79fc8cd1f212bfe57f919e835705340a481ab02593ce684f83709e6b099c8be4f0b84da386c1374ef19b6206fc7e680b68fcb02b405a8195031e1f946d8842f02f13b9624388049d4b17f4465409b81a2026a004c0092a690d5e00483569d3300248d24e8f8012517a329c0090ca538c60048e309a3b002468e4e3f801238fa499c00912652c960048b249d1b00249a94e8580125172733c0092881377e0048dde9cb70024a394e3d801242f2714c00928893846004932a8c4300243104df3801248ba6e2c0092355114e004845281db00240764db1801241da3a8c0090ea12dce0048b72964300249324a6d80124872534c009202525b60048e109177002445d48dd80123d9246dc00921f9235e00494768477002411d48d18012550a466c0092421232e00494d6918b0024a7248c18012536a45ac0091e7122ce00494e091570024a3d40f9801203e2453c009254922860049044913f002473348998012406a449c00928b5221e0048f3e91070024536487f8012514243dc009267521ce004943a90df00247e44869801243aa432c00921fd1ad600486b490c7002482c41bf801206fa430c00920a92176004907490ab0024829485180124062426c0091fa521060048f348ecb00243b240b7801202da013c009004d20e60048ee4905b460485681e2904f156c96b48259dda3fa49af48238a224dd49d384f0903f00242888dfb2145207633793cb2081205e32a90ac902707a470048058a96199c8e54801893a2eba3fec54d04ee17423fac0091ed63d947c847e5801202d4a4690768fc3071ca6a47d7a95618523e8c0090c0a535a3e5c10d218d1f261278dbc8f8f144491f47c58caa0bec9cf479f8f3e38023ddc96d28411ede2f7809305751ebe34e95250c2d1e9e2cf81ed05921e7e6f987448f3b00241b394d7242252c23ccc0090c0a4a8c83b478f8012535c17094be8e4b35ac34246c98012423c0ad9083081217941ac8621203211d4363c085086d195e7978f288c5718ac1ac908e8c7b116c7f1462ba25e15547fc461fa106548432685dd881244bca7984f0895300247188e8d004d1086288864d0bba13b216fd1ff25da176c8fe4203867a203a0d2c0091fd5042600485111bf63472059c10700b902c60e294d4814f3a6402b405d80124eca02dc00903ee50ec2ad865280b314442a04057801247f483f827d1c61006600481110211005e06d82f0802b41b42dc939880270f44742400980121e6400480130cae204a004c0170f4e02c400a801904ca002432b8319204e3c540ae865126ea0de2004c0170b2e0024009879d099a01643b987a70952006416a872501f6071c02b87fd0fc22ebc44140598952207c8ac868106ca197445540578b2e1dcc39e872700ae127c31c84870aca227a02bc7790d3a0e9425482e30b2e0b1425488c10c3a11746ce94d5119500660d280170b2e0024009872501f61e7426687c70f8a197424386810ee61c9c24f83a50f95004e10180130012005c2cb84a9100a00643fe84e1242a0d9431593eb1131006600986571045002602e88930012138c40240098f4e005c0d287d11126029c132805709fa21cc004883905be1a142f3861e8013224c3d384a9034a1f4416a805b00b2006400488c523320ebc1d28e2880af02cc02b80590f4e005c0d287d109521ebc0dc814301f60b543f280a7102e0b8c46b8597058a535422e861d0eba2ebc46240b3814e204a02ec4a900b2015c0a5879d03723f6a00bc05d0f4e12a40d287d105aa016c02b826f0012005c10580a78cae1eba02ec05d0f92017432b879d0f310176363865700ba138c3cc405d8d8e12a432b86550f4e06940588019002a1394392863d06c205743c782e326d61b2405980a700ba015c45c86850a6e11f421084f08c7b1334363863d104e12a432b87a7034a02c41bc8f1503d21e7c3eb889905c6236c90688ca8f3f1e9c0d28f5b0f1e1b262dc85b309520b8c460463d8cae409ca7c863c8d8f1334254805d00b61fd43638725038e138c36485430a0a14443cf95092966464c3db8ee9104a32d23dbc05d00ae23442d388b88f3f02c41bc93cd1e961e1c3ba815709521e9c0d2805d00b6015c40f879f11420ccc3b590fb0f760d6c90182d5164209ba3cfc7a7034a12a43db82e30f3d1b1e00984cd00ba016c27286c71002542431594b30a0a3714774881d104b1e9c25482e31d7120766e28cb51dd1200640292150ff91fd63d384a900b6015c00480172a061e9c0d280b3014e1edc19987bb05be1a1431787db05d91f26254805900ae21fa3d3c7a709521f243fa81c70f311fd602c8057002a002408981428f9312a40dc838309511e9e3d387c9231a422a3f9c5e721151fb69ae856c8f933d4c25447a780ba015c3d391930ec11e9e25481a90952015c02c814303721c943ccc82300251c96254805900ae071c0a141a9827a0e0a0d2c22d00b6015c0d490f1034a20942e541a9845a016c02b8009002e06a484591a30fea15ea0d4c1a9045a016c02b88170f4e0cc42bd883923461f22101c4e30f3906a63cc84a9038e0ce419f81a90cae1c942548799038e0ce419f81a9045a200481341a98952)))) (q (q (ReplayFast.packedGroup 6 0x28a693a892a93b32cdc19e8aaa938713fc99f40c7895a16cc2dc89c316fe302406385b90b66270c6338a2b0b7216cc3d084f70f1e32824e1c5f9018f12b406385b30b722dfc60480c70b6616e463384ad0b7216cc9ca8a2b095a16e42d987a10b2e13dc65081c71ea6479c4e1909b1e2a2264083810f03ee47e42878f1308164ae24e1c379032a13fc7558994936319148c048f189b2137c62545b599163032063c5b50b6648ec25680c726d2484a063c4ad13b22cec19e80c7155d16d62d989c30b6a26c4256923f145223c49fc4a29a47e0cdc4f4c4ff12a126c62568b5509ee2dbc9e588f18caa42d40869077288516d6a2285b48b7f283c27f88f08b6b16cc92885bf095a41445a285b5136228a428589e8a4a312b45aa943b13b1270e2d984ad23b616cc4e193c727da4fd492853ed895a4fb2a22c7a1276717ec9d954418c0a3f929b4c9f7018f19540fd94df018e4da418c52138666484a4ecc4ad0b7e2762604c337181141468288372a8774f1c4468986a47f0cdc91f53f9866e13dc5fc53f589fe247a9f6c333279b2d549e5c4ff12694ece1af8899038621ea9d3c0472135270e25685bf0b66276419989c2a2ef19342889176a6ab0b5c0328272a2e7022c21b4bed8086011c0be45d3914e05f2246cbed26aa2462094c48d02510d4613b835122e6174a9d2cee71f494e8671884ec98630b547c84c21984230c427e8c58986730cc62e84f9184930ce27b8c32a733150c09e853ea6bb071c9accf5324cb1504426854691d7280c28088ea91d313f4474510981520bb279dc33f1635329e63784f7194d285e50b926491cf13fc4734b7589c22dd223fd1091e7611fa9a9c5130a854d362d3884ea67706cc0a1532d88ee11bc812532b820a5152094c67702514bb699682b8a5c70524a528146a47741a43d0859722d7377c91d4c9d88ea11b405b41cb815602d40e54b138bd645aca5e496189fa25822c4c33d15dd12b62d38c9d095a16242d98b12993b169c25685b3132613fc6314c058b4e3012607c5b31939080e1018c0e984313dc27c8c209e633cc4a2651cf829e42c257ec33d15f92c7e19e8b1e9e97009400882068b133d2c2c4888d239d230619482708b13165c7a584ad1d724f1c17183631182162431948c185c61e8446083828b1317ac2c4515789fa315a57dcb07067e287a50cca19067e2bea0d6c1ad02a2455a962c48927e9473e75c84ad9e9612b41b185fb239d4ae687d84eca39f1e8442091cf016d281627b84fd14094ac605493eca54b28bc19f8b18a4cb282c26b8a0c92bf0da405b458f8d0618ca2c4c5b312bd12b62c484ad05f619547a586750bf61f14932858f04421e842478e5aa4cb1e842cb94b30ab2499294bc5eb297949962ab8e5a8a5714ac0cb84f2810b10dc27680851c6141ce83980b68bab0adc2ea82b8a2cf10cc9ac843693d316cc4f44589895a195417d94310b12459a5a2c5bf24c912b62568b4506820cf42d989c2a50f229c08581429f7b092c7de52658b6628ba8b7c59109912d162df8b44895b3d2c8b784aca47f16cc5ef44bd8c9a12f4a59516f843e19d43d08597024e2c8491f934f00c617e41378f81a812011c0a144ad9e9617e491f84ad1f0245ba926c1370a8545be2fd8597043e17cc3d090fb249a144c8b78850a49b13b4277841d258548fe2cb82e312961e841b1923e895b49342568f8124a316cc576524d867a16cc5ef84ad9e961e842cb84ad06c60b8c4a5923f80ca46962fd80b6895b3d2c2fc85b3095945be7088065129512b67c0821f0b2e12b27c0c21f0cea047c3d085971f012fb627f934c895b2fb419e8b19160e12b457d4bed97f22fb42568c0c9f57067405b4f818caa0bec8cc8751234932664228c989e9716cc7c04a59a2de2fca256c4870a0e135c33a84ad0c9e0cb408a8a58895b1964a5983b5095a3eac7a55193838a236a7c0cf812326484633b84e3024e42f28d1c5171a393e0665a91a306ca468c1ae85970cea4844515821f023e3e0487d88029f033c3c22a8f80a45f1d44a5951a38b7228ac10f8c090f42165c87d91a3243b19d410f811f0caa46645365215822a12c208fc307023d48469088cb4962730147a38b12a42328ac8c987a10b2e087c90a81c107060d8c1709211016d48562dc8f47250e2c52908d0fb241f143c27681531ed6102c20692f2a327464c2dc84f718cd47f630280b6983f13e427b8c1ea0e352848388ff4a397494457d51bda49a247a840c48f210146ae9588b18a34b52cc81694c6a3470cf458a519983fe48ca8c9c5b91941261e24d84ff130d464617d8f43231b1d9418c5187980a2c4e19e8b12a30b11c43c890df25c6467a8c1d09b05fa0c640fb81ff0caa442e076810716e543fe9da8333276136760e38d9ca1fb122c5b941c983920b841c150eb8caa407c7a940a7814e06741bb50e588124b4a83bc30120ed43062f59486a17b1434a7150a388e2151a84bc1c120d20de40ce81951ed64cf40bc9347214d41de0dd817d23024044a8c94c528de150a83ac09302f1416613b9246a0ab1c247cf505385aa3d4a822c14f1a563e7a820c337287940760e08d9c9c7b07046f68e3d2571406e19b8e32a033180405b5013805a1ac22eac04304110a2e885828a88331534385870d0e3a1b9c3a6856b1d3e10642ea4ff984ea44ba7f5c2e1016d) (q (ReplayFast.packedGroup 6 0x2e7a10ec6551ef64bac8014015802a093433a82fb043e3d1c196821d06ca3d0c099898d23d23eba10ec24d05f619d410f811f28623d1c00a8f5906d60a2433f8c9912ca26544ba84ff111e20a410e467f9e8e2632126c0150cfe1eac498802112661e3c8f3824d05fa4f941af886912ca123c0a9424d908a031c1bc819d049a133434087730e122a1427f890b021a4542499c67f002a3024675867f002a30cc3d588a51fca4872293c5271fc919fe00a80c718ea48c449989710d021dcc39e8709178a0bf478a90b503d219fc4ca4bc5818e4adc9bc84ff12160434a2181bb03d205dc700814f17163e7c5e2497192e24de263ac015018e246c499884526f2137c95b8681292a545c3b9814f171641545e2497189a625c2633c4e3293d25d606389752a2e268233fc0c70cfd30260f2898c950b2a145ad499598ce13fc4ca4933981213dc9bc467fa50638041d28c748b6b155c96b4015818e00542da867505f6087c1968f47286246647ac90271e8619fc0fb812f026604c48c189331c2e44fc7744e178caa400c4b491e70706025413284351c2e51f28c1c0c723064aba7acc2fb0cea087c19681991eb2494e78a83749eb34f8c0fb82fb0cea087c1968199023e466432a87511d1e4d8c1ba4c1789122dca2dac015018e494c5b685b5182e3d6406391839b3a4e72675c4e5230604349d44c178b6a031c80d8f5a8b6b2db40638c170b6a4abc34087730ef21cf434e8ceb1ea6071c16283790c3a067494e4ceb818e3c0c8c18cad1026510a60bc0c705fa3c5485a81e9255e1a043b9873d19d6380463584ff133116d65b692af0b6a305c5af867b171d4abe26c84df18a949d62a685d0995b50446564f0398d613dc6524c17818e197c34087731e060cdc60b4f038e121cf49908f02a4a7005432a86850be24876452860aa3072b5c60e87ab22fb24c4882c82900410056336801506d60a248828dfb043e047c90e848f0439441600a82fb0cda087c1b7836b051219547a39199023e05748018c1d10524fcc10e807300f20294645c481086908768cc821f243a21cc8bf802683570bec10f9430802b322c3368655002a211c17e80b3004a00442ab8652802b005406381ab203644144198511128a0dc422e81950c2a4dd4278875d0ca20fe438486b7216a12bc10e5105818e197c34087790d3a4a8c4a2501b89b2137c80d8b50835700542728ad7216a04349c88301035601948a891fc97a32f4427c8bf896df2d5427b8b6e802b246c00a8c8b8f56510248dc8472305005600a84e31236468a00ac0c719162b5c0869391180a22bc2028b470cbe1a043bc80150d3a18542328337179d43267538f191d253c0e19b892c99d731e427f89a4929b25345ed4a0585fa211c32a8a0498b3134c4a6c4ff129930be4a984ff17c5309652884ff11f52516a4994d4843b251461740219126008202ec33900b9079e10e81e69847117486f442988523c0a506c1b922f910a627b8428940b19b432941ad815206b2501ca05141a13e45014bab961213dc5774ab595be13f4577405da59a2ad2010c8b500420172542cc75150a142c5d54c0f8a2218146d84bf3855a43224a2c4ff24a5242e49c89a11216142c4a240b38166426a5b4c1c7131347dc0cc814a92e32da419b8bf2926307fc88241e784fa079a497c92f09a624c24b0c96109ee13fc4c4496198b213ec4b8484f981e213c4b0497399d613fc99a49639846258c4b94c2389fe1404611496592ca3092928c4dd09a62be262ec1c7029926364c6897509f631724c6c4f709fe2632920cb5509a62d8a918c65d0cbe2da2911c14d01d2052a8f4c44f0c1546a60469240a31b04f484d515782b2067427850af801e07d4a7d4ea585fa463484d4c658c8a46a25d9cbb304e1315e2fe8ea5015206f443d4c39866e48c45fc4a4fa58a0dc24b7ca4f12dd30be5d48b5518ca142c5404b658cb62d9260fcc1f22ae30ba614cb93066e23aa4b7d33912dd303e4278970933f267c27f8c72967b2cf419992ae967b2cf419e8ab096a703d40ca8b49a15e0c6a56dd3d315b52d1e5a38b4909fa2d4a602c11103fe07dc00c4b4789f213dc5a34c03980613dc5f44b3796764c72088c319063e044444940199126006418d4979867a2cda4b4cc0512f213f44b44c0589fe14046144b93a64a13fc9984b7b925613fc59a4ad78fd60cdc4e1c9c316a613ec4974a4f89fe4cca51ec1b526a527864f08a00925b24b4532498785fa3c548f48f20925b2e5c2858be290734f6441c49198a02488a48bca4f147923be47588ef122e0ccc48c49178a020ccc56b48ef89fe13f4199891691d723ac5a38501125d23ae27f84fd125923a647584ff11d1126e24d898718ad090647782411419031e0638cb51726031c92885a70b6612b475c8b7b187213e460794c118092d9632e865f16c949462d380c717264d344b08970972717ac8458b92a47f4bb415b4b93818e2e4cab84ffd874253a25c9c333172530162d980c7066e30125c9c5a70b66031c2568b7a908b21145c94dd58b7212b49ca494192823ff46ea83e11bb948ee19e892aa0ef19643454c25984a14044ba504182a20dc2755d4cf06f1322e82093b0981b141422e943898134f9c5ff4b7f89c638f24b2c4ff09fa2592477c4ff09ee23ba5a2c333066e24524c8c4ff09ee264259dc4f72559) (ReplayFast.packedGroup 6 0x41242a249db84ee2a1a4d1c4ff132d2526227893da99224e69478382926b04ec893492f934613fc63b492d870644241bc4903a5ea240a081c1572406040c7188929837e4d1a47dc36f06d61444a6c84550822208c475c02302b9235e49484ff15ed20ce4ac84ff17d11bc639e86b722c64f8425744a386de1814058c887016202da24bd0dd0ea2235a228c65b0cba2fba1d9c8af23e610140aa8026819b03341d989370de20ecc066849710662e3c0dd8b3f018e2df4251810d0f962d64228817d14ae2d9c03d87dd09a62e2c8ac92950ee62e1437180152296276a378c3b3019a3b4c5a645cfa612293a251c3b314b9125e0668fa70767252406685cf0766138c24b8b5509fa13fc2869037169624d4a1c81bb021a108c0be44979292173c1d984e313f60334063845111d62deca3f903707f2168437884a309fe24e447d82cd2152125c9d544a3819a25242e783b308a22dec1a084e313f61bc42d0865911d640dc202911f13a602cc25146f191d640dc202911f0a1a138c75294748b432d7c27f893c88a33c5c27189fb0f961e5428690370912114494f86068767033437883b32799128e0668a5116be416459643b3954a031c06689490b9e1bc44968a5316f623ac32a9011076613fc49788fb127224f416693aa876703344a485cf0de219544759011154a031c4968a5316f60d045a88b5b14a22d7c4e982cd002a4f6c9d58b570eba168425183b2954b03342e786f11d71294e5bd88eb0cfe3ae45298aa5063a07a480d9420954b04f40844a538a220164a6a933d099a1174340867b0ef22d6c52889d98d3a3b8a378c0cd1292173c32a80c7037604340be89d916c62d54920865d09fa1a045a587710de23b9c3458b828de31bc4a6a49d98b9e2524063892d14a5173e8ed8949019a031c2a689d909c64c7427e84ff261e28a4286903728fe50e41fc8b4108ba173a4ecc0cd13b219745994a5383760434a21817703d2064c7c5942093f7468c423949e93af294427b8a52929303349d88b37019a031c4e18b6f288607a4a10865b129213dc59c8b71068200544eb4949819a2cd41a0894892a70d044eb4949819a274c00a93c2925b19744f9801516c9033619b80cd180e2d245f1892d09fe254a496c0cd0cbe252449689fb17c6031c9af81bb021a2e6c0be8177029e2a945f884d30d0241543b94b49819a26324fdc0cd17aa13f45f14949866e25224f4c073014a0bc415c4949819a30bc19b80cd125a21644fd492d94ba033619b80cc8e7f01dc03982ba819b2d244a4865f17a2033419c873f0cf627a239fc9f1002a24b470c8e16819b1cfc60680cd17a225244238339206e10140598c58981b1fac5e8cb49129203340868bd1037630325e8c949288607a4063865f287a508461c4b49929245e439f4a9da0722d22409c39f102525264a48333122a13fc56249499292033432f80c7166e138c0dd912516824c749058bd125412526066873f166e138ca3f483589c62a7239fc0cd12921cfc41a8c291e2f06ec0868c0d82fa2a9627190370a1a413ca1c4835866e20d2500c5ed00ee01cc55282b8906b1cfc4a480cd018e2e4c0dd8859106a197c50089f7288607a4a064bd18ee23b9c3bc869d27aa303430a473fa616197c06392130e7e0e8c3614949866e4edc19b8948979f2f3c5e684f917b92f3e27b84fd179d252678b8bd11292197c063900128413c5e95684f9261d033619b80cc8f9706ec3e54ecf89be13645744ba589b22e92628c4d918a129ce27e8a72948b290427b8a4489af494457484d715d52af655d84f71579383605282ee98b3239427f89f0819b033462c895192a213fc5ef4c599d9e033432f80c718b2153419c865f1c19316678b877318b21a0278bc3b3090e2532706cbdb13e200545e28be08767153439e87671c020bcc1d945538a9a3dca159c4fb122903362a981bb1d9e043418d9443223605f40bb8bed0ca2193c4498193028603343be8e0d013200542028153078e0e74159908a9d9f197c599921297f3144499e4b338cf64c72409c1e915fd154e32f80c71dba0ce42a986810ee61cf459988128aa7031c5ee8beb255a27d4243810d06360c7c00a82f303d22fec5fc85532845204e27b931d17be204c18f4b33821a0ccc27b8ac4802f005c3c847998a221e6251fd19f113e437a123d307048e07b451f4aff95fe1e42495c92b0a022cca75cd17911d5399e59c84f71669385e5328be1264e2e5a294c5291f9903c6078831a981f37ec60740b385fa02ca6f9c3611f91015e6fa80568b573ae42d54dc58cba4d12675c471285d234e28c88d298eb00b4a9748d181562342619c3551e2d0c9e193938a981319cc6f94bfd9b8a0822590c6771641013e061804e978b169c9304a6d8caa29b25cfd12122692cf62448e66950b0fbcaac41178bd2045a44dc0dd1135228e59e88a2940b2814a2c48d1815e2342502c4df09c229fa4c6cbfd12eb13dc5f14015802a45e400a885912ea261e8298c1c92eb005483c8859185125c626f84d916a124ce2f7808b2a4d242e1ce86490b29223e7638ecf07a237aa434c19509e119fe32880f526e9005600a85c10cfe21a47a182e320f604ec4a548698cfe00542fc8f588cff005433f87ab276621162fc90508cff19fc42382fd0166261c2ab8011004a281233fc0150bf20dca126c3a50746))) (q (ReplayFast.packedGroup 6 0x3d40f086ed0b1a223483d82e303ee04f49ce8a4f128226bc1a14a4fa0f606c48f387ab23491bb619381b1038e1394376458d81ea07842c6813d038e04bc023830d0c463c7c1c0939d06f63f648788b2d135f031c2b846239c8a45aa2c6c0f50706188c84542a3a702163481641e181ea0784151821d863e00ec09d907b16ad078607a81e1111a41ec17185c109ca06c4376821d204e230618c82ff254d087607a81e1062e041c49881f7111a13942e0865511822d4c1b0835d0cf208745a888e18c4a1d82460c0f503c20c5c49881fb111a13942e08f21118243dc3b083af10520ea2460c6551fd9078607a8655149e409c18c831f0ca2192c08788c11ea60e0c9ce84e5038607846198a9d2452025470188e109f626ba527c8c11ea60e0c27281b1149e1bb67a186ec949f23047a984e501ea0e0c0238a4f1f060d2431287611e1e2d22527c3830386293c2fd85c69667011c78846cb817a1b2a54eca9d046e08f46e84a9d9b86093c73f4a4f9c8a236a460c0f50c5a422a381d53916b11a9e6278c9509a231da1a1c1fb126208b41bd830d06420d0c38186a716aa02547c988c11ea1004e0098b3294430e044c449fb944213dc50846eda9de0522215c36513110d2690083ae86533b146f4947d07c6540476840f5869203d4194842b0632409c18f82ff021e04ec7b88067002a1bb4115826c8ddb10ac18f810f204e3c5409d8f7100ce08b409f8131018e0dec186825d05aa0a245968b5b273910ae063837b061a00f478282591ea64e742728e931d6e08dca9c81fb08561eac01080231d263c7c72190c906463902215c25906f60c341908f1f21910a8e133953881eb0d241518319204e0bfc19480f5002a08ac13740f5861a0d2406382a3204e3c5418f832901ea061e1bd81c7027a05b4097939d1c9639046f48e7b030e0e0475b86ed000a3a9c0ee8e9281eb0c7c087831905fe409c063837b0e0a088c215857b075203245038e591c26376c07a8fff1c911c167a98b628857409c32a8b63211645e480390db22d90ca6527834885a3195442382fd0ca50a8e1a480c706f60c3452782a30362070c0e3939d09ca0284116801503fe07dc0fd809516aa1a9c381834306421eac0108023025a3904191822b1d2502860e384e5273a37a40d8837b061a0e0475b824f014249a4168812d242e39047ec91df15390b461bd830d064248e4a4291df2191028675b80c3049e0dec186828f03f202841118e9305820b4437786a50e0240341a18e25064604bc720400381860b0416886ef0d4a1b6400140a18186093c1bd830d06423d0c1a1812f0e021c1472086ef1f0e028416842a38692293c063830d065200540fb842b02962df4151939d13f6460c5c2c4df18a10a8e6f482a31cb92df6a738270854708b41bd8f9304ae38541518fff2192392c190819288570ca40fd834909ca10ac2728015149e19543d5860706ce2d9c87b88b896cf1a1444385f086532d9c1948f5321d60bb406f8fae86532d9c0a680472446052c1a48a4f018e0dec186939d1bd20ca48ef8fd91d4e3a4c11e8f190642390a194c349018e293c9ce8de9244605340a5837b061a07e45be8eb71312093c190832906ba0a348644b7d8692031c5278047062e19545be83af20060e2c5c290490e952e1633a8e4296cf0d2452784e51ea60c9c0238b67040e0bb47ec802501be2e2c1d78b7b878a22e25b3d0eb09c9293e2e180150b950d261a4831f1e2a409c527813f0ae22d6e4fd954706f12cb67208a9d9d260c8c8644a4f96f60d248138f1506320bfc5ad8a4f04de08ac5b187ab16cd293e813831905fe088c2bd86fd942613fc47b4349965a07fc0fb81fb0ae23d4c0e38f0504ae0c9c78f8317069227ec527434986f6071c19381c9012a14b4186822d06921c0c35387010d9e2d6c0998b85196a181c1b08367153a1bf48988dfd1c0e37dc3c18e0a970b071c193810703922e6c5ad8b8497373c4c6f9860a970b195400f85570f1e2e0c5c2842b8752422c215932f0a852e168f48b84971f02dc1dd8f370e952e0e5a8859496ab37a48988e14965b2dec515953916aa2e0c7a98327008e2d6c596820705da009405580df075e0f0445c4b8387060dec5ad9539273a13946f4830d22222d8c7498321047a0a8c8644b5596aa2d6c5c191f9064e011c5968b8b840e0bb401281db270619b4a684b858b1a22e25c1ca2b0caa0d9491c82fb0cea400c5be8a4f05f6195491c86751e8604cc196901f1fb12df69ce84e51d8a37a41f18ed123662dc622594c896b72d545ad85cb16e22dee0e3857096e309a42e190270f563c545b18b678f1e3aaa5b1c4e513112d6e2e5826516a92d6618f803b02762d5e7b8806696ab3d4c2b84b51a05a3c4c9cf47c585f619543e2902d1e252d361278249047a397a528ca510a7a0e0a5a5cdb51b6e0f2c6d94b33966637025a4c43518392cfe8a98e00966736f41e58dbe965b0abc845432786360c9c0a1401380260f8c1eb8e828027004c7454a5d9b960f2c6e64941845609c245cc9411171295e1f183d11c711bf66c983490dfa1afc52b8a5d017a069a552c04900960c7a52ecd891b1a3fdc6c54a579b2a36947fb8da094a746cc8d648398c9a192441c4a5181be0bb2527d32f23d215124fdcf53038e0d941b38b691e0a035c18f810f00ce1eac3c78e1b0a36) (q (ReplayFast.packedGroup 6 0xc9a2c5c0a1077a236a2bec6550cf2011c18b81f70dda15f42c582708cf309cc2c2826a89170e6460e8b711216122c18f831b23f23e4c180874b086a0e4c43984c98b96210c193448b983a0e645b8890b091642ac2648f93008e19e2485c00b00e601e433cc777086913268558f15063219448ee448b8732307405086550ce60efc1de94c90916236c7c98047062e1324801902e89930c5c023865524d2305a245c399014219cc32a848b06323dec0fb81ff04ca242c193448b81420e641de893111250e661cc87dd18390e663d5891b014224b42e489af0732012c10088b90c8e0e0c78484c887331eac1cc8c1d2136250418d4399935e1eac48d892d0b9230742458399075e1d9445c8705027a0e0c323c55d29910e66050866f0c8e28ac11381e90b923d2c52790f1105219e45288a5317121dcc39e89fb1c020e62529c4df2ad5294650984f71445293e0508a4f114a5322527cf4b1f2617bc44e8eb0891726bc18b87ab020e30740508655091628be2448b2489173dec245917b28061f141c18f931e0e10d24d7c7ab183a3c5418f8319021e25064148892925b1eac48d8c1d125a0c640fb85c31282028449683190636011c01082e11052229444c492d85fa45f248dcc1d0fba0284339891b145e24b418d8047135e076c0ea8fa0925b246c4964a2f863224b62e58c649237028460e892d03ee07fc4d7831b1126028448d8828935f195418b910a925b028448d831f021e44120d5c1ab0141242e32a84b9072e22d23e2c7c50995236e18c810f112521161d488b89087426c18f80a10976210a3f2c9810c151f1609984c08f5b0f4473a476383ee170c4a044c989920c6c328864b1f591326097813d09911d2e552910e8d77113423e455d81560bb2072c0e50d750c9e193855d07e20f941f58dd68e0b51f48d991b714a51bb63b190fd004d111e22384411bb91a461f183d71d5119e6a8e860c864f157419383e707be379a193cddb07da3b0a050c679064e028418f8f051ee919e608680a08c9306743f2462f81121202311c10d2a75163604490188b0f112c49e455d8c5e15741f092b28abb37941f48ed0864f0c9c050442b9bbe0e0a193c1b9021a0c9a205c9b30b6e2a621cccf5b145d0d262c1826a8657188c8344223881602da0fdc3231b2e295c6cd8d9881eb029417640a1861a028411180f506323c5418f87ab05fe04c409d907b027e07ec195822d06f60e0c9328cb50b860974142939d16590cae11180a101ea0c7c18c813b06563c3c1c1826904ba1daa195c0f506323c541808651100507ee05080f5063e088c09d91a681eb088c05081fb12420cac07a434380f2101c010432b9e0a3d4c9ce84e504ce16341a18cb5065611e41d48ed11d8a0f2c87b8ecc8657099c2c68343196a3c147a9939d09ca01940fd81f7007a0d241cc83af0046156c1958285126a426a1ccced11d8a10d41e58f0f1d990d26227848086873c14133806503f607dc12c803d0f5600841a183a9081e155448583bb11b60e0a1a1c555080e408c80c835f0509088e0508223204e0c6478a82ff06860b8c42292a68687028411190270f563c5407a834304e61c140e181b10b8602dc2ff8f98868702844988223204e1eac18c82ff0602193c78a831f01ea0b8416a828506560e64137822b06862da479b85910ec10d0e09e84e50fe60d0c1a4439981ea028449882230632193c18082ff1e2a0b54142832b204e170c1cc8b691e6e16043b0439981ea02841118f150b860c7c813813d09ca1fcc3d5878f06f20d0ea46935286570ea444f9022844703d432a90ad014207dc07a822306563d4c13884e5273a0d0c38287ab038606c41a4d01904550d0e4a583428657088c050893106920cac0e381b1273a1eac0108f3705c21d2c5c78a7b196a0ca21a1ccb506850cae050834905c203d419587f305463eba195c0a10692053418b8655029626241958f7b03ee24c491187c504464e74a3e43498142095c170822303ee24c407a865509ca25fc3f983270752041c18b87ab06920e6445c90d10a850e66a8684a8869306945c186490546161c45c42a3889e11f2111c0a101ea09942e18383038606c43d5901881431c0c05041879daa311463d938d195d03266f5823d1d29028607a8655215a028481380f506f60c3418c831f1e2a0bfc08785cb1456061c38282230af61fcc1d480c9140e2d4c4d740a18b9602841a4839905fa195415190f687330d2442380f52136011c08381a50b96195404f835d1312139489783a90d0a17a452888b886930d242e580a1945602821a4c3830d22172c07a90f508560534023922314560e644c48fd90692081c00e80250aba19e47e785e726ba11e49ce9318873343d402385e903f20b6c1cc860d1f9e156c7894399862e19541cc86010b0e3f2c3a546918b961394193804701ea1fcc32a83a90d2241741038a51004a2dea348c327008e155483e8fd9040e17fc012892d0cf319d49c143998aaa17a44c087650732178a317cec51d820fbc6ec41e18d2219e207ac0f503c2087610e858d9e0a54e449a838300ca3d0c84d81b10f5622cc1bc41e183c203d432a86ed020e163418c8f150c5e1eb40e1831905fe1bb408790271e2a1eac45a830d030e16ac63283bb11b518be32883830c5e40441d488b91e1e200a4d7ce591c92384c7ff8dda8b1b) (ReplayFast.packedGroup 6 0x46647a3842100424e7245fd0270abd1cb62af8f470e590ece27a83b28f7718547aa90628aef083c2a585768e5b157c17d865523321eec4238f15213602cc0fb81070e5a19d497780150ea23a3c004472d8abe46643dd88471e2a07dc71880a12136041c1b581e9016612b417d86550e5a19dc908805b1067258424d8c5b0cb65082396c65519261a043b9873d0e5a26544a690bb18dd1cb664986810ee23b9c3bc869d0e5a25bc4a8840509da141449f899924fe264a396c6810ee21cb43b9873d0ace481ca10856d0a92213c1cf840509da0e747f48505076a31b445f8c8c8f77157c17d80a10f7620cc10f9349002a4f8ca328199203120ce05087bb0abe12b44858c930d021dcc3b8873d1dce20cc4ca894d18fa4404637494d89fe3b244cd483399261a043bc869d1066254447e893f89fe4f6c54048fd9eb62662419cc930d021dc477387790d3a20cc27f8a83129a2f842a58bc49067324c34087790d3a1dcc47e8f5b0d6e1cf44cf883312d2243c8d08ee3264e0e7c22e8f29134923f647e93db127d253e4c8894e8f771eec2ff80149113138c8d147bb8abe46643dd8421884223023ddc55f095a222424d896118b6196c3dd48898abe46642568c1d0936258498b87730e7a22248d04a83a7b62a0a49fcb9709fe24fa541ca8322022a2247ec8fd09fe297a485c0a1296a4b0c85848c388ba1bc2460c36f0a22416ca6c48278c9a532a010d19905f6195441384f50041108633882fb0caa0dbc2888dfb0842536432991f503ee52ea444c39f1215157e2c3855f0142033444485111bf64f7c6028025002212a21c9d0b507260434a2181bb118224c446148898abe02842c380cd0bba30a22afc0a1019a157c54e8889168e0cdc5e74889902a222254ec0a115ad27ee7cf89fb1dc1177628884210bb9295e27b8bb694a72e6427b8b968abf211c2af88b51809157e32a855e949f10248b88b3c93f709d40a78a388f47369c72983e30f45276e452860c935f09e430b494989fe26720f3c55903cd250e94880b6928326e41bb493d985a13f462945a78896528a0c3c18707423b02293c3a10a4e169c7fe492da8ae47da35dc6bb0a81246e5de82771531242e8aa91071e51236e96a84388c9704b40a143c9a05a3c4c1e443938ca2192c1c948c382fa2fcca628bb291830434a2181bb1e690e4ea6590370a1a30141c99298916b055c3b1c48f081e13ca2c3c58727ca1d8a2bac54b0aea42dc2b348a998ee276c5d648938b02170a444cc051087156c93c81248fc702ac3064765a98a530a3b1c0a106e5161e2c384c9108e02cc050848f1dfe13b23a5c065038a052a381c4ff134d188e06685708b0f161c2648847080a02ca2e4c4d118d1149e2d385b318c507ee293935b03f63b0c1e98ebc8a4f54dc4448ec107aa3aea0fdc3df079a3b2a009c1fb0025132626491790b0d0d261a482728743149c1d08c688993161c2648931014203342c544c992620d0c89b84c9004207dc2ad857c8b1720a44a18020843b0084718821c8b0f028461485d889930c7c18c810f0ca2192c32784c88afb0a14811455f9fd230721d0c3a1074a30ea293c3a3074a309a264c6550686179c6f144bd8a0a41bc1a744b9819a176210ec0230439122e05482ee8733268c6344317905229f401342238fc6225c45e84cf11510876207880283b725bc0d5c965109e37844b44125880e408a088d2c504462282050c1110e06049408880a103563d4c27181c720a63c148658269063e0c6409887ab12ba4b7c28c8f0a824b04440929027126a3d0a092c1ab024a04440dc9127288506ae10e811083173a4c11b8eb6824b0444092818b0e0506a675a82371d21062e08882d5228e3c32092c111024a54e4088812504b23c1401e87ab12420284133818b0636194432588931d4606a477d874b21562d220d4c383026a0504263418b822224d4092c111063e00ec09d8b5702220c7c09d83830f56049418c8111063e00ec44980a111163a8c09f813112ba149c85f412582220c7c09d952c822304447a3818a8223062c0508b7f024a1e54092818b014206e4086862310b2050c86385cb097611e44224019822207e41008018824b04947ba818a824b062c85a81a9024a0b8c7a587ab0316315c17e83171126010c7cc909f108104960c590b503521eac0928647062e230c8fc84c90b9622e2092c3170316028417081ff0372050c092817d016e22945f941a9a886062e0c58f530f560e040c580a109c649920c5c0a10316409c91c81a920f207e40ed8e45065606ac2e341db8316409c0d481f9183a17bc83c80a12472448c71d81ab85f61954a138bfc835302840c59027183a06a471d87dd0352062c050867705f648e47a19027183a19540fb90030fe60d745a981ab00e601e405280af191506ae71f80ed0abe13ca0d4cc1d0fba062c17d9239204e028432a81ab1fb2081c2e59349097a3d020c5cc1d0fba0e6460e848b0f56062c855858703520c7c84d831b0e9610d402189408353076c2e484b9008e1ddc0d444b983b617243d580a106320bfc3a5810f116a0ee449e81a983520c9a0edc7631181062e3d5839901420ef40ed831f21360c6c32883010e9621cc2e58949064e12ec25a8143031613ba0edc0a107320efc245858b008e1ddc49e8317008e15f41de86550eca172c10381db0972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16a42c381f7133e132427b81fe911f510c12748798fe6062e127888f0b9e093c447818b0f2a21e40668187049e223c08686550376045c0be876d063100660869391003121e6127888f20fa062e498818b019a4f42348c0cd1d6e3a9c4548879059e1e9a113c2eb146a0b444d989eb2a621a420c5c931049e195485689450bfe4e7400a85c50b520bac5019443044e062a4a2c4e51263093c08681bb022e53540be95190631248e27c84f714dd161e4f58a6317922f042c38bc6911f04340dc831f070605f40218bf290e70cd45c340198046006242cc10d124520561278655102920e66f490e11c292076a0b9032902b20541b8424f8142093a2d2c5ef119a43640458f790519093e12785a50ae11e9e1658a6a849f093c2ff80cc8c470cdc4e8424f903a093a2d2cc67049f16948bc85d9049e17fc3d345a58142093c2fc85a510b2188a348c2771d2d169600a82eb049e19b432a86050bfe0334144867f0a2225143488371032a4e7c9ba84f1084621cc2e58a2b10720a442d24873819a1bf242cc5ff049d19a600a85ca849f0284334824f22f212e23d3c0a1019919ae4e984fd13a119a683e824e8abf254c59c424f8142093a267c4cf16d6199c5c344cf8cd219ac648424f899e093c31144cf8fe63074127c67f0142093a264cc0b13fe13245f3424f899e028418d80150a22042412785f5019a4e64099813f08e216ac2e3950107520e844478e372a663af2127c31b021200542d485c505d61444099813d027e157ca6a85dd10525404066936b13e6223ca2793fd049e54c22d2cf4914d5161e16586170eba1d7c35b8739264e169459844c9899229aa267cad70ae113265a18c1117ea2e7417c86690a963f0c2cf41ff83fe2a4a18eca2309f623da0ffc1ff19550b4650b8a231436133c509421d89f627d20ffcca90f4e328a0fbca35146626cc4f5953112a905be1b3815c816702d430440158142087400a884705fa02cc10f93491e86409c1b580e903ee07fc4b08a6c8167161c10e866d002a211c0598931004a155c1684015863a02842c3816f0a3e319c27a8489002a13242768c05080a4f4240ac6490d0905be10e80a102de161c17d821f092f4d240cc837482df05bc18ec2fb216a125a0b7c497063a2054602821d0bf200540868023091e016c096818709ca10140a384ed09e605bc29185d2892f266418ec21d0142195418e82fb0cea087c7a39199023e1e8c81393e303ee38c424b47a39bf6128c2ff88fa863b02842c3831d022e42d218ec7a3043a161c8bc80a1021219fc4a28dfb105241841b8819526ea1244439831d027e0d223d1c0a1043a161c2ff86918c0a50dc411439387260df43d1458b8cce15d21c9cdcf0d2229721a1c887086d08764d2858b10b2409c0fb907905fa0e4c32a821d1fd24d0a10ec58b10b208741b58606843b162c42c836b20f2409c0ff83930bce0d0c10e48598b160bf485a80150ae2161c2c58847072602cc28890808b17162c4c883930b16216485a893105fe0eca485ce31080a13cc276943302e2526c21b48598b1621642c58f470b16043400a83930b161f744cd80a106360c7c17981e91246267c485887909ee32a47728c829217242c70c894c933f2eb4638899f17cd248e820892293371fcc1c9458b802a0e4c4cd81ff0b1526963ee8392933f2a1c6348c7b18ee0b342cc879e93370c7c0878393002a162a4ccc0150ae1265627e8b4e917f4b0ca048178872722fc42c8393002a4f424c9cc3b09f2328a1c9c8bf1e8e0e4c45f49919e8e161a2bac3b70ae925869f18e30929b32e465b891b273524fe1b785fd1c2202dc23b95129237246c65c490b970232e45de850b1531061e1d4939d09ca11e40c348bf802a17622afc51129263f4a292c59d19510e6e349815706b60e6c13e8652822f1944820937480b71494a3c4021822e010492b40158142005483c907d01990056010805b0be6005202dc0210caa404402d43978d021dcc39e856d284242ec61e405b8abe3d1c2af8021072e0dac02d909b108e307445f847708de257a45fd3990a1e183a310c00b0c41213e17294ac904f0dbc459439780421f742af882700b6213c45f81f7014219548e6812704b250240a18f31072d209e2af8f470abe12b402d88bf03d2213c649893f104d236689e873a904f157c02d88bf004207fc0fb882707f23d0c8ee88711c61213e2af8f470abe016c47d8c1c872f19dc17d80a10caa466409393e3296a38fc0768027072e132a413c96312de48ac427472d8a2e138ca244621803e0ebca66440fa58652d427741db904e214a079c027081e188202dc8170043157c01080a1002a087c33a86550aaa03cc17d9349033246642ff93e300b6028492940218e5a13342af82fb0caa466448588471e2a02cc0fb8e31004219dc816951a804300842af890b1e2a07dc8cc8f47108e38c40f480b311b21cb425681db080a13b44788c4f255e14149048e009217008445f88d90abe242c649872d03d212b449fc8f1189e503495748d98abe0dac2af8f4700421cb426688c1225a4e7210ec60d0fc6113c04a843680430084423855f1e2a07dc0ff836b1c620874210d0bf210508762af8f4700423c541b581e903b505965fb84d317d100862af8021117e07dc10e807500ee01e405788d902ca405a10ed1991e8e0872010c55f0e5a) (ReplayFast.packedGroup 6 0x13f463949f5a9fe38024f7c5c1065525e6558833920a627124acd22323e10e4610d9430849b0e44126885892330dbc74248e99726188e1a088e88723409c12683910c45006648a801912b1188e126891912f2188c4f74979849a246428088e492e709d41a6492b802a2b542fc8acc92330934495824d002a2464985496592ca0ccc4bc4965958e0cdc555495ba70e0f2c8e2492b86660cf449549018a961c7439c929b217523bea0e833f26291aee16a86bb04e609b482582b51dbe0d7491046bb85aa17a4982424d983a09344b9833f11d1166e40b8f52849b23bc1b2896f11de22344b99053038e0d74256824d099a3d4c17086ba849b24044b4896503e219648ac920d25061dcc1d1824d0e122ebc2cd895a92e723bc813897293e7152c9bb49bb838e138c3aa92850252018c089466b85c61704a7b45e18cd61782477c0a111dd240e9b092188cd70cfc199866a8bc326f427e85e11375240648184fd120127a60f8807d1c09277603282e104e5274e06c847c93a30b843d580b685170a2c47745a186661682088c01f0221079e0fa81e68253008c09446ed802a38ea2acc5590dd9156e2508dc4824b156c09249c180ea41ca2e9d3910ba5029e42380a6934b002c9434085814a021208bc1171f1110660f884188feb37b43fa44a99bea12a2364c6c90c5718ac30f499fa5f64c0a4cdc65d1789266603b8899051123ae47592f28523172c14849439bda483c4a149918cbe2d7a4b6cadf074e2bba206cdf51132103427686431e651036206841c92c3138c96e495589be2e924a9d2bf09fa4bea4a6d29315dd251644f93a092630dbc42e48a7979e0cf456d408d8016229ca69404d811a0132470d0470a8522b682394d490bb37ec288885c8fff27e419f8acc8ff33b7419e84d68f871f0c1a087fe8f871fe419f87c2911f493c40744518cba196c57e845090f32c7c609485997260cf44b94833a57e134ca3446bb8d763eba40ec1b91029205e0e381270eaa138c7db814a902b053456c81428e6f1cdc50147e38cba22b23d3c8e9067e25ca376c30515c1132e37680270ca20ef42654765827e1d923aac1c709c6049c0a34737867e2b6a382c4cd273a1a4e0dc92848d232ab427b8aa88ce32b8c27e8af28cdf3be455445cf89b2282a02ec05d0b9d19a693b93b91381178619c8aa68b9f277419989c88b6b2bcc27b8b0c8b274dfc5884587881244e4306845b016a536228fc755226113d6719833d1d9d06360a68149031a04b206acab301aa051a264c4090c1a1f8c22794ac89731a2c50a44b38442125a1e4c12306e90e6e0108015142a134c50e439186720d0449542d1984e01f4543428b814230a2127c015044f239427f8200844705fc8da4201a8560d0419c8b34804300647a380208317089ca98402180320dac01085f90032062c00a8dee831700842fc80150b56062c00c867105f60054111836500423d7c196820103d20a2c168824f0ae10a2e41985708447205c01042018a2217d408488fb039704dc99e40bf91c21c12010c01905f6195401080bf0b6a072c27a91908397008405f8019239a049c100822106ca0bec00a865505160964103810f0096485c0a181cb251e172c111428b8caa006417d8021017e473400a8365024e080411085b5212a48cc0ff80a526824db432a801905f616d48e68221212a07fc052810724663c4c0938201002a04fc9b585cb0902088e45c84b30b25080628b84e322dd02fe010801906ca00540c587a3017e3d0c0fc8201020e078403b89e90bde307205fc18b0042006400a80bf04423d2c7ec800b1cb502fe3348019004200541b282eb0f460bec9a480bf026243c412040bf802a062c7a5801906de19c408f815d004219a42ff8f1f06ca0bac3d18655061a088c05f824121e243ec8f74223804200643d184e483c338c45364021803200546f7801500423d7c0c5402180320d9433882fb002a195408f832d0042043c09981310b8a16a40c5822303f20f243828391075a25b42f781e08447006433882fb065a04bc098813306ca0c8400a830d05d643cc878810905a2432475b837d1cb902fe03987a1044602fa127c3411db9078603b89e88317409c00c4117802a195478840bf9d6e38947538e4b017e3852010cf4300330084337801905fa211c32a81170912147c84d87c5205a3a9208bc0210cde006400a86550912045c5998f148043028400c82fd108e1954010831902ae1a4c1ad81d91ece194c718932324061784578839b2685008601080cd0032062c2b8836d108e144444394d5231a14fa0c5c4b90043006417e8655031642242f4815b1fd2008410081e08043008484e418b8caa3fa460e8019049e00542f285ff0b8a062c7b082eb213623a4878813b027e0162127c019002a062c93493a703c3006417e8847002a1954a9481a50bc613ac2ff81e0844f2a8460c8aa10f4d027e00a809e83ff041c087802683ef1cdc700418b9e2a006208bd09b0033028412785cf049e062c3ee8015021a454405081170f960064863812d002e1394971411790f2093c0c587dd002a045ca4b8859019a0bac0ff411790f2033400a824f03161f7417581f70cda195418c8651022e0a2c0ffd39d09ca172c5158691044d07de0c591790316093c00a810d03ee06e440e831e83ef21e40c587dd002a223c0f48815019a)) (q (ReplayFast.packedGroup 6 0x109e2f38ef521211096050816286cf005408681b92886211c863903282c716cc00c8163084a07047c8906905aa01742f083671b3a23ba212c42515b60a2c212c163003206e41b38669012605e416a88e486cf06e4049817900ea0d9c77783830a4623320b1c1630032109421394c10bc1109e00c842502c637b42f081c9054621447b5442582c62b6c145c333168d08763458f2511861e120b1c01902c6137400c821d0d924d7a10ec163043a00641bc864909ad058e00c81b900320a2c49b863d0032211c145816310860eba145c5930032211c0f2842502c610c4489855f02fa05dc21390ff122e410c9f5828a8abf00640f2855e922706540ce8179084e13c22afcf631f3200642af84811139157e21381712931135e1bc8ef5033a51e2218c431295e0de2212c3670706109477a85231225109600c8383058a0d9c0f28163073e10c42128179115e053c26b866913a218145b286810d861dcc3bc880f0e121a741998fa925162cba0b1c5930abe00640b189370c791eee2f38403089e10ca2afc01902c6179ca6689370abe3e647b187ba926f179c77a897082c7058c2c9d07b0cd1058e00c816302ee19a43d589170cde0e0a0b1c163126e0e0a145c59313221dcc34084f70515264639e8cad09ee380454481f115ed24de00c86690f5619be96288a51fd5058e1c184e521fe00640f2866f0cd208b414483791d3605440b1813104d209747208ea71d261e0c7254163925a058c3b044d79db60ccc26b466f8cde0062489c9d10cd119be334838306ce27449f98401126e244a334c66909ee19ba291c52329b925e677789718d2a420a087d14d021e1e424b0c2d51ee924de0b888af122f064c9c949138802113c21a4911a99e237494490de91cb3e8c8a648e38bd63caa423c10b282d20063e390188fbb285c19f84d68f8f02240be936b22a918f6204952102ae455c31e47bb8f72406430647b988120544278421d8032144410e44078092101c1d7421d9bda08747b545ad8382024c0bc81970bde37b427483428b4b3bbc50585a1a106157e0ce837889bb070499e8ded10a20224192428b8cb22642127c025257500260ab907f268e0022087c1d70519027e4fc8c40803316cc087809f0926008414592ad049e0ccc19b84fb0031093e087809f09260084145824e89a731348b4424fa55a093c27d923a85170a2c08780cd013e1774249c9e1002a482a087c0a10926043c1998339013e134c9da84dd015a02bc3dc89d11ea5137626691a31d9d134e26f8af68927124c1b084d28927043c199848d0abe043c19984dd101e134c32f828b0b421a043618779073e1a7424985ef22561eec4bc83670c0a1694465449389a6043c19984dd101e0a2c3d584928b43043c199865f0cf62bca249c54d0cbe1a04361877312261adc288911522da1f442498a41264e2bba2afc10f06660a2c26987c7091913760878333091a134c2ee828a89a7043c199809f11ad093e48884fb1559043e4e1809f0516071c3d5810f0a22535410ed16d08d6232a087c5a11571027e145821d049e134c06689b7108e3c5484d809f021e288c935820689a7093c00a931d1676093c00a931d019a087414590a1226e259451184d322b21dcc27f8b450abe245a13cc1c902a62262127c21d0696093c2d687dd014209e2206c237217109e61bd805d0cde367433484dd04f210344074279a2b21de434e87730d6e1964a1093ab280e18541218278881b0ccc206466f8cde0ccc4de47dd8516087412785ad0d93179c34286430c5516b614585eb0fba1a149dd8aa109ee19a2206d2cb101d093e12789c306662a92127c28b0d0e08741278015081a0ccc7ad8d9d27d1130e49284ff15e5103620684c312e214344b044c3802a414c4ff440d85161a1c10e824f002a29b420491570bce44dc50581c920321322127c0150bd641ec1718685031e190c3d58c9d0d9218cc2e0860f28a6116c206421d843a093c10e80cd05164c7427b92ad214225942698f5a843b028426183330672087440088e30cd1130e050821d10022a9a10ec28b043a0284261421d814228a410e88010516017447289ff126e17bc2d64a2990021a1c14590a10fe62a0c54e833314512a764b891590ee630942af866e9003200454e833320a62a9600a848c953b200482989c2900300544008a6d954a270a400c01505162004261c3331eb613342618ece945342847678f5a9227244c27f8aba90030054145880111ca27fe8ac87730cb224dc61294210abe07c455448e5899a25c4261c8290985200614590a112e23d6a2afc73d09fe2444159c801232d08761458a9d043a0acc8bc89b685672a74066828b002a08745408b36843b2a74066828b0566005447289ff0abe0ce419b821c8abf0a2c54e80cd056600544ff88e509f6157a4ffc5f313fd0ace54e80cd051620a453692ad14520ccc19b82b2945313ec5144aa78cd213ec9678910954311c40e38faf0a8613349f548e389f6238a54ec28b0d0e2a743ee8aa1154b0ccc2464aa185161a1c4e18a9d88e228f41bc497d92fa27ea540ce1d1501282e2f791370d0a19045054a838bde1a143208eef211e3e8c8974a818bde10247f4864309da13cc0cb8a69193a45ca536c4710bd6102432b4a5d874a2baa511c409227219343644a0b8502547486c889893ff10242e3929693f3) (q (ReplayFast.packedGroup 6 0x10c428f8ce8823b191477640a3864a028c81e8a7c81470c94334944b024e19dc04684ad0146027c34087730e7a0cb40f49355167a22848af8111279d028ea2584790752049c25084ad06421a1c2fb8ec51c6e3b0c23080a31d8e434c29480651171028e0c4844101460472230c46508c22f5c3384871a86221fc137481f874a35aa3fcc777075e0e3c84c4325864a51aa3f8d3110fe10c9622884ad0ff219a419282d90d321e440f4881f2842203c19e8975246d207e16c80930bea53ac45f46998ff2023425684e5075217dc762432d8ada42ec130896d09fa4a4a192c669095a1a64453426197a62b7a046c32d04c2049c271808d0042409c37691cd04b230240a581c727c502361968261011a166c04692bf0b8e172c2fc8a3b0cb21c5a130c2610f2a0c9240ac62312d21964a1089628c47188c719439b97c60d045084165804205941a0839a864b0cb404683251ea60b742e54325811a51a432e92bf064a098438bc67b0be6271a329c4fd133d0cb6196826110e20cb426583248a2f196432e8bf706822872265cf4305f60c640fc86550cea011c08387510ca50cb60468261065a0c94a35906906c6070c8d2432d9c8a1f0a192c08d0b8d098604685ca8257090419f848c812300740058208811b0234048832505b217b427181270e960984196824d056e3bbc99b812b06ad098627181bb210a4a141309430865b17b412d908528610c9604890530b8602440468317843e19dc271812729523bac262812b0a2e0dd2048c08d065a02441b18e4523ce02dc4528307a3ce4f1c2f682d5215e23ba048c32d01220232090c1f50b860d7410f86772692541c322830704cd02462e1835d043e0d9416a8677024e50c408f95070c8a0c1409085ef2246099c95a879101220c5a133c5c303fa3a342658851105206f404583248243170c0938eeb2996170c16a83a91eea087ca1883050c8a049ca838677023e005412681fd04ce3a348f884cb102a0ef40e1845302410fd67a883f5098d0cb640f832d130e0b6412d80150f2219a2196c08d130e207c2e08015207a0b64a2585ef095a52a4a1882f313f20adc13a8a0b139e0e9419687170e321c243bc834d1e9a2f0a4fcd431060a191433b811f295207f44fc8fed147d282e2568f5a93f319dc00a825b04ce047c8f894091029207e0468127130e17bc2e1821f210a4d221fac3bf016d0cb60938b0b04d60dd402f94b5283e0ed41fa409f8cb2196c04f408d903e0cb42f7809313f2023416a83651f2206e495a862109ca431c42381f52656242e4858026811b0cb440f801509ea27fc04682d923090236196881f0bde023400a84f513fe06ec50590c7020a211c04985c3073a274450b89110f21285e0fa8887147d282e5fc89370b8527fe4fc8093082608b414784e51dda33f428f8ce493f309a41338790873b0da445f432d903e258400a84ad065a087c27a839d12e21dcc39e8727138617dc2b6856522c618e444782d711ca27e2447c4ad043e1c9c39e801509ea223c0f4826b00ca23942fb856522c618e44fcc80f067a0c4c24f8be2911f15b42fbc3a507464c7c1cb439d903e261c1d4801509ea06ec88d832d0cea087c08f84ad06de181405b8fdb021245dc0328dd30bfe1604135813303d23a34585839d07f22cfc407888f067a19749418397874a0e8c5e6432d903e170c2f682d9130e0cb412d821b056e0af40438397051a0da490d846f08b620421cbc5ed0d0a190c2fb929124350cb62f69085206206ec00a8a0105b212b44fc839703d209ac1968139265a151a1cbc4f508a20e5a4fcc5ed206217d48568645065a048c1ba81572111261e00a88a691cb260480c481f903e0d9416a9053130e17bc4fc8675043e0d7408f862111ca27fc0fa81fd062d27fe16a821f0bde09ac15b8c331f1a4d22472c4e5043e19d408f8363002a239480c826b038647c440a49f98bde0b541b1905306ca12b42e18c931c8a479c534939d0d021de46e48c5a930f261c40f48ef85aa0d8c1ae85ed1c8a479c91f80b70bee0a3240fc81f0cea087c47789e18cae17bc3108937138617bc3108917110e0dd418181530802190c8b349d18c02245a4e1c369024626f6585840e92e349bc92e493786de181448bc887016e3f6c045951291cb087c33a811f002a019403190190226239240fc0150b8617b432b8621103e23bc489c1cb04b62a042f682d928a6244c15e8e0f01224b4c1d7838f0d91072e54094531226072c31f918083970dd4181832d10a2072c99b4913816a183a477c0150cd12396091818f028d207e40f866890ff018c43f481397fe13dc5f2469988a21fe434087730ef21cf434e86991756239485d91a109ee07a41cf8aff16191a663b9873d0ee20cf440984f717f62fac2a590bb090e0c3c34c48138ef21a743b9873d17c2204c5f248e595e62bbc409d0bb10264682461cbe122662f6a364d4cb02a602da334c7eb067a123232bc01510b1192603b948e8b2720440dd8e1d080e02242c945e1875e4daca0b408d80ea007c057808d2999164e0ce8a68880f179c21b843b080e05f20ebc20b03ae3f122afc5e7086e408c044835689af10242f3865684ff22d4421408d811a0eba075c5e70812143c2898437011202da00bc0930bce005c3db8791218e05e413f927b01d60bc421b8bbf087510c609f8141218d) (ReplayFast.packedGroup 6 0x134407821f013e09bc2e0821f04d606ec04682ef01a24af204fd4c500ca0e7480c408d843e09ac2458374809b0cf40f88313093e2992023c04d114d00f601e80a1007a011c01093e2808f00f432a809f2022028401e84ad1e86409c0fc808d0caa011c083809f20ba17bc7a381e903c203b2094c021002a145a076c021002a324c07694210736483427f89a081db00846498165170a0874353409f807a0284256803d1e86409c0fc808d1e8e07a40108015102a00f432a90ad095a00f47a1902703f202340838f4703d2011c0f080211926027c34087730e7a15b41a984d3074653a204fc0150c450236083804705f6195437680ed16e501367a38c1c807b013401e90531ea60b6c1b1808d013e04a41268ded01aa0ac41538df90ab2250c0858e3082533d4c16d8eef0d91027e026803d20a60d8c7a982db049e024415782ad010e03543d3408d809a00f4829808d06560d941b18f53058a12b409481ab049a38f46f684cd09c6233464986810ee61de439e869d0a1e3dac22e861d013e0d4c8d041ab8252013401e808d0656071c1b283630bde1cfc44390bf0a8504a6026803d06c60d947a982db20a6023419581e9049e024415782ad010e06ac06ac6850c86250a043c88724e610ea01ec04d011a0cac06a8129037200f488b820906ba3dd404387b7108e431c59081050442488451f86012991021e02680d5025200f41048f7505b606e488b808704b20ac41538df90ab2042c2304259811a013419580d5041211e409483a9010e00f47ba835d0372445c1b188cd077e180412c82bb0efa22e212cd3bd244252ca104c087011a12b43ee84e50e6e17bc192403d82520354043804d011a0a34104803d008e2072104c09104b20822146c04d010e03540948091049e02340dc836506561f7414682db072e24441b18800872f023419584ad075a11e480284e526310a360268f75025109661108b208437092428f40d5810e013406a81290372445c7ba82db06c602dc45287368253021c095409f9e7628c2043c08d009a0cac256822d05aa0d941b180a3010e19d410f835d29ee252c08f81e903fa019404f8ea316423c4c3f2409f8ade0a3c9ce84e511ca3a4c1468ea70e9e508432c865d190a13dc62a4087811a013416a836306ca0cac25680d50252021c3248273013e3d7410d409f96ea0ea43388353013e3b14189813f1c45021e1958b7506ca12b40f4809f0bde448c65381e905aa0d8c256854b22d21dcc3bc873d0e8e15a41cf8397024e19dc0328259016e047c5859507010e0ffca4843978cb612b42bb82708437049c7a88202813f2dd404f83530fd9080e45280b6825304a402680d5011a0cac1b289da8253013406a808d0252258435d4129895a0d9404f836303d204a434087730e7a481c6104129824e13340948f5103f609640a4870523e107ee093943116162574a8d948307723ee206ac08d009a03542f784ad273a139419240d589ca0cac23c83a921ee07ea051c21b03ea09b2026c08d095a028c02687c3072e049c10184e3257e137c1d28d851d8a03549b58049004a0ef474c40d581aa05221cbc04d014651a432e83970e2e4afa1cbc04d28d2197425684d90d021dcc3938953257e19ec1d28487138e127c27f928303d20c4c00b926d1229080ea35804d8146023410f820305b209b40fe804d14022c82130c065016e048c4d893488407028c33a821f023e08b404684ad009a049c18b8ea328621dac1df808700ea01dc005807300f202944c08481265e1fe421a87fb0bee37c47448e9d0f063922043ce8d10e101360518675043e047c046820304c206ec88d804d108e1d44a598f0f0eee40fa026c2610752021c0fe80630099021e051820304c2446c27a8675043e047c04684ad0ea252cc22c8087138625c47ed888f0ee5021e051911b0752057c116808d051e12b41b791fd0bee019404342618406028c10f867513c1080e04684ad0d3213946ff8eec8147028c90882610b0e51a4051820308a2023425690f7076e4afc33d83a5138e3af454083a884c3028c101808d095a0b648608261037646041d48d2d1ad6357c1be839684c3028c046820305b2430442c420388a212b410194690b0e136495f8681074a1e4a101c0a3040606ec0af808d051e12b411684f504c217bc04990c7108e04143f889710ee61de439e87470d3a16242b087ff086247944408a3f08d618323ffc1bb108e446c7628881113e0e741a147f183760b5c88d89191159098604680a3040613d425683a90bee35ac32b89710ee61cf48d0826109fa253232bc1bb20ba22b2101c451095a080ca3484d90d021dcc39e85870a961fc427f92be8b0f1ffc19e83411389080e32b85ef0c42080a28dd54d10ad080e32b8451095a13d428d89710ee61de439e87270e8e1a742c48561040629649d1848709fe127c18989248ac315841d289cf129a256c9d142038d861594a9e85490b0e080a2c4c589074a45722c4c9cf2746481c2c488c28a37028c32b85ef011a12b41b78917110e146c68e854321ee05044bd86848a530dbc44342d788e6022c16b9512864b361434240a3a8d619a419280a31402261c07cc2d90f2207d48d4852906d203e464e8023147d14a681e8093117d118659e81111155021e04391e4814708b4334808d051e12b405184130126512c7768d851a02)))) (q (q (ReplayFast.packedGroup 6 0x12b48ac87730e7a1964116837b007a059c1ae808d091a0a340f882b30c7613fc53f42b389ee46ba146cc1d2842159c62d8549081215f20b3c4ad045a0dec01e835d22b21dcc38486f50dc61cf42468c1d10620a3431d84ff14fe07c45d791b90ace059c62d85491ff2419a146d1590ee23b9c27b84fb1f4a25aa12cc111008e0d944a74111808e00f42568365022209647a98e3d102e13341b182a71ed61414774828c854f037c05b846f05d90a361468af7160a27341d2865d149a4a0a146c33f136a285450e804d874a013212cc111008e00f4256828d0cfa1f7412c81b9099a049c0a380fb0cee538c282868d0f0a4ed45d78a04851b282c12cc111008e0d94094833f048f38245124111808e0444120c3630443072405b81ab8a1e1fd2088c047037206ac266939d024e023434981471ea2018c0828111004d078604681b920f60884082810b004e082c08882e103c108860468127037220740be81470eca48140ff41ab9416011c1b293c1008e00f40d541ff837241ec96288a50cde07fa0d5c1b920f60d940948c37108e074c0f881ab011a4b14452866f041607fe05b81e180ca2774a36826a83a72a5427b8a8883570d940dc907b095a06ac27b8c5518fa197483684650e2106ae6588c85233a3182026c65d2505011e023803d009a4734083c015177501360269211008d0136a358047242219a4023804d024e138c18b874b03764b7ca248519016d013602381072896023409381ab009a074c601404d807a12b48ac87730e7a1c24393804d043e52a4a188a5305e63ba41a78505239d06ae0468127095a06ac0e9c8a50766018c4d241ab867a3d6c094d40f1621041e0239211114d02361828390808f011c04681291e8e041c719801503a612b434087730e7a00f40d584ff11fe0e948a041ab895a1a043b9873d002a00f4532859f135645045f0839b073e15548aa8f290356034c9b9909483a7239c4f84107811a0054083834109be173a083c08d1e8e00541a08129095a1a043b9873d008e00f408381e91e9649cca1085670a9206ac1cd84ff11e906ae8aa8f2d225d041e7a38015095a1a043b88ee70ee61cf417d80211e2a425441481ff096612e427f8ec911e5027e7a3809f06821faa04fc01504810236023808d28d220cc256803d257e197434087730e7a027c12383a50ad9027e25692bf0cba1a043b9873d013e3b242c3409f807a12b495f865d013e0d0434087790d3a1dcc39e865d257e19ec1d284ff138e4574483827f0be6135c95189c8813f1a043b9873d067a0cfc15989ac811b011c01e84ad09ea023408384510d021dcc39e8727009a0cf40e9836f013e0e948b284ff0ada468440789090bce246420480890685027e4a681ab15d1013602682591599013604f83a50099074e27a833d08a21a043bc869d0e8e1dcc39e81d3074a46847ad887883a711444a68ae923423afc849839f0ac243944074107811a011c251821f09ea00f425689710ee61c9c08381e104422b1c56284870cf60e9427f880f093e24542aa80fb0376074a110c03d095a13d44b887730e4e1cf402683a5095a13d44b887711dce41dc4e7404d809a15b2083c4ad09ea25c43b9821f067a0884083420984fe135a083c4ad007a13d44b887790d3a041c19e87730e4e1cf427f820909864f6c47c420983760822110c5eb08e217cc378880e84130cf401e84f5095a041c1d291650aca203c2a48639093e03ec0e9c409231615f41828496820f0cf49d193db1481023627a8047007a12b408384510d021dcc39e808d03a61a1c1108209125609667648ac4844312b401e84f508a21a043b981d309ca0cf439e8bab044229748d04221975613dc5748a4106d617f41db85f515760f1c144880f04ee3a820e9c4f508a21a043b981d31602082639e809f074a465ca4e41d389ea114434087711dce1dcc19e873d175646841d28ae903a62baa0f9c63d26bd074e27b8fa5139d023627a84510d021dcc39e808d1602082427b809f929a4fc4532408d89ea114434087790d3a023404f81ab8a96266a083c4e509ea08b4256821f020e17042fc8e930be612b427a89710ee61cf4272803d064219a49af82891d4e074c7b486d70da606ac19e81e1293a294c0fc8baf04ee12745f141ab901e2af413b8e0122c600dc0f94107835619a4256803d020d08265ee8bff14ce07c490641ab807a13d425685ff035608248e48bda84131974a4e81f9074a2b145ee8be303e227b20fcc6810ee61cf43619197101d06ae19e880f03562ba427b8af883570cf432e86810cf61de49d18aeb25522902083c4f512e21dcc39e810703c206aca10856d073e05944c641e18cb24c320d5c107293a07c4580404d809a1592083c4f512e21dc477387790d3a1dcc39e833d013e19740838165101e06ac52e86c283573e944c841659e5245543dd862e820f0e7c3618565101e152413f84090c7a4b6c2be40ed876e39da04fca59067a3ed47718a42811b0cf45848a49271e2c6a023c0471e8e0054474404790b212b401e804709ea17dc04f808d03d215b43a0873d0ef21d744b886810bf21e6464c409f8bee13d422886810ee61cf4393832d2342159455a804d8c720132046c953008e02341b785f90c0a303c05b80df13a60d22046c5f709ea12b44a9803d008e25c43b9873d0e4e15b48b185650c72) (q (ReplayFast.packedGroup 6 0x506462289a7198a210c20484d7008e50cc23986c883f32f9c63f8c7b18a62a1c33185af014507ce23193f68147506c9ed404d803e028c02693c70ae1045e17180150cea27bc10f866b0b8207f408f81f88147007c02680a3022e0d944ed93d0822f0134051801f022d04860dc8846811b0b5410f812726921914a838677023e02341ae81b9108e1e441338b20822f087c093801527a215c40dc884703c207fc0908b2081470134051801f12c215c2051c01f045a0c84026837b068e1c0436780a3022e0dec27f84f7013a13949ce85c3196a15c40dc8e5c823b07c42c5411789ca4e742e18cb518f6314c63883050651028e02680a3003e08b4190837b068e1c0436780150cea13949ce811d06f613fc2b884f70372211c5878a93013a0e940f88e4d1a52395c08b838f24e5047663d8c5318be11942d7836518fe141c3318f268147007c0c3404d823a028c136903d023a028c00f81f3009903e613680f8809b0474051826d009a005400f84f722c22c3c2928ca9152632cc28283a50cc21a7c8cb426d824e087c2e08b211d464d3c03188710bf23e02026c0a3023a01342fe836f1c2202dc032903d03fb17044a5404d803e04740518127009a07ce0f993d101f215c20f9c2d9043e170459081fd04d9013663f801515ea19dc54381f1009a31c42ce866121761cec773915f0a0a1a32026c21f0be64d3c0268c77175a22a4179927481470c941d2811d064a007c1d081f318a617ac1e482d9003e19d410f85c11296047c051806300ca009c3a885fb0b2a02dc2b88f0f072a50ca0f9c01f002a2bd46298a8703e20ef400f801515ea2a1c0f88c5f18fe15c40f98bad05ee3e943c2873d0e123afc1a68c710be622a2192c11d273a139400f839b05b20ee41fa939d27a215c427b89ff0a4a0c921fac22d0ade19d410f85f90b82252c08f806300ca1d442fd8595016e1ddc09183691d0e3ab471a82c10d8a4b0c72343b98bda314c1dc8c7f0bf20f221dccc5f18a60b642f683b9079331c42ce83b7273a13949e88571077f024c4ff83911d990ee610f85c10be609b463b81e921da4e9439d439b823a005400f83b9073617e427b8b0f0a4a32a46418a930a96121c33391970e7654141b58bb887374e7400a801f077e17cc27b8b0f0a4a32a4641839b15250efe2b884f703ca2c3c6418a93196632ac5dc834f83e20d3a1dcc11d002a007c6298a8715ea07c41dc83bd8bf231c42ce858a8773007c62f8c5318fe3e943c2873d21da3afc63b85f318e10a367e889f2823b0a341dc811c8087010c88343b9803e0ecc1dc83a5003e317c6388465077a40f463f43bdaa1e14148b043b9876632d42e1839f074a0ca69ce84e518be314c63883b708ca0ca47668efb1da10a3610f811d051a007c1dc8127286252a477595070c8a3bb41d98675002a53c41d28be715ea2a1c5d685af03e250048978c76877304741cf828d003e0ecc1d2939d002a2f9c57a83b9150e15c433a821f023e40fc4ff840506a73a341a943b998be11942d78ee303e21d7439e8e010ae2059463b43b3874a31ea1d6c09325021174131439b890e199c8d081f11f2a1d0c18883978e56127a1c8cf0f1a2210e21a9c26d04de018c3a893830b2a3cdc1c58618869f0bdc1a1c66328310cb62aa884327050b0e7cb953c823b007c196811d0b8632d416184f7195254f439d8ee7064a32a481e9161219a32ca192cca909ca4e741928c828587007c62f8c7108ca0b0a08ec32d051a007c1a184f7211a0d3c10f81272a0e52a4a18808d18020054587811d17722a4c14281f1225e5004655434fa73a13946008015161e19d410f811f045a13fc2b88349152617bc04989ff1d8a20e46888063245d0d260f882cd23c50d0e10f801517ce2bd462f84650b5e4dec5438343023a50c21a1d39d09ca17bc2b889ff1bfe1a12196c01f231d0c967628305876e29ec76642b3924629cc53f42919cde39c41eb8b4a851b007c9e841f980c6082c3a88025298d065e841912f211e4ac40cb835682eb179c264412b985a0edc61f409f8cce3e52023c3c91dd500f6407946324cd007e02380a500e6002c03b801d007a12b400f8207013e409c3e181751bda093470e82ed0521027e01e80470016007400f8207204e04ac023911d013d05d63da833f0fb1027e023801f013e1f0a00fc01f007a011c005801d002a082c0fc8ded049a0d7400d84ad02ea044c89b87550d4e1fa476789551ea607c4162879e82eb002c00e8015041637b41268e1d038e0d7405780a5003612b40899137228a1d540ba845d1ea60b146f9861d0ebe1dd48ac87e30d01007e023803d002a07e4005801d041602bc052807900e6007c88e824d075e10d43cb848083f300f40238015095a0a343cd84df0f361f7c005801d041601cc03b911b049a387489b8e0d1c06138c28d865d074a07e2146c047002a0a3427b879a851b216c4034167854e48d4774404d843e4d22023c04701420132088ceeb07e90136023811102ce071c02684cd0a823ebc2898887107e09344ac8c5c809b011c1b284ad1eb6059c01e80470222235c026890f09fe2a22026c1f124220d744b48829009a484425683630519013627f804d13090a3662a865d284231e412cc88709ad059e0b381110255059e0238167099a4e7433b812729c63d4428e8521016d059e088804704b2) (ReplayFast.packedGroup 6 0xf661384631e490026003821f269e013400f80090be60c1499685d9037653b40f14009803e013418b821f000e07e49a7811506d20c0c27f8009110e011c01e92f103764d7c2c68406807b0454004888709fe0e94075803c808f00545938a4b008e2caa075c485090e18ac9128982807b045400484ff007a03ac48681f1130613fc4d484d10cc64954a0685050c3e24ba075d35f01d650e201ec4cd026e04cc04f918b0eba24344d393db12ad002627e893d188e176424384d10376078c92a85050011001e026801f000e00f407e82d902560dbc2fe893f1166245c39680d310c601941d490f707264ffa095c00701fa013401e801f03f60b642f684fd24221a141d281fd0b2e43dc86083a9025635820fec2d9002a07f448990c083fb13f449e8c3f15ca2e8c24391ed064907ee00a8c7f18e22bd45d682f70b3a152c33081fb073e0e8496983f9229e2a0463b41fb8aca3dcc39d84851dce1c1c25e868c81fb00f4003804d003e03f40fd82d70fe2246446041fb996a170c1d483a10bb235ac32b40fd800e00f407e801f009a32d400a9211074a07ec64b8c9b19220b0c88041fb874a121c8f684d103fa027c0fd8749178227cc5e541fd96560a3458e41fb85ee027c7b987850a961a2c6614101987e24f41468c4681fb013465a85c3003e31fc6388c7b0cc20a348808de11e4a314c3c381e908ba138c39c935511a615dc0fd403d800e087c01e82d903fa17ec130403d843e0134003801f007a0dbc49b860507423f6c05b8065129609ac2cb81e90ada1cf43ae80fd09fa17643cc8c4481fb31ec89d8c26807b19d410f811f009a0c5c003801f007a03f42cb85af09fa13fc62289a70bde06ec0498847072248ba07ec01f009a001c01e8317002a03f45938b2b1606198c27e8ae509fe17bc10e89270202203a07ec01f009a001c01e83a5062e03f427f8209192e24f464a89830bde0eb2104c4fd09fe0e9424384d1013e1e1413384d1090e0e9466489a9188e331c0dd90c7244e03ec1cb874281fb007c0268007007a013418b801f09fe03f449e898302032744049839c81fb13f427f83a5003e121c268809f0eba1e141338cc91352311c30a84091845027e39e87270ada0c4c24f403d862e2f9c63f8c7b175a00f41d085ef18fe0c5c62986630b5e087463b89d102463bac207403d98a6198c2d7803d18ee49c4345403d98a6198c00a8af505ee16bc448828f0b9a3c94345846308ce117c3c28789184e1cf4384869d13a215941a6861702fe1544163827a800f0134003803d06de17f449f80b701a6218ca6a403d800e013400a801f013e03f457a8a4b163a0e942ce803d09fe13f4493820915c903f600f804d000e027c080921101fa0c42194c1bb267903f62ce8c9117822a6c8f684fd09fe03f461f899d197e0826238820886230c445da8c9b151e324417b919503e2152c7ca8495159d0c461d2848723da134427e83111536298c192c54b05ee3dca188c1f1232e1cec3a187070e56127c18885531ee63e5465f8549178230fc4b9912e820331fc6388a87175a167433081f105ee3afc7ca873b090a3b9c383868d210e3ea204fc015062e087c18293d70be6027c080893d09fa311c4c58c43069e2e8a182c5c1218217ec70881b3033a4cf2080c5f3013e0e942f985c1013e13fc27e81011746251c87d90c102a64a447084101813e0bdc0808a8f0ffa3252080c2f7090e04045518a9f0cc6154a080c2f703e2465c39d87451dce1ba408090c1058a0a64a3082678cc61a2a080c4fd188e0d0c621409f975a22a463b82f724e9001e0268015003e001c0808cb5013e2bd427f84fd124e0ca4572409f809a222400f801504ce027c1d2801f09fe13f41a491970e8a1bec18283250376251a182c1f109fa13fc17b9365092a0c1449e832913050d264868a79065314442948810860b0dbc0f888050a22267461f826d910e204204fccc126362f2417b8889192e121c04f426797ce31c463d8a870a9607c413685668203001c026801f002a040457a84fd09462b92080c04d000e007c080830504cd0c962d783a5173a298ca55937a860b16bc1d2801f09fa0c141a484a314f10c162518bd884db1cf43ae93da84cf13f42518c4482032f9c63d8a87175a16bc0f894010bfe31da003c04d002a007c0038ad3164e292c59585af008e2c7433080a2808f00542d78ad3062e2c0c33180a2800f007c0268015045a0c840238cb5020207fc908852d04ce001c5e0828d1769001e8ca800717ea028c5474007890e0bdc1d284d11ee613f42a785510a96001c54d41ff996a0ecc6648cc126362f242a5866105ee2b3c24a8f72820331fc6388c7b26522a1a023c01f009a0c5c0fc81ff008e2fd454782cd03e24aaa023c01f009a0c5c0ff81f90a5a08b419082670202011c17b8663090e0e942d784d11ee613f427f854f0aa2001c4864101923a2e7453183a50691011e17b801f009a121c13386630a5a08b419083a50b5e13442a98f7309fa153c2a88007153e29e413f84d7008e4a4444340fd83e20bdca0c40078cc6121c0f891970e761d0c3a28ee70e0e1cac38986e900da127c08080fd000e0b34346837f054214246d44007868e219c003426798362a8c5e583a50b5e13f40f8940126f6311c663845d1086135a0ffc1f9002a332464b931b1792198c17b84fd09fe))) (q (ReplayFast.packedGroup 6 0x2174104409f824e005c023888906ca06ec1b78007003e511c42e800728ce121c26883a5003e4b04515809f0eba1f5a023c01f0316005c003801f06ca4b9400f8007002e0d940fc4017803e011c003812703fe07f457a826104b22bd41d289cb0b6e2c9c9ee86530c2e1d7439e856d22c607a400b880e84c3011c00f81ff024e07f457a83a50376057c00389cb0b6e2cac296832106f63e448348345102e172c593870116061b3c331809d009a34b482e880e83ff007c0038047139616dc5958127040a292c0f681fd04c22b4c164820915ea0e942b684fd0e7a2b9441a81ff1605098609381bb02be007c00389cb149607b410285b70a5a0c841bd8f9106ba0d141b182c515821c04080879f0d9e203c04e8d2121590826175808683fb007c023818b924e13fc57a404783fa001c0238a3b024e007c0c58a2b288e096400f8007288e194c00381271456165c0dd8835267a17ac23890c128ce099c2828663138e3efc2a6937122b5062e09381fd000e011c00f818b288e082412cc653043b17b40dd809308e2211c44e8cea8413007c0038047288e194c0938047000e28ec0fe81bb003e062ca238259106a428ca3384cd090e07fc5d7849d013d07fe0dd933d0cc614143c286888317001c023801f288e194c00f8007008e07f4093818b288e4b0451d85ef012648440fd9467138e198c243854d0f5e098c399845d061e24120fec01f000e011c0fc92e483172b9c10282eb0316021a0fcc4ff288d021e5158208808f049c003801f038e011c8348f5305b6021c51585cb03f207fc15780d483f307bc50984fd03fa2822043c127008e0d8c00f80071ea6071c8348a2b0b9607e40ff824f1f260abc04385d883ff34f4776828c83f307bc37e4047824e071c1bd852d000e007c1028ae7008e3e441b182a70a860404287887a8203057c51585cb0aba0bb4727828d1c3602e4044809d082636e470286cd0052553a023c127000e007c023859b043a2b9c102835d04f617cc49785d908e228f408081f6808f001c5158127000e166c0038363003e2b9c093820506ba172c14680470cea07e41448e690203040445441f995ce172c1468555065a3bcc8974047808e07fc27f81f911ed08762cb8ae706ba099c497854d04c22c4c1d0856b0e761d1438386e90df60872130c7530eae1bdc374826084f7171c13d828d87420ea4739427b9a7a4042133c5f30b55049e00f8127000e16dc52842618e1e08762db88f7136627ac8dc8a34824f049c10e425993660cec5354127803e00240938007003e090c0dc8f7506c641a4420820515ce4f442f58ef508da1004452868509e610cc21b8d3d09ca40ac9cb4127803e0024093821d800e4ba400f8260824f0d7410e82430372001c00f93d114a2024c86381ef01f6049c27b8bb92a2a2b3c37c854d0e8209646554127975a049c56786f90a9a1d0463b82598ada0e7c8aa41f9935207e44ce421d803e002400f8007040a2b9c12c821c84c351c427b943484b3090c00f81b9000e2b9c12c8a51231e0b2c30b875d0dc62ebc5bc82a084b3007c124ca9309ee2a1a121c01f0ae1088654380ff12190876175818b0413172c73641fd9dde250a0fdc093002e3fc48aa41f98b621984480875f0c2e090c20641e7811603820b2c5e7149d054e46d8478825704ac5a687bf1b5d04ae1218231049236ea093caf526ca2eb2092ccb309ee31fa055c5e70156100c23594ac823b0d744218117075e45540b287bb20f60d8c43141179086179c204800f011e15f48aa84370c9a238c2f08f092105044610f934f1379013634585af24e1002626d8b0e800f0024003801f00e601d444b84ff22321eca004c007003e450a003c04d045a007c190800706f60d1c37f8111022e22340044117802a138c71e89ba8013007c0268007045a0c841bd834700121bfa023ccb5008d044602b81170011015e1b18675024e138c088400986c60d748298365002a002402b8221020313fc4a3890d124e26a44c182f703e220a4331941904b224ba02bc35d06c60024829801518f62bd45438bad0b5e015c4bb88290202096463b410183e227d202bc4130a5a057c281400984421762003c00706d60022023cc7115ea2a1c08e8c528013007c02680070012040402383032302190c1b481250bb246a40ab805721120d6c287945310dd049616b810302a6183a023c04d2422013400480070202007c02341038bde0c0c14089b9024a257c44384031e5e3f9a023c03d09fe13f407e80470376024c95e41018012001c0268015003e0404081812709c61d2c968895e820704ac27f810303f2249c4ce859d03cd07e6238859326bd079e0fc935f03cd07e6238859303cf24344d48983133a07c48ca8574820713f461f85d9127a0edc268810303c504ae63f8c7115ea2a1c62991950b3a07c42ba41038bca0ea41d085d90d0a22d41e28d6082030024003804d2422007c01e84fd09fe011c07e935f02ae0a4c30640fd996a26744d4828d1305011e65a8100807b32d463f8c71051a314a004c007009a087c9a78009007a17b416c85c1265a18ca01ec0070606002433a821f023e0da40268317003e00f40f384ff008e17bc4e8888701d6269c49789a925e2260c331821c81d706ec4238a3e808f17640ab810321124a2201ecc7f18f616bc6298663007a17bc4e8821d18ed) (q (ReplayFast.packedGroup 6 0x106482f90ed169e0fe41cf928c81db07c40f68ab7002a277a06ac1f1204102b604f8329172202b45c68409208213c2056cb5d015a1d74408845d0b5e1852056c73d244d027e5ae81c11ed641ac99e845d171a2e445c085af074a4a02046cb31013e1e14046868b171a428492f409f85ee1c2435b8fa9069a053c13a84f114720fe45c684af170102360468b310d161a3c92f850518550236877925f0d15021e054837080eb160487b404781520bc200fcc8f25e5006e227860c800f011c003801b002a007c3e7885f06822322023c01b003e001c405885f067a232200fc01b008e37b4003801e80af197496c40478036001c45884f71109007e3d284ff1109006e00d8f470036007c00a80070b7e041c1a08950803f028400dc01f0036001c046401f800e006c00f8075038e0d9402b835d0b36027c1b18f53010e049c02385ef035625ba023d0691456001c023836305b60354056850526265362056cee91345027e50c8c8880eb006c003804709ee01d2046c0ad25f9021e1c18363119901d657d8ca280af4a9465e404781fa31a200dc087008e006c03a801f000e023407c8c1e808f001c046804700ae50b2046c01f003601d4834818f060e070c1014087a42201d200dc0752422001c60f8075008e007c003801b010e0d9404689da80eb040c00380ed02ce040c003807501da040400f809f09b21974256830505ae062c41383b71a1e45643bc87470af2083c0e540ed803e414c04fc103000e03b4043c09f010d03b60818365000e12b49ce8f5b282a03b2081c04700ea007c0038103187613f46344103800e08741cc40eb890a108203ac01f0206414c075800700ea048c27e8adc820703ac0038c1e81db001c651942d06ca329203ac07518d103ae00f811f01da03ac49b87f081d703b400f811f0376431c08285ef01260e44423800720a6040409382d7045a040c33a821f0ea216542cb800720a6343c33181bb218e04149218f2508ba03ac8cf802526d503b600f811f20a6001c0768106824f23c42e44103800e343c921818b0202007c09381030c0d049e003832102c22c5c6348bbd090e049a08fc007003e006c0ba85ef01260e44043810109aa27fc27281d90cea087c2ca811f0aae0d4a0ecc0070202021c26a85ef196a0efc1db818ba30e32da0bac0930bde0d940dc8121256a431c0fa81051215049e1db85a30cc644043c287870e121cbc39c8fa91fea12c43bf91c08203472c6444087a85a328a02bc4fb2379007e00f921100ae021c0038101024e059e56e84fd00e9049e00f81bb010e015c0938007095a46ac8e584d91eb5058626c92948203001c043805701db46f427f807480af007c02b859b00ae021c256801f000e0d8c0768e3d1f220d9426681672549015e00f810116fe015c4dd4101803e0904076c087000e0d9425688f101da13fc47e40ed91e23d6c63540a381ae2aca043c0a3003e05842cd80ed003e028c0b08205000e2c5c54c8a2d03d60d745de80870be632e448d81071f220b148384087800e071c5168a9903d60dec2968cbb06c60b2c0438c690202268a0b0c00725f903b60518205000e2c5c54c8c89145a171c65b85ab03d643dc076411d89fe255a088c501124d028e00f9211023a007c0838007191231a40518111196e0c14091c4fd187504460dd8111126232f2088c66718d2134424384fd18764cf42828f450e621e2c34440a3800e322454c8cbb0246028c27e84a31875028e0038c0b059a13442438cbd0cc6120c051868b07aa1e1c088872f2429048e0038cbb037632dc65a8667024613f461d81278a525352091c0071816028c65e411d803e0904083c007073100f627e8c3e803f011c00f803d000e2bea01ec03d008e001c00f942c807b001c01e93c7093500f600f803d000e328200fc047003e001c27b80fd941e0cfc57640ad8dbe0d0419f8aca813f13dc03a4047808e027a048cc9d086d00f6003803d01220cfc583803d01220cfc1a08007015a0d9456540ad89c2119419f85bd000e2c648738a468123001c651803d0b7a001c232822d0c22172c1028a990b760b2c73c8647010d00f60038091143e024400380ad285a00f40038091015a50b41b280ad0122001c640865d09b241b43b986b70e122c1c54884ad194a0d745db849b183e047464f8ee90a0a0d42056c091013f001c6514091800e007c27b8a0e803f007c02384f7000e01d6a148bde808f13dc0038c68803f0d9400f803d800e078424d401f800e13dc7818c69095a23c462585071dd1006e003849a802f3274a17400b913e10da003c01f000e005c00d801d0016409c103898f22f221da00dc017008e006c8138c090dd9006e00b803d099600f40238017000e007c00d802124d23d2c7a380a10cea0bec32a8f43020e396c59285d9269204cc091812f06ea076427388870a8900f600b80750f2a007c00b80211e8e00f427f80fc80eb005c7a380210caa007c03a86072022176203ad0ad02ea1762023c0171e8e090a00dd027002f001c00f801700ea002c00d80730faa206c04881ef067621b40238ded038e1ecc0898160808f007c003801710361f5419d886d00ea02bc0568047037221849e84047917a13ec3d94017824e005c1b78007003e011c04f885d06de0d940c58af5037613f457284a303f622b20c5c9cb15a6081452581ed0592) (ReplayFast.packedGroup 6 0x1c2128b6f0666045c0108262822f03ac2128b6f1e06053c02d828f04b20a24075907712fa1e1408b87090a1505560038163120503ae07580a1001103ae0759424824b0d342e8870f0c6a0ba208bcc35193d03ae0a7805b051e4f4412c940b03a605940a7805b051e07bc9e88259061a09fc2048155037a045c0eb80eb0f42069459e86850c8638a40cb40eb80b607c40758d3d0d0903ae9e880eb237644ba075c14f27a2016c147825928160bdc03b80eb033a1ee2075d3d100b607c410f8e85007a049407586611f2906f60de87c682cb053c0f7805b051e4f4412c940b05ee053c9e88ef52996016c1478259281605943fe92e082cb238c20485f5032e50cc64e81648493279c27b89e283df016c9e8814f051e0964a0585e703a74b842a6827705ee1742087c00702c5016e00381ef0492053c02d842712f23bb432185a080b707bc12485ef03a6053c13d8eed2256190c291805b06c22334087427b83a609ec7818425024909ee0e9827b084a03f43328293281641141404293829e055c140ca7d029e07bc12481d320ea4fbc140845310aa437a13dc27b16dd0a2652b8ba8850307bc931824884f7074c0a781ef284a0d9c2144263960e13dc576424983a6092400384251e79098629188ca83df074c0f782b28413001c1048b4683df001c5a381ef0413280c19880a115b507be4b0814e83a7001c0e98bcf03de4f420e9c1d309ee001c98e826103a613dc0038b5d041251c2130c1d309ee0806003931d002a08020e9c1d30bde001c84592ac8413005419a8a5083df0cdc5a341d3a93a074c1248021067a29120e9c249029e0acc12c81ef03a60824190897d019905560aa8491211d096621381e484872af41978a528483153492386370ba1082600389d683df297c27b8a60829f126c00380190ae1046e279917f1c61027e0038b36807b00f400388a3013e0054519409f807a0984608403d823632dc04f8bc106c200f40a785e905023cac7e7414f9982027c5e083611986001c5c3866501422c741bd8cbf0d161e1439e927d196a1a2c3c4869d248e50344d78f2481e7056c079409f98e200f404f85e9029e422c58e414f807a027c4678949029e330c301879c829f25240038b870cca0ba438781ef1f3e03ec0a78fb083df027c65b8007170e0be401e86fb0e1e0c540f78ee0813f32dc0038cbf0a9a31c404f83f90236082458e82411986090c12c88af099d0966660854d2a0a1cec9134243890e22bc6484241800e2e1c17c803d0cca1a2c3c284ff09ee13f43b3899d195230fc24285ad09d908260108606823731c408d803c813f31c401e809f1982046e16e84ff070606e44ce409f98e232dc65f809f197e1d4c257409f8e3a489a01ec03d133a13fc638403d84b2098c54d88cf061a00f465b90b3013e1be437986e70e0e090410485e7296e3cac03d80891d3e09d48a88a690bc63a1408d4241953632fc12082431781027e0038b8705ea0704467809f062a28cc07d838322a209b60f0826c807b00f46384263995213dc63841678cca059a0f7c27503d207bc78e82d514650986003887284b3028458e409f8662027a121c2f704ee0d32104c24312f2082204fc007013d090e3f98b1d196e42cc07d842717824d9437c874118e20e942b684dd053909069af8cb68443001c4fb421fa02a406210ec2fd12810856003931c81ff24ec07f8b5c806300a40188d90841f177428885ef0c8613bc0ca86c9110e022c90f94d501b60ae2104c0070b49081e00391da84070cfc55541ff86620ce458141fd94360ccc4df41fb800e259458193c916d50206355808083f311347d541f5a1c6009473041eb800e4b1a0f0c2e1223a21420ecc0070455072e1108a4a8357081469e817582ea289a0c5c20511ee28b44d989cb13d228220bac1750b762b9c5254175945a16ec54c41679a56142a0b0cae506622d3a093c007136d048e00392e6823f001c0964107858208bc10a408f886e10cc04783ae820b001c06ac425019901ce0398079086d02b600380cc814f001c451409f814e16b404f40a79702029c5ca8511013d029e41e868716ba029c5c884f716ee02340e0933d26be3d8c42840a7811a296c9af8105166102365ae8697081202345c885f3170e179c8508a8125a6029c5b584cf2116296c1cf8427156e2d745988487170203542a595050e7502365c08093127603f4213808d0a2202b2046c093127603f421384090bce20f40468b430d0a027c3208513110e157a053d0a116d610242f3847115024b4c94b843714b6165c02287a90a86428c28284cd076e1cd439d8b8101da3afa049c4ff16b902365ca8b31014e2adc07c80930a0a023407ecb7709ee2d72049c0a7156e0bdca09868f04ea1e143c687090e263ea40a78a39020a296c049914d02f20b149be40f981fa2d3a053c37b014e03e452d4105971a09dc5c080ed0b5e07da081c15702031a14322835a814f029c5c040fd89fa2d72053cb430042029c598801513be2e5432a80fd20ba2e3207ec5b1059e478430b878103d21d6c28283191dce19448ba868a81f342d45ae864f01f209d413b8b8d225e265207cc021172a03f407c8b8081fb1b843838ff5069a2adc17990b481f303b414c829f1dae0b2403d8b9113be005455b8ff50e1e1e3407c8b8d0be644045c340f98e1a1d34385871d01da))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec41181951de1036e00f80591bf618140df918b0a2202a406d84f0803f001c2889511004201642ff81090c0a17e40548dfb027a535400f84f109da06548678643016e0dc446e80d302ae47c415a8b66803f0164084813d29aa17fc003866d01ee190c3288e2f003d03de01080590bfe02a46fd9375032a0dc4443932302a1036e00390408167036c06f94d480b302cca6a844f0a22016407b948d0c121ee408940f78166535422785f5023603fa02ccdfb016653544448059089e02a428880b701b2001c1b892f90c95021e06c814280b3008402c8087016653540ac85dd0a2217d4a888f2323e2523412694d90b8632d41d085d70e4901660ac80b329aa02a42fa8059027e37ec1b5836d11ba008407b4159816653542888159267a11ac304415981665354227811b10450546a4492f2823702cc288819513821822081cce9020335d41e88d6a810f02a4043819502ae001c1b84087816653542278511015203fc47082df0202001c04341018a2213c405994d5089e03fc4708409218903fe28885f5267a208a059c007016637ec2fe9192816702cc0548dfb0a22377c29f8021028203de2e18bb3024502ce0548dfb01b60bbc4328dfb0a22377c22a84590a7e13b477781410b862112054c1c70206535408083610a22046c054916d016617fc07b882281671444081811b29aa11dc8b680d301b202cc07f8365014232d42e18bb30452081412682350315046e0808df2822714442ee933d0c1102ce08194d5020237ec31480df11ba1f4405985dd08f9040ea6a81011f7637ca080c1c7089e535207fc51106c203fc08d810109da040c22487e0820714441b080ff023604042768dfb0226040c71488c50bbe0b6ca6a80d30edd046e07f85111bf63dac0a8844f1e7d044e1b0820f1dd9040e288836101fe040427684110046057405488ca820312440b740ff8a224dd42788643091e3bbc22a905d082103e60ee8f61056d03de47580f680fb0b4403e955081e70584504408b81fe2ada042c007261501de057860e80e70cd40494017802e01cc2f5804302ae109c045404380e617ac845801700ee1024021407780e617ac00b8077010a13a4045c6850c8a3c82042c01700e617ac8458043829e17ac0219273086501de2f5908b083a074a021c5eb24e6010c21c40738bd601dc079808b01f201cc042847502b207e427840f98bd61882042cc9d00e701dc07980730bd6005c0818437295a034431980f9010a0dac72a4085802e17ac03b8103295a03e434a84ed22fe021207cc5eb086e10cc0228077002e03cc08194ad01a218cc07c85830236056c2b78f77019e02e41cf892100e6422c30886850202241c08981d71a4e05ac68541d783ae22dc1eb8cda83af075c6a183d719ad075e11781cf0582085c36c86ef05a633641eb8d4c820334dca9f8cd481e717ac20481db147249ac079815914d23274363407380ee005c2f58101020601cc0eb836d03de188464e41ef8bd6213c31941d78202005c2f58077020601cc94b8a7d03ae0b94a568c9d08da05642788fe127f5075e00b85eb00ee040c0808073252e29f4319847510a213c40ac8c9c81f317aca2994ac80e7170408080170bd603e4039945326de52b2039c5eb020203e421b8433008a01cc1d78fdf004a2514288800883a73bd4276410180ee17ac045d08b083a13a40804077811610242f581d724b21a542f5908b0116102400b81d70d0a191492c819d244a10040e98405033a19149b1800f00ee327430785c1075e50bc3d4887b0245075e27486850caa10720e9c017011610242f5840524b20a1c20081d30c66003c0ce886f01a20ebca1741d38bd6496403b81a5833a3272045c5eb01161a12048c6550245022e321835909e5005e2f581a5002e455c342824b01220af415b808b06ad024600b85eb0d0a45e45009157034a074c154809083a7092c50085eb057206f6045885081f311c40044017834a17ac2748401002e1a14322824b033a0d6c437808b08ea03e200bc1a5080a100427480790bd60c2c0ce835b10de1ad404582bd24e6005a0d2cdf5034a13b43219010834b288c8bc841c81f317ac15c82bd285e09f445d4093800e2adc0498a5b000e195434285ef01f1024e14780070012024c49d8197821a510c0dd8bed2065024e003809281d705e49a380d301d50176003805c821f2c540878165800e2d020b1c2770481053e0128011041504a68c4821c822f116c34a860e81fb14ec23d40eb885e1f6c853408f852e147a02dcd0d0d09002607e805b066a0cbc004405b80b603f419080eb019a51c2004c0fd064203ac02d80cd00120054528405b81d6045c2f381290bea422c07e805b0b6a0cbc409405b829e045c2f3812900b60a3c12c908b0bfe102413f80fd02c60cbc55e8263175627ec2cc808f0e1a11744ec416381d6045c2f3908b01fa058c19994708253045c02d828f029e096407e80eb032e005412180fd01d60594601832f0251065e0cb80fd01d6294c19a8248832f03f4075816518060cd4123416581fa25f408b40fd800e065c0b29481068203f20cbc00701d6399a0b2c007002a1a4419e80fc82c703ac580411781d62f3c0b18a03029e045c56d8f47066a2d1a0b1c01515b6045e0758b29179d03ae003811702c6005456d828b01d5058e08b8208824b09dc092411781d6) (ReplayFast.packedGroup 6 0x1a47f7404f80d2013a02cc069221900060348000809b01a435c403b80d21baa018c03b006208b40038f6103bd00ee1168007006208a407f80f901ee024c07f807306722cac04980ff045a001c01881dd06722bd427e80f3012e203c58b8665009900c601880f9045a172a018c0f9007608fc049805900ce0c8c11b822d006243c47168131014a03c482b40a5806203e402c806721e208b48028031007608fc87880d90352029411b8093064638b40cc8d5f01f2016403382130672001c72181391d6e00f41e986731d463acc5d091ee806303e401d823f012601640338323042608f419c822d000e44242ae80f52a560bb470d80b901a2037c6748d9f1b1e00c4074900f007a19cc7518a2e806300ec11e823f1b5a024c19a80ff1b2200c40b480c91b46060407240c9807608fc11e8de71b5a024c1918d9f0422014c19a8007032603bc81a814d019214cc25d8185088e036a033c22d04a23d5c2bd4059812600ec1918231047e03e419c80ff045a0164128857b1c5604d409880d71c9e0c7c033877d1c3e381415d81691bf2249a033ce1f1c9e430c702816902fa249a02cc22d00b2048c02c809300760c8c11b823f045a001c010810d25fe43c40988e2c80b3024c01d8323047a08dc11f80591c5a3c146cf405980b23e348784059855e00ec11e823f1e0a33a4342403b8076017c12a89e521e2352480f803b00be08b44f28205014200ec02f90f113ca024c19c833501fe08b40038110807708b401d8123004200ec0948dc7045a001c1b9910300b100ee05081291b8e00ec0e18f70807704a41168dc70efa381c04980ff067240140338151007639440be8e2102d2249a094c0f901260ce4a7e4111821a2b4a07cc0f9014203e43ca809306720cd45f3800901260cd419c80f9045a065c08e410d80420dcc881812881f3024c07f8339066a2b4c086822d0b8e024c07f8339045a001c58b80f9049e081483482dd1ec22bd493994a502c103e62f980ff01260ce407c8a4b045a05d458b810d0b2e203c700873b0e0e142c560801701e60e8c0888f530c5a0ea497b40f9845a001c16e85ed23f603e43be812a822303fc407809306722c5c0868597045a05d45258e010e761c1c2858ac1002e079408880f2821b024c07f8339045a04340918b17065608140ba8a4b0be6203c2db8e010e761c1c2858ac1002e0a32086c22d000e08a4086415187020942086c09301fe0ce419a822d15a60cac1028175007a48b49254093812608b400381ee812700241168007061a028404980cd02a20434a2190b503760c0417f817d17da1df40b584a882a302840a8420f8142043a07fc33f01fd07be0878ab701ff08b407f8009000e0cc45ae80070662083c00383311c7a2dfc7c884cd16ba007c0f7821d17220b9c84b8b811286190c416421d800e007c5ca84fd169e02345c68b81009b0e94026421789c60022107c4ff1275082e25d8f0e83ff09c487881ff1ea60e0c0dc831c83ff0284138810e83fb0cc451640f3800e03ca0acc15903fe07f20acc00702b22752104c113074a0852101c2e3014d07b665e801f1945025e2aa912e80d3001c0f6809700d20cf41a087ef002a1ef20f6c069066e025e04b800700d21094417806903da0ccc40441ed80d2005419c87cc812f01a4003809710421fdc19c80150f81025e034800706662082039c01f001101a6101806910d6025c40c801500e61f4a04bc069065e21aa038c423214d01be0038ede80d7025c7b24069912a01a427f87b080d301a4004806b11aa4174321889509fa21d42d6908280db454405b406b81422064038806f118e41943ab870f00da21241b0835d11be20ec332924880d31f9c00481c100d201ac03788c703da1f4c00a8007103220ec74f81f105ea1b9437086f70e0e0c5403680fb10924d647a981c909c6078450688991ed611ac3b241ed80123e4446387e703da01ac03782c505361b9438e8fd71129080e003883a8227081c0898b1683f33f0415e41f385222d2c1f187ac820f030c1608f1b020d07be92f855b1935076e54784251515075e1d483af008a43e20e9c8870a7d072e0dc8988831738f40044105820a23c20b7c245011d05ae18d8143060240d20b0c3a502c2372c11e8e7c82c308dc3e4415d807a001c21280a682b729542128a5a82b3001c1018b6a82ab16bc1d181f280e70cec0394151800e089a093c65d0cf5046e00393848227001c96440fd81ba03f2087c155024d015e2dc80568213001c24940ff800e4eba07bc10f164d036e03586ca81a7001ca1f40038472000a059c0072729017651b805d13fa001c76c405d8142017451b40b181522c3c0038425160d02a600392ac810f1ca430b4059a00a3c5200fc01f00b218146fd808726ea06540584087803e01643028dfb010e0db405840878c86036c054801f0a2201643028dfb23261e8ca6a83711c5e21a200fc0db003e144402c81090bfe18140548dfb104623ec0ca80b706e24be405990371c86034c29e808681a737ec02c860501ed02ce02c86050bfe208c33680db11f602a40ca83711bf602dc05980cd219e45dc33f801f004210449c484eb004a004406980f7a3265352069c68301a60e8415c8d071aaa33dc1058e650395036e00f80591bf618140df918b181e02a406d80f70a52108c79c40f780b2007c28885ff0c0a)) (q (ReplayFast.packedGroup 6 0x1a0c32a83d507a63614272813f1022016c049803501470edc053403f80361a0c67d80a319ee0ea41c8843719f20e341eb83af007e332a051c3e107c634041348cca80870a3c00e804300ef126403b8d811a021df44bd8ce900fb2b0c07a40778caa28ac13380c702ea33c469b877d2489010e02186291455010e147955f00ed0076147801d0086037c31482ec80870074021828f003601f42e585c701460a3c00e8c490036195407881751a72048c9ae939c8147139432a8123247a0b9c2f9845b133101f61478043003a01f403bc655021e01da03ec01b0c8218fc2cb8a2b0b5617cc14391d30afd0076021807b051e006c34180af003a028c0058391075201f405580f319b902ae1f483e119c501f600d868300f60a3c02180af003a028c005839107523c3c2cb86410c7e097403e83e507c2149c1d08d7d2706093409f83bb0ba501f614786551aca358c1f584171ace1d9409f824d12ce01f4683400b8d0635bc1f083ef1ac2002c66f40a38b2e006c320863f0176028c6b083e907ca337c6b8825d09ca165465a8ceb0a4d0076057807b0156035405d8d7501ca0e7c00e40bb9892006c34180ba803b037c62486830c620bbc2e18153003a1e3ca46883708710356624801b0d0609a46ba80bb87223bdc3ac9501004a52342f98286815702bc03d801b0d0602ac6c08d7507220ea46b583e307420f7c674824d0eca3612055c0af00f6006c341865504be09a4055843b0176338c66e83df08360e846728085049a139404988108177006c03a91b0815701ec624801b0d060ea42098391086e337c6b78d351a860e3405d83ed000e1b749b583af1ae21a8c684800f09ca1ab46d58287297234940558864815f01ec34180af00be0f741e883d701ca03546b240e598921a0c06f80ff014635aa057c05500f6006c34180af01ca04c4019812119d2028c12e8d6b1a920f341c381cf01c73614272813f0a6e14f409c805b1b0e34b468d818501c6019e25580668243037c624868304d203fe31882ef0b8623742278f370f1e523441b902506be10e499d927926d5039634180b304d2338c1e58cdd01ab0ea421b838d075e003ca8540b38d06360467483cb001635aa057c07b0d060f3c1ea80af1aca338c005c3a91fbe220401f800a815f0f641e78597076a01ec00d86410c7e19540518cdd1a66359c12e84e5027e14f42ca8d411a0e05f4691857302d22422051c0df1892220414280af11324182021c07b0036190431f868301fe0ea47ef83910252010c2cb83dd110202cc051825d007e165444f8cb50c5210da021c01b0d0601ec07f83a9072204a402180a301660f5c06a82951a7a557c69b40d59aa6557c6a740b399b20a5466a404380361a0c03d80ff07520e4409480430166007c07240b38752312432182e104c1010e059828f000e035400d86450caa010c6348b1719122e0465e8cb9076e0bd401e812526a213fc5de9343132d010e00380d500360ea47ef828f1892191432a864302422b24021812b137204b4a958377028e09e4272412b9fbe0ea432188030802182a021c64305c6010c20741218752190c9af812105c6103a090c3a90d0604ac21b838d075e178409081bb01c904ae624864301be2c8c42684ec81ab1a0c1d4864101a902ce34183a90c8202cc06ac4090bc502ce003801b00e62db41d482c50c8a1a0c32a8105019a035417180b30d021de434e861d08ba10dc004923d038e13a49a991d681ff01ec00d868301fe04ac1c88129079e0532095c01b0c821a0c32183a1025609340948f0f0bc6054400380cd012613b20a8c0f10741053607f807b0d060f44095843b02620a546a98f6d19b104c669e8f6d19a904ae1e683d1051e0e84126812b052a34e43b28cd4825735443b28cd8825334d414a8d4c81ff34cc14a8d4a81f301dc12582f081e3195408740af816a2372048c6550151006e00d80ff0f56006e00d8007012202bc2e082e50bf603c407c80b6822319549ab40af815e3c040868fc701c904362458e0d11b9039632a809e815f024432a8215015e0994072810d09ee02a492d84e311ba14fa086c655042a024422d84f71fb6496c05440af8caa08540b2811301221a0c05783a50b5e13dc6b580a90752496c28a86211fb502be32a81650caa08540898683074a16bc27b8d6b01520ea492d84e30c42074a023cfbd008d007634180df11ba02bc310847c803700742e1801a80ef19540d5401ba23e006c4448008803701dc00d40ff8012138c9ae4077803a32d200dc01d0c7e190c00d860d217e11648df84c1027225ea00ec641003a214c0398076803b195407c801d0222043407f41119c2204364688cec803b007409c80f9003a035caa240ff9082048a07cd25b001100761258655003a0b8c10285c70b5634f407bc10f02e903c63208853019a03c200ec627003a092c32a82150246044c053826f029e49cc2ce881e81eb0f8c6b540f387de3592078c24b0caa1e8441594f51a7903be024877681b70f8c1eb8d61006a0e349b58d08803b03bc00e80db04be138c003822b004a22048148f37117103be9a5825d01ae435a00ec01d01b7001c114401d83b20b9400e80db2a890396341873f1c19036e0c893be81b30c2414140c9806228b205cd27303ad029616d88ca812f181423988ca812707847ba4069806227c400a821480cf) (q (ReplayFast.packedGroup 6 0x116435e90f71e1e0ed401f80370d06195421980571faa34dc2b183a1008e375202bc01b0016035c22c86bd007e31241f583e11ace13940a088510a85002e0068043007e165c01b86410c7e165465a824b0c52015c66f8d6f014e002a02bc03f196a010c1718070801b010c01f8037001a312400d8655174e097412b8cdf00a633541ea83d907523f7c6718ce5082610b446e8f370a7a332c0bf852d19a600cc0d18da902be2b246664043807e00342d58a2b049617cc063840a807f010c01f825f093100fe0218037007e33a2021c00d00361954021805721ee019c6ba800700e20b540ed83b702ba2a5a038c01b0caa028c0fd40678c4e170a02bc043006e0034624801b00ce099413485c119aa335c003805705aa0b840ad8323199e402c5108851247a139202bc007006e006c162865502ca044c10a81fb090e0e942688cdd21d23f7c02b8071156e0c4c043849e80e3001c01b801b0646390c66740678086006c320863f0caa16549c18d4900460e2c6b5804700ce0b541044067800e00dc67480d7001a006c177815b0646390c68d4047800e003412582e30be603340884043806e006c320863f008612649c18ce900223f72021c0371892006c87b85c71aea33a43be80b311ba18a4227804722120294306403f800e222a01bc03700361a0c01f839115863c3c033903f00863124219844b1fb6191415289b91dee008c321880280cf00dc00d86831e1e00fc1c88ac308663bdc03d80430caa053c033403f803600dc03a83a9006e017c01f85a700e20fbc0558d64807f010c00d8037001a092c17190f70be600fc05684fd150d010e01b804301be112c03b862908f901de00d803700864764aaf80bb0136139406f8f0f25a60bb401b801b0086557c78791d90176026c27292d314561a0c1c890c30c82178c225950101be312407880f9012e533c4664043803600dc7878683008602bc1c840438086126400683a900e228ac125898a80e303d46c040438932006c01b8f0f08260ea4021824b145635ec6c084151ad5010e20983a90caa081403b807b01ee321a01fc00d003629bc53c8a7514ee049c5384037806e00fc0218d6f07de12646ba4043807e00dc006865507ae0f741e88d811aca172c1d4824b0826081403b821b1a6d00fe01b955f0062010a01bc00d189208b4021826504be00fc69a8d4300e218c42e1856f11ba3cdca4681b30826349428f8c75006e33e435082a51efa07446a64071845a010c132803f1a6a097c6a181cf0caa001c016800d00361a0c6b791b1018a0ea47ef806108261a84351851f0d7e1b4c67c8f6f214a34247978e43291205c468a8ff71a3d00fe116804304be0994006801b0d0619541eb83db07a201c469b8d651a8a35f401683a91fbe001c27284130a3e14b401f90a51e5e02640968d17064602544bf813d0376044c68580190115025668b805f0caa349c0a180950d6102662968655000e017c0bf81b31a4e150c06080d5012b057ca44407187a20f6c1eb822d008609942cb800d1892006c16286550c62237479b948d0826147c01b82d50366044c0b2821503f6186c87484870eba015c39e87270ada127c27f80fb0626431c493404380be003400e83a90826010c4bd842d0a3e3402021c3a9082600341f783dd1ade00e6216851f19f1007602f80530201003600d86410c7e1954147800d029e0814782927304ca095c9c183c500e10036147801b003a010c0068039006e3c3c8ec806719ba01d400d864319d20f9467284e50a6e13b2033c01b006e3bdc00891d901be08b403380990176026c27285370a7a03441f48d011b0e025469640d1803602ec04d84e50a7a14dc06f8cf71a4635a404ac095291606140af810d06f6068205dc3f107ce35aa04dcd6707d2361204cc01b00e9019e017802d1a6500de01c80df045a312404c825f0c62170c46e9061089e3cdc0da948d0f1e14b48f49025033a22640ca814310864dac01b8cf919960f4467b4037a91a210c9b5951f02fe1904aaa86b30afa057c0e6803719be34d469290131a2900de04d8cd519ba339c6678cd1070e00dc073806681370f446a08d330182348a04cc0410ef601c6081805380a6402466f4053879e0f7466e40419a0233e41ee8cca8073190431f826904ba004c2ca80410072014c6804039807201c2020c63f0c82165402080538c5232d2020c01b0d0634f46808d491aea35ec3bd8053039e0e246b583cd006e038a009c0df1892006c3418ef71e1e112ca8080250c52418479b878f202e2264142400d80860074147801b0d0600fc009800d04d20974a6280bb1a8a3604320863f0caa35bc2ca8573040632d2006c013003a010c01f828f0082338c6b783dd07b636046be825f0019004e00e8043007e0a3c0538041151a010c147801d007e029c020825f0132003600d84e500860a3c00e803f0082034432a800701364d9c04a91c3001a07cc06a923d0a86044c09b8019002603b206ac53928dd026e021828f003a00fc0688811012640ea04cc0d1003619543b08fdf2386001c0c681cb02e6151c496853501510106068801b0d063c3c56184330132026c0088041078a3fec00d881109ca0c9ca9d85c105dd029e00d86831242531405380bb9e1e02be5618432814f097413486410c7e19542ca80af1aea32d417180a70b3a044a057c2690036) (ReplayFast.packedGroup 6 0x1c0058655026604dc6668383036e044c10b819302ee00d600c8bb08027004c025804d0942013c6678ce5006a04cc666404f8016000c2c7804b009a013c250801300ae35f409980351a15015e00580030b1e012c026804f0942004c31f864307ae0f8c02b8f770f8a00d468440579ace12ec028404f9a2e46fc7bb83e31a25013602580130006002c2c78075009a333c672924d09c901365b084e50a8604dc68b83d71a29012e00580030096163c0268075009e0144009865500ae339c672805b19bd015e005858f00ea170432a805707ae35f46bf805b89ca12ac44681fa80af001c00586831ae635c46ab818909ca00142a181b3038a350c1158e0f004a3cba028cd611aca0f5c66e404f8016000c2c7804b009a01d432a839f017e13944468208809b013c028804d031235fc1f18ce680a3002c6ac83e319b5013600580030096163c2e08115237e42ac02791d5070a0094250805100ae338c6738ce10092105402682c103b2335a026c4411096013202bc3e31afe35dc22281d900023512027c00b0006012c2c78115237e47540128f77094217046b28cdd1aaa35a42208189000207646a0404b800600c4005858f0b8e17ec0788a130faa002427f8db111ed004e31f8643099a14fc0098115098a4e72024c00b0095004e0098048809755b40658cda8093133429f800319c601240208d0a8093133429f800b0b1e18fc321939d2aba3ddc3e24013899a14fc1f68ce7199e004c020802f199901060a284a1273900be005812f0705004e297809080070104009800b04d600bc0278cdd1fbe0ea4024800319c6032c0098cd7008208b4341865524e6012c012838b071a053c66f8437147e0aa421f83d307aa2b4466c8ce519d233342e1856f000e00d410684a102fe139409680d5199e12ac673404f800600bc67183cb07c2337c4498ce8805f0124020822d0026000c02b8d450582013c6b2955d07a202ac6be8d6f1b02170c2b78d65005e002cab68643000e01843508f7d04320c8c68b820b21aa13ca027c0030026015c6a2800b2ada010411686830caa0ea47ef805b1ade0f746c085c30ade013c939804b004a0e340a78437147e0aa45648d4f1a163e3c36a900c80b7004c020800b071649cc135405780260f8c1eb83ef00ae35246a08f771a85015e1eb8049008208b4001804f150a170c2b780570b0246c202bc6830caa0ea47ef92730096555c012838d029e10dc51f82a9291235346848f8f0daa3dfa027c06700810126001800b1ab2336c1f183d707de35546ab8f771abd0106005803100ba01048f585cb1abd0106018805d00060104024804f23d6172c6c0404f8b962a12024c03100ba000c0244041802600b402e80030082012667186130b9633a2020c013005a017400191eb0092172c6c0807d008100b6016804f19aa08e4697404f848a2032016c00b19b634c41198d3e8027002c3418655005a013c2e285a92226004c69e82b701ed004e00586830caa0754009404f8016013c01685c304e5013e003802d238d012600185cb12f500b62c8802d0006160c4bd40438bbe474a016c02d00060f741f785911add00b60018ce307aa164466f4003805a165c001800b04e628aa020cd3d00161a0c32a82bd01ed00b6001800b005a013c2e185cb008233940218cdd079a19e466f40438d060ea4310800908d611ccaa380b68083000c016804f0b96002c2e18679045a002c02080431ab601246b8404f99d234f46c28039008500b6001800b00ae016c03885cb1abe34f46968245005a01ec00e804f23a215bc0058d5f0d423df4aad85911a91013e225800b1abe0f1c86983c3215612ec6c380251af6389c1128445009e352203dc00b1abe09141d4842d0826023c68040778b223a0487140718006019e00582731f3609aa02dcce90b86160c67485cb0006002c1354057826e0374784853d0902139422591be80930f446b383a9085a104c0478cfc8087002c1f383db1ac2355c1d4842d048a104c0478cf88083335469a83db1a7100fe0058cdb07ce355201cc44b0d0602ec35e8777094201240a2805a80271754102400383d2117432a80130086000c66e8039076a112c01f8165022616bc31f8655022608542b687430e360fcc26680d309a207ec0a28d07217a143409785408073002c6aa80c30caa00c400e8d6104b6170c1ed8d410ade359c1608f9d0db60e0c69186d1042a0df427b80a9034e14dc0c28d688007195402587770006337c939814f051e0ea401884130071000e001804b00ce33841c484430016336c02181e90d0619541d4927308261884216814f0572332c13a80410b2e096c66b801b0226085427b81f701520ff444387210445010632a8ce90036015a001c3a90caa010c939814f051e012c3bb80310016104c216851f19ea0f6c0208cfd04b6170c7ce8cf30ade33bc1be800280cf0e341d540478096002c3418655040a093c82683b1085a07e2021c6550016001c0918f610b9607fa01fc00b1ea624e2009c39f0d06113c0098037299a006a01bc6550411006e005842a8027002c0068f5308fd003632a8113042a0e9c042400b8d06195400d8c49006e00fc2cb8043001a002c22c93810d7a004c66e80ab0eb218a4a46839104de0ab40a740138086002c023801305aa18a401f865500af05942d78112808f010c782800b0036)))) (q (q (ReplayFast.packedGroup 6 0x247a984ff0429004e32a800b00123d4c0028fdf159208546828d0306fa0472002c0090caa002c7a98215000600040918065006e35540028d2306fa2ec4683800d827e21442a040058002050409d803480071a0c310911b11da2e7a000c0050006184432a8001001a0f9c1f8801308ae006c00e8039033612fc7f986af07823ecc01f85c10be6009401180111a824134082812d047234cc4e58a2d064207c408340138012000400683db07ce0fb4001801308e235ba00ec0090002003426680050006006c29d814a8037002c2c78f772ab9003600080030caa006c0068ccf003a11c40208ccd005e034a00ec00d199e00040028003075233741e683a119be1abc25f85f302090036006801b8002000c005858f19c60f4c1ef8cdf1eee3372006c115000213340a580050d0614ec07e939d0c42226a000c0030002339400e8cdf001a337402983cb19d21894671400d800233940028fdf001a333c0cd84b7023d00361d4800119ca007466f80550016336c006801b005610b402290a519c60ebc024802d00760b0415f8cd700de336201dcce1087a002c66d80050c821a0c01d80430bc6045a021c003002e49e201dc22d000a000c308800b0d060a3c49982b7007605fc1ab402d808a0ebc34183a90c42001432a81bd029d00ae0158001001a006c1168ccb0752104c0058cdb000618443418625086e0e3493980b919aa3e1416082bf19ae010c66c402b8d060ea4310800b000a000c0d28632803716ac2e38ce8801b000400d80310019006e2b783a90016336c00280030caa10b402290a50b1e338c1d78ce10b82116c2c18049087a093c66b8cd500b205fc0c1886319a5003600288d10d060ea42098001000a000c0058655001a49cc127838d0b8217e421b90c108ea067411d400d9996002c66d80030c221a0c66a82bd1f0a0b0415f8cd719b217cc8e94001800a002c0008457003600746ad8d6707522b0c1c58efd082633f4939800d011e34e200ec0050006002c25a802b0a6e01d42c7401b80020f8c00d801c805712d4272401d800a000c005858f1e9e35f200dc07307d200140008003003618946c2401b88ae190ca9184b50a6e14aa000c00300020ea400e801307c60f4400d40138752004a000c00100260f44001801d07c6006e3128d6e80270074001862500a10006209800b0caa004c6b88d57000210b467c801b0a3e0a3c14b887d1a69006e0058d57045a09140238d348003002c6ab86830c420014001858f1ade006c27284a1096e345401584371ada011421e83af004a00b46a18001030621440678d24805b160c0ec402b89ca128406d8d6e8037002c3418621000a14e400d802b1ad9006e2968d6f0006002c3418d570186104c30883f9087a11a47978723070a1c7c1fd40139fbe1a0c310800500060f5c009801b08e214e40168f2f1aee00941c28443009a012c69b404d804a002c00286552292079c428404b80163564ab68413000a000c30882451cc61a8435487150d3621441fe82d303ce17341438d4e805b002c002802ba14a0384428401b9fbe0f5c0098413000a002c27284b70036356468b802b1aee0e34852927319f605bc69b402b87ae002c6ac80030d06163c2508fdf0c4200141fc8443086e01141d78025005a160c0158d4502fe0002016c00b1ab2128432281d91a8a50c400081831dfe21440e18d268057001422d80030c8602dc00b80891005006e3418621000a069400140138826000c00586431afa356c20f842d018635e467e8029002e200c8cd815f010100361298245005a161469e4005800a004c00391290036195410a801300960014006804d075200ac09b812f006b359c68384d1028900ae0058d551ad21954691818506fa00ac68381330a82034c6b3402b8caa044c0188007005606840af8034809b004c001865508e2027a006c037000e44a400d40058026002c02691bf0896001488f80370706070c02b40058006004c025863f0c86013426291bf001a112c005804f000a3552027c04f075100160038d130312001403b8d40809f004c321841f09d90036225800b1aba00c40068413009e35a4561838b24e633fc0478d3a809f0fa43128d86801b002c1d493ad001a35a2026c04b0026000c026804f1b06016c6b984e507a211c41d48d6880b7001c005844b23b20f1c2728d690be611c47a980cd0741013e026804b00260f6c6b991d907ce35a2026c04b00260134027805b07b6345202dd1d907ce344a027c04d0026000c0278d18809b012c00980030016062402684a70956001c0278d5b1ae200140fa8d46809f1394005865508e23d4c04284fd04290136009804d0016195432181fb02b21eac8f3838309ca13bc276814902da112444c404d80163d4c32a81fa809718fc32a864319ce012c667804d19ca1314253939d0a82071c0fd404d80260134001800b09ca11c429e83a919ba00361c1800c809b012c6738013237e138c22584a1199e062432a911f009a334c09e8769199a104c08c86c10d5a013c66e820901ba015e0d880b6809f002c66d8ac3071649cc665808319a901360058cdb0caa067c1be8383028601a408983a501de3372025cce70caa012c672804d09420514666802f025e334c2a0853101510136009800719ce013466680e91c8501360258ce5000e03ec0a2818d094a008c77b8cde8097) (q (ReplayFast.packedGroup 5 0x31fa025c005175901260028b2a808f00144ab4045800a251a021c00513d5010600289a8807f0014504403b800a292a01cc005124d00de0028a34806b001449d402f800a284a00cc00518f50036002892f001a0064004400d800a24bc0048005005e00344074033800a4d7c016402f800a00540188a34800b001c0024029802a065a00cc961000600640188a068033000c1d48961038214b4147815f06f6006c51585cb1cb2027400586cf0d9a1a943568019296e384c05e807f006600a473989351bb500663be80190562376c7398e631d5d00ae018800d0056000c618940480570c3410a830d001a000c01a402589fa25f4042400d805e0c340168039099a078c0128037005a00c47c8800d00560b145738a0902aa017201bc21509fa00da006c02b001900e61868e3d042a43bc0fd84d109fa078c01bc427010900be00f802e806b13f4042402f800e0dcc0dd802f003e0de2017c0b5033a065400580eb1ed500b61cc802d284a00e454c852d000e07b45c0802f162e00dc17a8023197204945de803503f900de4c98007003e00e40d6803706f100e60dc91a7019100de9f28b17000e2e0400681fc806b0d7c464803504da3d4a01ac035001622342f84035806230c4516402f802a0322016c221002a044a000c001191d00ae0008824804b0004416402380023fa200ec00115e1006e0009180803300043b6400b80021a12002c00b000a01cc2d9820109be3d6c084400b800a081c00a8220800b00141998425279a02840878005084a01cc9808425278e02846ea800b22b21de434e8425278e02840048f9101260b1491e845d0c3a07aa006d3c70392024c151923c801713340c54005884a0284557865f000a2c54005906d0ef21a742dc800d0162119430a400d814200142128b150b7201cc58c901d0142109448f84ff15d9002e26f8aec800b083c05082e300160284212800d041e2abc4468a4700e62c640588005018e203c8ac87730e1213ec285891f03ca2afa006c00d0027000482e400d8142083c171800b00e6109458c80c71eb5002e2708f530161001600090ac80073bb4000c00100be002c32a800700123d4c01b8113042a000c03984df021216cc00c91591dd206ec3bc85050e320fdc2a140038002195400580091ea6048c0328215000600140dd800d001200140dd865500163d4c10a80030002048c03280130a86113c03640138002002432a800b1ea60854001812300ca2142002c0090caa002c7a9821500060004091806500c618fc32180050eee004c0a08135098e07ec2688d711a3212ac4288d828027195400580091ea6001c0098bb101160cbc49386550016) (ReplayFast.packedGroup 4 0xc64006c0050045000600e801b02ae00049f7803700d10006005801302ae00e4020827d05560d540bc817b294e063c00091ff09e63f8c24784910085000600683f9229e00f433a8001279e10449ef804382163c4a020c15706b619441818eff09dd00de244803709dd00e601c84f9009d00e600e8050806f148428e823a806b001400b40238006019427e805a8033003402f804902ce001c02e401780ce000c00b804100ce0064006803509fe008c02240358032003400b804100ce012c011c97d00a5006600b804d005a010400c84ff02c6012a00cc02d002e013402081630089005e0038067006e00b402681f10046019c00b8019005a00dc004803909fe00d419792ab008e0b147a94039801a01040338017003200b42a680550cca16bc46c8566806f00c401b8015008600e2029c00700d9013603084ff00a5010e27f805a8083002400f804d09fe010200cc06f003100de03184ff005d00ae0188042801b001c02b800d00b200c41978037002a203a002c005005500b6002802c80df0014381403d800a00f2036c005011901a6002818680cf00142ec4065800a2b92031c00511ed0186002890c80bf0014560405d800a2ada02dc00515e901660028c1480af00145c64055800a2d72029c005150d01460028c46809f0014659404d800a))) (q (ReplayFast.packedGroup 3 0x540088031001e00ba008c01b00121f2c008401b8696016c02e8009003e008c024803b004a0062009c035001100460148008801f13f401f400d802a00aa000c0010011000e00e80018016000c000815700161d8c06c800f1cd60d6c2ed91ff09e6143c248800c801f055c06c87630ca20c2c27784f30a1e01e4006c929004d0006016800103c613340ab800b0be2003432884ef09e64f3c00893c500d64462006c1571cd64d8c00793c500d605e40d781bf1106143c29f40038002179c0194001800600040108023000a00041b080210046021427c811a8003055c00081bb02f2000400982fd0019004e000835b0552) (q (ReplayFast.packedGroup 1 0x13f42f380648007004c02d80070006005a003c4fd00c9000600080130142008a002c0a10003005c0038001000a0022000c00f0002003402f400f8036) (ReplayFast.packedGroup 0 0xa0004009803b00b601cc00180190016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36328 : (runProg 6 (evenMask 217) (s36328,get4 s36328 0) p36328).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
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
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h36 h46 h64 h76 h94 h95 h100 h106 h109 h114 h119 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s36328 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4278,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,Z5126,Z907,Z907⟩,⟨(R u109 Z1899 109),(R Z5636 u124 124),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u119 Z2863 119),Z6934,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨Z269,(R Z4564 u106 106),Z269,Z269⟩,⟨Z1058,(R (R Z5271 u106 106) u114 114),Z1058,Z1058⟩,⟨(R Z2081 u100 100),(R Z5796 u114 114),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7586,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z460,Z4926,Z460,Z460⟩,⟨(R u121 Z1271 121),Z5387,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6094,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3583⟩,⟨⟨(R u7 Z707 7),Z5026,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u95 Z1640 95),(R (R Z5497 u114 114) u124 124),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u119 Z2645 119),Z6682,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4319,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z958,Z5174,Z958,Z958⟩,⟨Z1953,(R Z5712 u106 106),Z1953,Z1953⟩,⟨(R u119 Z2907 119),Z7105,(R u119 Z2907 119),(R u119 Z2907 119)⟩⟩,⟨⟨(R u7 Z314 7),Z4602,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5310 u124 124),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2189,(R Z5840 u114 114),Z2189,Z2189⟩,⟨Z3351,Z7669,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z523 76),Z4947,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1341,Z5412,Z1341,Z1341⟩,⟨(R u109 Z2440 109),Z6294,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3670⟩,⟨⟨(R Z779 u12 12),Z5051,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1723 36),Z5539,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2671,Z6764,Z2671,Z2671⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4370,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5198 u106 106),Z980,Z980⟩,⟨(R u7 Z1986 7),Z5746,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2951 121),Z7288,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4682 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R Z5338 u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2236,(R Z5866 u124 124),Z2236,Z2236⟩,⟨Z3424,Z7808,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z590 76),(R Z4969 u106 106),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1412 28),Z5440,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6418,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3780⟩,⟨⟨Z800,Z5081,Z800,Z800⟩,⟨(R Z1813 u100 100),(R Z5579 u124 124),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2699,Z6813,Z2699,Z2699⟩,Z4139⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4450,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1006,Z5228,Z1006,Z1006⟩,⟨(R u36 Z2041 36),(R Z5773 u106 106),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z3029 57),Z7493,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z386,Z4904,Z386,Z386⟩,⟨Z1225,Z5369,Z1225,Z1225⟩,⟨(R u36 Z2259 36),Z6006,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3527⟩,⟨⟨Z653,Z5007,Z653,Z653⟩,⟨(R u95 Z1583 95),Z5474,(R u95 Z1583 95),(R u95 Z1583 95)⟩,⟨Z2570,Z6602,Z2570,Z2570⟩,Z3829⟩,⟨⟨(R u65 Z853 65),Z5101,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1830 36),(R Z5612 u106 106),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2764,Z6866,Z2764,Z2764⟩,(R Z4214 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4291 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u114 114),(R Z5146 u124 124),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u109 Z1905 109),(R Z5640 u114 114),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u119 (R Z2874 u87 87) 119),Z6978,(R u119 (R Z2874 u87 87) 119),(R u119 (R Z2874 u87 87) 119)⟩⟩,⟨⟨Z288,(R Z4572 u106 106),Z288,Z288⟩,⟨(R Z1073 u87 87),(R Z5276 u106 106),(R Z1073 u87 87),(R Z1073 u87 87)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5805 u114 114) u124 124),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z7610,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨Z472,Z4932,Z472,Z472⟩,⟨(R u121 Z1279 121),Z5398,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2420,Z6142,Z2420,Z2420⟩,Z3591⟩,⟨⟨(R u7 Z723 7),Z5037,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5502,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2652 119),Z6714,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4336,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z968 u87 87),(R Z5179 u114 114),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1960,(R Z5716 u106 106),Z1960,Z1960⟩,⟨(R u119 Z2914 119),Z7207,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4616 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1108,(R Z5317 u106 106),Z1108,Z1108⟩,⟨Z2204,(R Z5845 u124 124),Z2204,Z2204⟩,⟨Z3357,Z7705,Z3357,Z3357⟩⟩,⟨⟨Z535,Z4951,Z535,Z535⟩,⟨(R u95 Z1384 95),Z5416,(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨Z2446,Z6334,Z2446,Z2446⟩,Z3710⟩,⟨⟨(R Z784 u12 12),(R Z5056 u124 124),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R Z5545 u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114),(R (R (R Z1759 u100 100) u106 106) u114 114)⟩,⟨Z2675,Z6786,Z2675,Z2675⟩,Z4106⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4415 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),Z5203,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u71 Z2007 71),(R Z5754 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7375,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4688 u114 114) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5345,Z1193,Z1193⟩,⟨Z2240,(R Z5872 u124 124),Z2240,Z2240⟩,⟨Z3430,Z7823,Z3430,Z3430⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4980,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5457,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2507,Z6442,Z2507,Z2507⟩,Z3786⟩,⟨⟨Z804,Z5085,Z804,Z804⟩,⟨Z1817,(R Z5584 u124 124),Z1817,Z1817⟩,⟨(R (R Z2717 u100 100) u124 124),Z6824,(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩,Z4162⟩⟩,⟨⟨⟨Z194,(R Z4462 u124 124),Z194,Z194⟩,⟨Z1015,Z5243,Z1015,Z1015⟩,⟨Z2054,(R (R (R Z5777 u106 106) u114 114) u124 124),Z2054,Z2054⟩,⟨(R u57 Z3033 57),Z7510,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4910,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1229 u87 87),(R Z5373 u106 106),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R u109 Z2336 109),Z6022,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3534⟩,⟨⟨Z663,Z5011,Z663,Z663⟩,⟨(R u95 Z1591 95),Z5478,(R u95 Z1591 95),(R u95 Z1591 95)⟩,⟨(R Z2584 u58 58),Z6618,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3837⟩,⟨⟨Z864,(R Z5109 u114 114),Z864,Z864⟩,⟨(R u36 Z1834 36),(R Z5616 u106 106),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u126 Z2807 126),Z6879,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4300,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z922,(R Z5153 u106 106),Z922,Z922⟩,⟨Z1920,(R Z5645 u124 124),Z1920,Z1920⟩,⟨Z2878,Z7012,Z2878,Z2878⟩⟩,⟨⟨Z292,(R (R Z4581 u106 106) u124 124),Z292,Z292⟩,⟨Z1077,(R Z5292 u114 114),Z1077,Z1077⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5809 u124 124),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u119 (R u95 Z3255 95) 119),Z7625,(R u119 (R u95 Z3255 95) 119),(R u119 (R u95 Z3255 95) 119)⟩⟩,⟨⟨Z483,Z4937,Z483,Z483⟩,⟨(R u28 Z1291 28),Z5402,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u109 Z2430 109),Z6190,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3613⟩,⟨⟨(R u71 Z740 71),Z5041,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R Z5506 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2658 119),Z6746,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z4062⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4350,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z972 28),Z5184,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1969,Z5733,Z1969,Z1969⟩,⟨Z2923,Z7266,Z2923,Z2923⟩⟩,⟨⟨(R u71 Z327 71),(R Z4652 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,Z5322,Z1118,Z1118⟩,⟨Z2213,Z5851,Z2213,Z2213⟩,⟨Z3382,Z7713,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z574 76),Z4957,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u28 Z1396 28),(R Z5429 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2461,Z6358,Z2461,Z2461⟩,Z3722⟩,⟨⟨(R u76 Z790 76),(R Z5067 u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z5553 u114 114),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨Z2679,Z6795,Z2679,Z2679⟩,(R Z4115 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4430 u106 106),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z988 28),(R Z5212 u106 106),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u71 Z2016 71),(R Z5758 u106 106),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7421,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4706,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1203,Z5349,Z1203,Z1203⟩,⟨(R u36 Z2244 36),Z5966,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3472,Z7844,Z3472,Z3472⟩⟩,⟨⟨(R u109 Z629 109),(R Z4985 u114 114),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5464 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z6478,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3803⟩,⟨⟨(R u1 Z817 1),Z5091,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1822 36),(R Z5602 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),Z6835,(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,(R Z4182 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4516 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1021 u92 92),Z5259,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2070,(R (R Z5781 u106 106) u124 124),Z2070,Z2070⟩,⟨(R u121 Z3057 121),Z7541,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4915 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1233 u87 87),(R Z5378 u106 106),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6046,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3550⟩,⟨⟨Z683,(R Z5016 u106 106),Z683,Z683⟩,⟨(R u95 (R Z1600 u87 87) 95),Z5489,(R u95 (R Z1600 u87 87) 95),(R u95 (R Z1600 u87 87) 95)⟩,⟨Z2616,Z6638,Z2616,Z2616⟩,Z3858⟩,⟨⟨Z882,(R Z5117 u106 106),Z882,Z882⟩,⟨(R u36 Z1838 36),Z5621,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2821 u114 114),Z6909,(R Z2821 u114 114),(R Z2821 u114 114)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4307 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z942,(R Z5159 u114 114),Z942,Z942⟩,⟨Z1931,(R Z5650 u124 124),Z1931,Z1931⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z7056,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z296,(R Z4586 u106 106),Z296,Z296⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5301 u114 114) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u46 Z2149 46),Z5815,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨Z3325,Z7641,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u12 12),(R Z4942 u106 106),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5407 u114 114),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2434,Z6218,Z2434,Z2434⟩,Z3656⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5046 u114 114),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R u65 Z1703 65),Z5514,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2667,Z6757,Z2667,Z2667⟩,(R Z4082 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4362 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z976,Z5191,Z976,Z976⟩,⟨(R Z1975 u110 110),(R Z5738 u114 114),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z2945 57),Z7273,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4662,Z334,Z334⟩,⟨(R Z1126 u94 94),Z5326,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2223,(R (R Z5858 u114 114) u124 124),Z2223,Z2223⟩,⟨Z3390,Z7798,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z581 76),Z4963,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1403 28),Z5436,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2487,Z6386,Z2487,Z2487⟩,Z3763⟩,⟨⟨(R u76 Z796 76),Z5075,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1802,(R Z5570 u124 124),Z1802,Z1802⟩,⟨(R u36 Z2683 36),Z6804,(R u36 Z2683 36),(R u36 Z2683 36)⟩,Z4128⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4442,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z999,Z5219,Z999,Z999⟩,⟨(R u119 (R u71 Z2022 71) 119),(R Z5769 u106 106),(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R u57 Z3019 57),Z7466,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4724 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1221,Z5364,Z1221,Z1221⟩,⟨(R u36 Z2250 36),Z5982,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3501⟩,⟨⟨(R u109 Z641 109),Z4990,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u95 Z1487 95),(R Z5469 u106 106),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u121 Z2548 121),Z6514,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3823⟩,⟨⟨(R u65 Z845 65),(R Z5096 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1826 36),(R Z5606 u124 124),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2751,Z6859,Z2751,Z2751⟩,Z4192⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4550,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1044,(R Z5266 u124 124),Z1044,Z1044⟩,⟨(R Z2077 u100 100),(R Z5785 u106 106),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z3069 u124 124),Z7559,(R Z3069 u124 124),(R Z3069 u124 124)⟩⟩,⟨⟨Z436,Z4921,Z436,Z436⟩,⟨(R u57 Z1248 57),Z5383,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6074,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3568⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5020 u106 106),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u95 (R Z1605 u87 87) 95),Z5493,(R u95 (R Z1605 u87 87) 95),(R u95 (R Z1605 u87 87) 95)⟩,⟨(R Z2638 u55 55),Z6658,(R Z2638 u55 55),(R Z2638 u55 55)⟩,Z3862⟩,⟨⟨Z895,Z5122,Z895,Z895⟩,⟨Z1871,(R Z5632 u114 114),Z1871,Z1871⟩,⟨(R u119 Z2856 119),Z6918,(R u119 Z2856 119),(R u119 Z2856 119)⟩,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4280,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z911,(R Z5138 u106 106),Z911,Z911⟩,⟨Z1900,Z5637,Z1900,Z1900⟩,⟨(R u119 Z2865 119),Z6955,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨Z270,(R (R Z4566 u106 106) u114 114),Z270,Z270⟩,⟨Z1067,(R Z5272 u106 106),Z1067,Z1067⟩,⟨(R Z2082 u100 100),(R Z5800 u124 124),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u126 Z3204 126),Z7605,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4927 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1274 121),(R Z5388 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u46 (R Z2370 u45 45) 46),Z6110,(R u46 (R Z2370 u45 45) 46),(R u46 (R Z2370 u45 45) 46)⟩,Z3585⟩,⟨⟨(R u7 Z710 7),(R Z5027 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5498 u114 114),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u119 Z2646 119),Z6690,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u87 87),(R Z5176 u124 124),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1954,(R Z5713 u106 106),Z1954,Z1954⟩,⟨(R u119 Z2908 119),Z7150,(R u119 Z2908 119),(R u119 Z2908 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4610,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1103,(R Z5312 u124 124),Z1103,Z1103⟩,⟨Z2190,(R (R Z5841 u114 114) u124 124),Z2190,Z2190⟩,⟨Z3352,Z7670,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z525 76),Z4948,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 Z1349 28),(R Z5413 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u109 Z2441 109),Z6318,(R u109 Z2441 109),(R u109 Z2441 109)⟩,Z3690⟩,⟨⟨(R Z780 u12 12),(R Z5052 u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1724 36),(R Z5540 u124 124),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u36 Z2672 36),Z6777,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4098 u114 114)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4382 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z981 28),Z5199,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1990 7),(R Z5748 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),Z7293,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4684 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z5341,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2237,(R Z5868 u124 124),Z2237,Z2237⟩,⟨Z3425,Z7810,Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4972,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5441 u124 124),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6422,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3782⟩,⟨⟨(R u76 Z801 76),(R Z5082 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1814 u100 100),Z5580,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u124 124),Z6814,(R (R (R Z2713 u100 100) u114 114) u124 124),(R (R (R Z2713 u100 100) u114 114) u124 124)⟩,Z4140⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4454,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1008,(R Z5233 u124 124),Z1008,Z1008⟩,⟨(R u36 Z2042 36),(R (R Z5774 u106 106) u114 114),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z3030 57),Z7499,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4905,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1226,Z5370,Z1226,Z1226⟩,⟨(R u76 Z2275 76),Z6010,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3528⟩,⟨⟨Z654,Z5008,Z654,Z654⟩,⟨(R u95 Z1585 95),(R Z5475 u114 114),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2576,Z6606,Z2576,Z2576⟩,Z3830⟩,⟨⟨(R u65 Z854 65),(R Z5105 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1831 36),(R Z5613 u106 106),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R Z2770 u125 125),Z6867,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4292 u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z915 u114 114),(R Z5148 u106 106),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u109 Z1908 109),(R (R Z5641 u114 114) u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u119 (R Z2875 u87 87) 119),Z6980,(R u119 (R Z2875 u87 87) 119),(R u119 (R Z2875 u87 87) 119)⟩⟩,⟨⟨Z289,(R Z4574 u106 106),Z289,Z289⟩,⟨Z1074,(R Z5279 u114 114),Z1074,Z1074⟩,⟨(R u121 Z2123 121),(R Z5806 u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R (R Z3233 u31 31) u55 55) u61 61) u64 64),Z7613,(R (R (R (R Z3233 u31 31) u55 55) u61 61) u64 64),(R (R (R (R Z3233 u31 31) u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z477 76),Z4934,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),Z5399,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2426,Z6150,Z2426,Z2426⟩,Z3593⟩,⟨⟨(R u71 Z733 71),Z5038,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),Z5503,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,Z6715,Z2655,Z2655⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4342,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z969 u87 87),(R Z5180 u114 114),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1962,Z5722,Z1962,Z1962⟩,⟨Z2916,Z7213,Z2916,Z2916⟩⟩,⟨⟨(R u71 Z322 71),Z4618,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1112,Z5318,Z1112,Z1112⟩,⟨Z2207,(R Z5848 u124 124),Z2207,Z2207⟩,⟨Z3372,Z7707,Z3372,Z3372⟩⟩,⟨⟨Z538,Z4953,Z538,Z538⟩,⟨(R u95 Z1386 95),(R Z5417 u124 124),(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨Z2452,Z6338,Z2452,Z2452⟩,Z3713⟩,⟨⟨(R u76 Z785 76),Z5058,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5548 u106 106),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u36 Z2676 36),Z6788,(R u36 Z2676 36),(R u36 Z2676 36)⟩,Z4108⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4418,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z985 28),(R Z5206 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u71 Z2010 71),(R (R Z5755 u106 106) u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7393,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4690 u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1195,(R Z5346 u114 114),Z1195,Z1195⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨Z3469,Z7825,Z3469,Z3469⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z4981 u106 106),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1447,(R Z5458 u114 114),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6462,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3787⟩,⟨⟨Z808,(R Z5086 u124 124),Z808,Z808⟩,⟨(R u36 Z1819 36),(R Z5586 u124 124),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R (R (R Z2718 u100 100) u114 114) u124 124),Z6831,(R (R (R Z2718 u100 100) u114 114) u124 124),(R (R (R Z2718 u100 100) u114 114) u124 124)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4463 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5245 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2058,(R (R Z5778 u106 106) u114 114),Z2058,Z2058⟩,⟨(R u57 Z3034 57),Z7518,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4911 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1230 u87 87),(R Z5375 u106 106),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u109 Z2339 109),Z6034,(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3545⟩,⟨⟨(R u46 Z665 46),(R Z5012 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u95 Z1592 95),(R Z5479 u124 124),(R u95 Z1592 95),(R u95 Z1592 95)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6622,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3839⟩,⟨⟨Z875,(R Z5113 u124 124),Z875,Z875⟩,⟨(R u36 Z1835 36),Z5618,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u126 Z2812 126),Z6881,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4302,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z926,(R (R Z5155 u106 106) u124 124),Z926,Z926⟩,⟨Z1924,Z5646,Z1924,Z1924⟩,⟨Z2897,Z7014,Z2897,Z2897⟩⟩,⟨⟨Z293,(R (R Z4582 u106 106) u124 124),Z293,Z293⟩,⟨Z1079,(R Z5296 u124 124),Z1079,Z1079⟩,⟨(R u46 Z2141 46),Z5810,(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u95 Z3256 95),Z7628,(R u95 Z3256 95),(R u95 Z3256 95)⟩⟩,⟨⟨(R Z491 u106 106),Z4938,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R u28 Z1302 28),(R Z5403 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u109 Z2431 109),Z6202,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3619⟩,⟨⟨(R u71 Z742 71),(R Z5042 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5507,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,Z6748,Z2659,Z2659⟩,Z4070⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4354,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R Z5185 u124 124),Z973,Z973⟩,⟨(R Z1971 u110 110),Z5735,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R Z2930 u128 128),Z7267,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,Z5323,Z1121,Z1121⟩,⟨Z2217,(R Z5852 u124 124),Z2217,Z2217⟩,⟨Z3384,Z7716,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z576 76),Z4959,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1398 28),Z5432,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2463,Z6370,Z2463,Z2463⟩,Z3743⟩,⟨⟨(R u76 Z791 76),(R Z5071 u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R Z1764 u100 100) u106 106) u114 114),Z5556,(R (R (R Z1764 u100 100) u106 106) u114 114),(R (R (R Z1764 u100 100) u106 106) u114 114)⟩,⟨(R u36 Z2680 36),Z6798,(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4116 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4432 u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z989,Z5215,Z989,Z989⟩,⟨(R u71 Z2018 71),(R (R Z5759 u106 106) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7461,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4712,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1205,(R Z5350 u124 124),Z1205,Z1205⟩,⟨Z2245,Z5970,Z2245,Z2245⟩,Z3489⟩,⟨⟨Z631,Z4987,Z631,Z631⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z5466 u106 106),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R u57 Z2518 57),Z6486,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805⟩,⟨⟨(R u1 Z823 1),(R Z5092 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1823 36),Z5603,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6837,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,(R Z4183 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4546 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1022 u92 92),Z5261,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2071,(R Z5782 u106 106),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z7544,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4916,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5379 u106 106),Z1235,Z1235⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6050,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,Z3563⟩,⟨⟨Z689,(R Z5017 u106 106),Z689,Z689⟩,⟨(R u95 (R Z1601 u87 87) 95),Z5490,(R u95 (R Z1601 u87 87) 95),(R u95 (R Z1601 u87 87) 95)⟩,⟨Z2623,Z6642,Z2623,Z2623⟩,Z3859⟩,⟨⟨Z885,Z5118,Z885,Z885⟩,⟨(R u36 Z1839 36),Z5622,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u119 Z2852 119),Z6911,(R u119 Z2852 119),(R u119 Z2852 119)⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4308 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z945,(R Z5163 u124 124),Z945,Z945⟩,⟨Z1937,(R Z5652 u124 124),Z1937,Z1937⟩,⟨(R (R Z2903 u55 55) u64 64),Z7068,(R (R Z2903 u55 55) u64 64),(R (R Z2903 u55 55) u64 64)⟩⟩,⟨⟨Z297,Z4594,Z297,Z297⟩,⟨(R Z1099 u54 54),(R Z5305 u124 124),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2151,(R Z5816 u124 124),Z2151,Z2151⟩,⟨Z3326,Z7662,Z3326,Z3326⟩⟩,⟨⟨(R Z517 u12 12),Z4943,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5409,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2435,Z6226,Z2435,Z2435⟩,Z3658⟩,⟨⟨(R u71 Z749 71),Z5048,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5517,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6759,Z2668,Z2668⟩,(R Z4084 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4363 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z977,(R Z5192 u124 124),Z977,Z977⟩,⟨(R Z1976 u110 110),(R (R Z5741 u114 114) u124 124),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u57 Z2946 57),Z7275,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4666 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1127 u94 94),(R Z5330 u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2224,(R (R Z5860 u114 114) u124 124),Z2224,Z2224⟩,⟨Z3413,Z7799,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z583 76),(R Z4964 u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u28 Z1405 28),(R Z5437 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2489,Z6390,Z2489,Z2489⟩,Z3775⟩,⟨⟨(R u76 Z797 76),Z5077,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1803,Z5571,Z1803,Z1803⟩,⟨Z2684,Z6807,Z2684,Z2684⟩,Z4130⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4444,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1000,(R Z5220 u124 124),Z1000,Z1000⟩,⟨(R u119 (R u71 Z2023 71) 119),(R Z5770 u106 106),(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u57 Z3020 57),Z7469,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4726,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1222,Z5366,Z1222,Z1222⟩,⟨(R u36 Z2253 36),Z5986,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3503⟩,⟨⟨(R u109 Z644 109),(R Z5002 u106 106),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5470 u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2550 121),Z6518,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3826⟩,⟨⟨(R u65 Z847 65),Z5098,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1827 36),(R Z5608 u106 106),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2755,Z6861,Z2755,Z2755⟩,Z4194⟩⟩,⟨⟨⟨Z247,(R Z4554 u106 106),Z247,Z247⟩,⟨Z1046,Z5267,Z1046,Z1046⟩,⟨(R Z2078 u100 100),(R (R Z5786 u106 106) u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u28 Z3080 28),Z7562,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z440,Z4922,Z440,Z440⟩,⟨(R u121 Z1265 121),(R Z5384 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6082,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3570⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5022,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1606,(R Z5494 u114 114),Z1606,Z1606⟩,⟨(R u119 Z2640 119),Z6666,(R u119 Z2640 119),(R u119 Z2640 119)⟩,Z3866⟩,⟨⟨Z901,Z5123,Z901,Z901⟩,⟨(R Z1893 u45 45),Z5633,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u119 Z2857 119),Z6920,(R u119 Z2857 119),(R u119 Z2857 119)⟩,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4286,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z912 u114 114),Z5141,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u109 Z1902 109),(R Z5638 u114 114),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u119 Z2868 119),Z6957,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z286,(R (R Z4568 u106 106) u114 114),Z286,Z286⟩,⟨(R Z1070 u87 87),(R Z5274 u106 106),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2083,Z5801,Z2083,Z2083⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7607,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4930,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z5389,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z6126,Z2401,Z2401⟩,Z3586⟩,⟨⟨(R u7 Z714 7),Z5028,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,Z5499,Z1659,Z1659⟩,⟨Z2649,Z6694,Z2649,Z2649⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4330 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u87 87),Z5177,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1956,(R Z5714 u106 106),Z1956,Z1956⟩,⟨(R u119 Z2910 119),Z7168,(R u119 Z2910 119),(R u119 Z2910 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4612,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,Z5314,Z1105,Z1105⟩,⟨Z2194,(R Z5842 u114 114),Z2194,Z2194⟩,⟨Z3353,Z7671,Z3353,Z3353⟩⟩,⟨⟨(R u76 Z526 76),Z4949,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u95 Z1378 95),Z5414,(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u109 Z2443 109),Z6322,(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3707⟩,⟨⟨(R Z781 u12 12),Z5053,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1726 36),(R Z5542 u106 106),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2673,Z6780,Z2673,Z2673⟩,(R Z4100 u114 114)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4410,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,Z5201,Z982,Z982⟩,⟨(R u7 Z1992 7),(R Z5750 u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),Z7295,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4686 u114 114) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,(R Z5342 u106 106),Z1182,Z1182⟩,⟨Z2238,(R Z5869 u124 124),Z2238,Z2238⟩,⟨Z3427,Z7813,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z594 76),Z4976,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5442,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R Z2505 u128 128),Z6430,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3783⟩,⟨⟨(R u76 Z802 76),Z5083,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1815 u100 100),Z5581,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2714 u114 114) u124 124),Z6815,(R (R Z2714 u114 114) u124 124),(R (R Z2714 u114 114) u124 124)⟩,(R Z4150 u106 106)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4458,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1009,(R Z5237 u106 106),Z1009,Z1009⟩,⟨(R u36 Z2047 36),(R (R Z5775 u106 106) u114 114),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z3031 57),Z7504,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4906,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1227,(R Z5371 u124 124),Z1227,Z1227⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z6014,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,Z3530⟩,⟨⟨Z657,Z5009,Z657,Z657⟩,⟨(R u95 Z1586 95),Z5476,(R u95 Z1586 95),(R u95 Z1586 95)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6610,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3833⟩,⟨⟨(R u65 Z856 65),Z5106,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1832 36),(R Z5614 u106 106),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u126 Z2800 126),Z6874,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4294,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u114 114),(R Z5150 u106 106),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u109 Z1911 109),(R Z5642 u114 114),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R u119 (R Z2876 u87 87) 119),Z6988,(R u119 (R Z2876 u87 87) 119),(R u119 (R Z2876 u87 87) 119)⟩⟩,⟨⟨Z290,(R Z4576 u106 106),Z290,Z290⟩,⟨(R Z1075 u87 87),Z5282,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u121 Z2125 121),Z5807,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z7615,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4935 u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1288,Z5400,Z1288,Z1288⟩,⟨(R u109 Z2428 109),Z6162,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3594⟩,⟨⟨(R u71 Z736 71),Z5039,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5504 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2656 119),Z6718,(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4346 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z970,(R (R Z5181 u114 114) u124 124),Z970,Z970⟩,⟨Z1963,(R Z5723 u124 124),Z1963,Z1963⟩,⟨Z2917,Z7246,Z2917,Z2917⟩⟩,⟨⟨(R u71 Z324 71),Z4620,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1114,Z5320,Z1114,Z1114⟩,⟨Z2210,Z5849,Z2210,Z2210⟩,⟨Z3373,Z7708,Z3373,Z3373⟩⟩,⟨⟨Z545,Z4955,Z545,Z545⟩,⟨(R Z1391 u92 92),(R Z5421 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2454,Z6342,Z2454,Z2454⟩,Z3716⟩,⟨⟨Z787,Z5060,Z787,Z787⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5549 u106 106) u124 124),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2677,Z6791,Z2677,Z2677⟩,Z4112⟩⟩,⟨⟨⟨Z87,Z4426,Z87,Z87⟩,⟨Z986,Z5207,Z986,Z986⟩,⟨(R u71 Z2012 71),(R Z5756 u106 106),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),Z7407,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4702 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1197,Z5347,Z1197,Z1197⟩,⟨Z2242,Z5958,Z2242,Z2242⟩,⟨Z3470,Z7828,Z3470,Z3470⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4982,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5460,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2512 57),Z6466,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3789⟩,⟨⟨Z811,Z5087,Z811,Z811⟩,⟨(R u36 Z1820 36),(R Z5598 u106 106),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2719,Z6832,Z2719,Z2719⟩,(R Z4167 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4464 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1018 u92 92),Z5246,(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2059,(R Z5779 u106 106),Z2059,Z2059⟩,⟨(R u121 Z3055 121),Z7520,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4912,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u87 87),(R (R Z5376 u106 106) u114 114),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6038,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,Z3546⟩,⟨⟨Z679,(R Z5014 u106 106),Z679,Z679⟩,⟨(R u95 Z1595 95),Z5480,(R u95 Z1595 95),(R u95 Z1595 95)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6630,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3841⟩,⟨⟨Z877,Z5114,Z877,Z877⟩,⟨(R u36 Z1836 36),(R Z5619 u114 114),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u126 Z2813 126),Z6887,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,(R Z5156 u106 106),Z938,Z938⟩,⟨Z1925,(R Z5648 u124 124),Z1925,Z1925⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z7032,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z294,(R (R Z4583 u106 106) u124 124),Z294,Z294⟩,⟨Z1082,Z5297,Z1082,Z1082⟩,⟨(R u46 Z2143 46),(R Z5812 u124 124),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨(R u119 (R u95 Z3257 95) 119),Z7630,(R u119 (R u95 Z3257 95) 119),(R u119 (R u95 Z3257 95) 119)⟩⟩,⟨⟨Z493,Z4939,Z493,Z493⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5405 u114 114),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2432,Z6206,Z2432,Z2432⟩,Z3620⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5044 u114 114),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨(R u65 Z1700 65),(R Z5508 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z6749,Z2663,Z2663⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,(R Z5188 u124 124),Z974,Z974⟩,⟨(R Z1972 u110 110),(R Z5736 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u57 Z2939 57),Z7268,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4656,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1123 u94 94),Z5324,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2220,(R Z5854 u114 114),Z2220,Z2220⟩,⟨Z3385,Z7725,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z577 76),(R Z4960 u114 114),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1399 28),(R Z5433 u106 106),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨Z2472,Z6374,Z2472,Z2472⟩,Z3756⟩,⟨⟨Z794,Z5072,Z794,Z794⟩,⟨Z1765,(R Z5557 u124 124),Z1765,Z1765⟩,⟨Z2681,Z6799,Z2681,Z2681⟩,Z4124⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4434,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z990 28),(R Z5216 u114 114),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5760 u106 106),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7463,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4715 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1219,Z5351,Z1219,Z1219⟩,⟨(R u36 Z2247 36),Z5974,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3498⟩,⟨⟨(R u109 Z632 109),Z4988,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u95 Z1484 95),(R (R Z5467 u106 106) u114 114),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u121 Z2544 121),Z6502,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3806⟩,⟨⟨(R u65 Z840 65),Z5093,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1824 36),Z5604,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6856,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4184 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4547 u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R Z5262 u114 114),Z1023,Z1023⟩,⟨Z2072,(R Z5783 u106 106),Z2072,Z2072⟩,⟨(R u121 Z3059 121),Z7547,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4917,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R (R Z5380 u106 106) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u109 Z2347 109) u125 125),Z6058,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3564⟩,⟨⟨(R Z699 u94 94),(R Z5018 u106 106),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u95 (R Z1603 u87 87) 95),Z5491,(R u95 (R Z1603 u87 87) 95),(R u95 (R Z1603 u87 87) 95)⟩,⟨(R Z2634 u55 55),Z6646,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3860⟩,⟨⟨Z891,Z5120,Z891,Z891⟩,⟨(R u36 Z1842 36),(R Z5623 u124 124),(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u119 Z2853 119),Z6912,(R u119 Z2853 119),(R u119 Z2853 119)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4310,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z947,Z5164,Z947,Z947⟩,⟨(R u46 Z1942 46),(R Z5710 u106 106),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7070,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4596,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5307,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u46 Z2154 46),(R Z5838 u114 114),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3335,Z7665,Z3335,Z3335⟩⟩,⟨⟨(R Z518 u12 12),Z4945,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1339 u94 94),(R Z5410 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u109 Z2438 109),Z6234,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3661⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R Z5049 u124 124),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1706,(R Z5519 u124 124),Z1706,Z1706⟩,⟨(R u36 Z2669 36),Z6761,(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4086⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4364 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z978 28),Z5193,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),Z5743,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7276,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4668 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1128 u94 94),Z5333,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2230,(R (R Z5862 u114 114) u124 124),Z2230,Z2230⟩,⟨Z3415,Z7801,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z585 76),Z4965,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u28 Z1407 28),Z5438,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2498,Z6394,Z2498,Z2498⟩,Z3776⟩,⟨⟨Z798,(R Z5078 u106 106),Z798,Z798⟩,⟨Z1805,(R (R Z5575 u114 114) u124 124),Z1805,Z1805⟩,⟨(R u36 Z2685 36),Z6810,(R u36 Z2685 36),(R u36 Z2685 36)⟩,Z4131⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4446 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1002,Z5221,Z1002,Z1002⟩,⟨Z2030,(R Z5771 u106 106),Z2030,Z2030⟩,⟨(R u57 Z3021 57),Z7484,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4730 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1223,(R Z5367 u114 114),Z1223,Z1223⟩,⟨Z2254,Z5998,Z2254,Z2254⟩,Z3505⟩,⟨⟨Z646,Z5005,Z646,Z646⟩,⟨(R u95 Z1580 95),(R (R Z5471 u106 106) u124 124),(R u95 Z1580 95),(R u95 Z1580 95)⟩,⟨(R u121 Z2551 121),Z6522,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3827⟩,⟨⟨(R u65 Z849 65),Z5099,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1828 36),(R Z5610 u106 106),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u119 Z2757 119),Z6864,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z4202⟩⟩,⟨⟨⟨Z267,(R Z4556 u106 106),Z267,Z267⟩,⟨Z1054,(R Z5268 u106 106),Z1054,Z1054⟩,⟨(R Z2079 u100 100),(R Z5787 u106 106),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u28 Z3081 28),Z7580,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z450,Z4923,Z450,Z450⟩,⟨(R u121 Z1268 121),Z5385,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6086,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3581⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5023 u114 114),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u28 Z1623 28),(R Z5495 u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2642,Z6674,Z2642,Z2642⟩,Z3868⟩,⟨⟨Z902,Z5124,Z902,Z902⟩,⟨Z1894,Z5634,Z1894,Z1894⟩,⟨(R u119 Z2859 119),Z6930,(R u119 Z2859 119),(R u119 Z2859 119)⟩,(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4288,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u114 114),(R Z5142 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1903,(R Z5639 u114 114),Z1903,Z1903⟩,⟨(R u119 (R Z2873 u87 87) 119),Z6969,(R u119 (R Z2873 u87 87) 119),(R u119 (R Z2873 u87 87) 119)⟩⟩,⟨⟨Z287,(R Z4570 u106 106),Z287,Z287⟩,⟨(R Z1072 u87 87),(R (R Z5275 u106 106) u124 124),(R Z1072 u87 87),(R Z1072 u87 87)⟩,⟨(R u57 Z2086 57),(R Z5802 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3211,Z7608,Z3211,Z3211⟩⟩,⟨⟨(R u76 Z469 76),(R Z4931 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1277 121),(R Z5397 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2407,Z6138,Z2407,Z2407⟩,Z3589⟩,⟨⟨(R u7 Z716 7),(R Z5036 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5501 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2651 119),Z6702,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4334,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,(R Z5178 u114 114),Z967,Z967⟩,⟨Z1957,(R (R Z5715 u106 106) u124 124),Z1957,Z1957⟩,⟨(R u119 Z2911 119),Z7200,(R u119 Z2911 119),(R u119 Z2911 119)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4614 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1106,Z5316,Z1106,Z1106⟩,⟨Z2196,Z5844,Z2196,Z2196⟩,⟨Z3355,Z7683,Z3355,Z3355⟩⟩,⟨⟨(R u76 Z529 76),(R Z4950 u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u95 Z1379 95),(R Z5415 u124 124),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z2444,Z6330,Z2444,Z2444⟩,Z3708⟩,⟨⟨(R Z783 u12 12),(R Z5054 u124 124),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1729,(R Z5544 u106 106),Z1729,Z1729⟩,⟨(R u36 Z2674 36),Z6785,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4412,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z983,(R Z5202 u114 114),Z983,Z983⟩,⟨(R u7 Z1995 7),(R Z5752 u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2955 121),Z7373,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4687 u114 114) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,Z5343,Z1191,Z1191⟩,⟨Z2239,(R Z5871 u124 124),Z2239,Z2239⟩,⟨Z3428,Z7815,Z3428,Z3428⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4977 u124 124),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5454 u106 106),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R (R Z2506 u110 110) u128 128),Z6434,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3784⟩,⟨⟨(R u76 Z803 76),Z5084,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1816 u100 100),(R Z5582 u124 124),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u124 124),Z6816,(R (R (R Z2716 u100 100) u114 114) u124 124),(R (R (R Z2716 u100 100) u114 114) u124 124)⟩,Z4154⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4461 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1012,Z5240,Z1012,Z1012⟩,⟨(R u36 Z2049 36),(R (R Z5776 u106 106) u114 114),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R u57 Z3032 57),Z7508,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4908,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1228,Z5372,Z1228,Z1228⟩,⟨(R u109 Z2334 109),Z6018,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3531⟩,⟨⟨(R u46 Z659 46),(R Z5010 u124 124),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u95 Z1589 95),Z5477,(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6614,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3835⟩,⟨⟨Z859,Z5108,Z859,Z859⟩,⟨(R u36 Z1833 36),(R (R Z5615 u106 106) u124 124),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u126 Z2806 126),Z6876,(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4247 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4298,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,(R (R Z5151 u106 106) u114 114),Z917,Z917⟩,⟨(R u109 Z1914 109),Z5643,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R u119 (R Z2877 u87 87) 119),Z6990,(R u119 (R Z2877 u87 87) 119),(R u119 (R Z2877 u87 87) 119)⟩⟩,⟨⟨Z291,(R Z4580 u106 106),Z291,Z291⟩,⟨Z1076,(R Z5283 u124 124),Z1076,Z1076⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5808,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R (R (R (R Z3235 u31 31) u55 55) u61 61) u64 64),Z7616,(R (R (R (R Z3235 u31 31) u55 55) u61 61) u64 64),(R (R (R (R Z3235 u31 31) u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z480 76),Z4936,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1290 28),(R Z5401 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u109 Z2429 109),Z6178,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3596⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5040 u124 124),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨(R u65 Z1694 65),Z5505,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2657 119),Z6729,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z4050⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4347 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5182 u114 114),Z971,Z971⟩,⟨Z1966,(R Z5732 u114 114),Z1966,Z1966⟩,⟨Z2920,Z7265,Z2920,Z2920⟩⟩,⟨⟨(R u71 Z326 71),(R Z4650 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1115,(R Z5321 u114 114),Z1115,Z1115⟩,⟨Z2212,(R Z5850 u124 124),Z2212,Z2212⟩,⟨Z3375,Z7710,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z573 76),(R Z4956 u106 106),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1395 28),Z5428,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2459,Z6350,Z2459,Z2459⟩,Z3719⟩,⟨⟨Z788,Z5066,Z788,Z788⟩,⟨(R (R (R Z1762 u100 100) u106 106) u114 114),(R Z5550 u106 106),(R (R (R Z1762 u100 100) u106 106) u114 114),(R (R (R Z1762 u100 100) u106 106) u114 114)⟩,⟨(R u36 Z2678 36),Z6793,(R u36 Z2678 36),(R u36 Z2678 36)⟩,(R Z4114 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4428,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z987 28),Z5209,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5757 u106 106),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨(R u121 Z2962 121),Z7409,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4704 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1200,Z5348,Z1200,Z1200⟩,⟨Z2243,Z5962,Z2243,Z2243⟩,⟨Z3471,Z7830,Z3471,Z3471⟩⟩,⟨⟨Z599,Z4984,Z599,Z599⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5462 u124 124),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u57 Z2515 57),Z6474,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3801⟩,⟨⟨(R u1 Z814 1),Z5089,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1821 36),Z5601,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6834,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,(R Z4168 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4466,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1020 u92 92),(R Z5258 u106 106),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2064,(R Z5780 u106 106),Z2064,Z2064⟩,⟨(R u121 Z3056 121),Z7539,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4914,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1232 u87 87),(R Z5377 u106 106),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6042,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,Z3547⟩,⟨⟨Z680,(R (R Z5015 u106 106) u114 114),Z680,Z680⟩,⟨(R u95 Z1598 95),(R Z5488 u114 114),(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨Z2613,Z6634,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z879,Z5116,Z879,Z879⟩,⟨(R u36 Z1837 36),Z5620,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u126 Z2818 126),Z6889,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4306 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,Z5158,Z940,Z940⟩,⟨Z1928,Z5649,Z1928,Z1928⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z7054,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z295,(R (R Z4584 u106 106) u124 124),Z295,Z295⟩,⟨Z1088,(R Z5298 u114 114),Z1088,Z1088⟩,⟨(R u46 Z2147 46),(R Z5814 u124 124),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨Z3323,Z7639,Z3323,Z3323⟩⟩,⟨⟨(R Z514 u12 12),Z4941,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,(R (R Z5406 u114 114) u124 124),Z1322,Z1322⟩,⟨Z2433,Z6214,Z2433,Z2433⟩,Z3653⟩,⟨⟨(R u71 Z746 71),(R (R Z5045 u114 114) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5511 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2666,Z6756,Z2666,Z2666⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4358,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z975 28),(R Z5190 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1974 u110 110),Z5737,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z2941 57),Z7270,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z4658,(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R Z1124 u94 94),(R Z5325 u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2222,(R (R Z5855 u114 114) u124 124),Z2222,Z2222⟩,⟨Z3388,Z7728,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z579 76),Z4962,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1401 28),Z5434,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2485,Z6382,Z2485,Z2485⟩,Z3757⟩,⟨⟨(R u76 Z795 76),Z5073,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1773 36),(R Z5566 u114 114),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u36 Z2682 36),Z6801,(R u36 Z2682 36),(R u36 Z2682 36)⟩,Z4126⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4436,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z997,Z5218,Z997,Z997⟩,⟨(R u71 Z2021 71),(R (R Z5768 u106 106) u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7464,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),(R Z4722 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1220,(R Z5363 u106 106),Z1220,Z1220⟩,⟨Z2248,Z5978,Z2248,Z2248⟩,Z3500⟩,⟨⟨(R u109 Z635 109),(R Z4989 u124 124),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u95 Z1485 95),(R Z5468 u106 106),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u121 Z2547 121),Z6506,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3809⟩,⟨⟨(R u65 Z843 65),Z5095,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1825 36),Z5605,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u119 Z2748 119),Z6858,(R u119 Z2748 119),(R u119 Z2748 119)⟩,Z4186⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4548 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1032,Z5264,Z1032,Z1032⟩,⟨Z2076,(R (R Z5784 u106 106) u124 124),Z2076,Z2076⟩,⟨(R u121 Z3060 121),Z7550,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4919 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R Z5381 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6070,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3566⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5019 u106 106) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u95 (R Z1604 u87 87) 95),(R Z5492 u124 124),(R u95 (R Z1604 u87 87) 95),(R u95 (R Z1604 u87 87) 95)⟩,⟨(R Z2635 u55 55),Z6654,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3861⟩,⟨⟨Z892,(R Z5121 u114 114),Z892,Z892⟩,⟨(R u36 Z1844 36),Z5624,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u119 Z2854 119),Z6915,(R u119 Z2854 119),(R u119 Z2854 119)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4318,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z952,(R Z5172 u114 114),Z952,Z952⟩,⟨Z1951,(R (R Z5711 u106 106) u114 114),Z1951,Z1951⟩,⟨(R u119 Z2905 119),Z7093,(R u119 Z2905 119),(R u119 Z2905 119)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4598 u114 114),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5308 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2160 u58 58),(R Z5839 u114 114),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,Z7668,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z522 76),(R Z4946 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z5411,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u109 Z2439 109),Z6266,(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3663⟩,⟨⟨Z758,Z5050,Z758,Z758⟩,⟨Z1712,(R Z5532 u106 106),Z1712,Z1712⟩,⟨Z2670,Z6762,Z2670,Z2670⟩,Z4094⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z979 28),Z5195,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u7 Z1984 7),(R Z5745 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2949 121),Z7278,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4670,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R Z5334 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2233,(R Z5864 u124 124),Z2233,Z2233⟩,⟨Z3422,Z7804,Z3422,Z3422⟩⟩,⟨⟨(R u76 Z587 76),Z4966,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u28 Z1409 28),Z5439,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2501 u110 110) u128 128),Z6406,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3778⟩,⟨⟨Z799,Z5079,Z799,Z799⟩,⟨Z1808,Z5578,Z1808,Z1808⟩,⟨(R u36 Z2686 36),Z6811,(R u36 Z2686 36),(R u36 Z2686 36)⟩,Z4138⟩⟩,⟨⟨⟨Z141,(R Z4448 u114 114),Z141,Z141⟩,⟨Z1003,(R Z5225 u106 106),Z1003,Z1003⟩,⟨(R u36 Z2036 36),(R (R Z5772 u106 106) u124 124),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u57 Z3022 57),Z7490,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4731 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1224,Z5368,Z1224,Z1224⟩,⟨(R u36 Z2256 36),Z6002,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3519⟩,⟨⟨Z652,(R Z5006 u114 114),Z652,Z652⟩,⟨(R u95 Z1582 95),(R Z5472 u106 106),(R u95 Z1582 95),(R u95 Z1582 95)⟩,⟨(R Z2556 u114 114),Z6526,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R Z5100 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1829 36),(R (R Z5611 u106 106) u114 114),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u119 Z2761 119),Z6865,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z4204⟩⟩,⟨⟨⟨Z268,(R Z4562 u106 106),Z268,Z268⟩,⟨Z1056,(R Z5270 u106 106),Z1056,Z1056⟩,⟨Z2080,(R (R Z5788 u106 106) u124 124),Z2080,Z2080⟩,⟨(R u28 Z3091 28),Z7584,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R u121 Z1270 121),Z5386,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6090,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3582⟩,⟨⟨Z705,Z5024,Z705,Z705⟩,⟨(R (R (R Z1630 u30 30) u31 31) u64 64),(R Z5496 u114 114),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R (R Z1630 u30 30) u31 31) u64 64)⟩,⟨(R u119 Z2644 119),Z6678,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3875⟩,⟨⟨Z904,(R Z5125 u124 124),Z904,Z904⟩,⟨Z1898,Z5635,Z1898,Z1898⟩,⟨(R u119 Z2862 119),Z6932,(R u119 Z2862 119),(R u119 Z2862 119)⟩,(R Z4276 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36328 ok36328)
