import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s14132 : Store4 := (node (node (node (node (node (lf 90117) (lf 12819243183) (lf 7584194605) (lf 116553870278696)) (node (lf 42334217805837) (lf 1482925) (lf 3195163) (lf 123152819290184)) (node (lf 10256777031044682629126) (lf 12249124496039062568972) (lf 3252619) (lf 7305604288900155785236)) (node (lf 12013854883) (lf 118211594469526) (lf 119858847760436) (lf 12013854883))) (node (node (lf 1204363) (lf 91882494582086001678942224) (lf 1657386792527724592) (lf 1008900880974020652)) (node (lf 1695889) (lf 1144019321196232862) (lf 3391797) (lf 666609718919331852)) (node (lf 8043618172539944263818) (lf 7449862223) (lf 1138728) (lf 6125057710773940551712)) (node (lf 10846892702916925472774) (lf 69825498701911) (lf 123157785346106) (lf 10846892702916925472774))) (node (node (lf 13221568645) (lf 12148056213) (lf 1007675) (lf 963870381587365942)) (node (lf 5436219409) (lf 14161600707) (lf 3342667) (lf 6493992579054663139336)) (node (lf 2080595991) (lf 123159329751244) (lf 10469310492) (lf 855780692532379696)) (node (lf 3288670217) (lf 1859779) (lf 119860995244116) (lf 3288670217))) (node (node (lf 9740205138888510980100) (lf 450601) (lf 3260681) (lf 981896874993221704)) (node (lf 12013707411) (lf 12027664488512300269574) (lf 3391845) (lf 7010429357724455305228)) (node (lf 123705863954589) (lf 14698569875) (lf 819240) (lf 123705863954589)) (node (lf 11879686315) (lf 1925227) (lf 85768618442780) (lf 11879686315)))) (node (node (node (lf 155659) (lf 16040452267) (lf 1957999) (lf 112156897542184)) (node (lf 385041) (lf 4228341815) (lf 3244321) (lf 128650377510984)) (node (lf 819742003734659206) (lf 112713499443340) (lf 3375485) (lf 7305631310497920057364)) (node (lf 1351717) (lf 15034138836) (lf 139650057355316) (lf 1351717))) (node (node (lf 1597587) (lf 97318457409680) (lf 811059) (lf 1008900882047959084)) (node (lf 1433735) (lf 516129) (lf 3473723) (lf 5903588682303826657288)) (node (lf 18143888236557) (lf 13893198023) (lf 1138788) (lf 7674737335355692335136)) (node (lf 12282290339) (lf 105785658228184424395685918) (lf 14227767368) (lf 12282290339))) (node (node (lf 13221666949) (lf 4228309015) (lf 14093884496544902398014) (lf 963872580610621498)) (node (lf 10805715081) (lf 1613893) (lf 3391829) (lf 7231916385199915925512)) (node (lf 6375596055) (lf 1728595) (lf 116558702215196) (lf 882802290296651824)) (node (lf 90068884478223274941366282) (lf 107598678076771388835266596) (lf 14227996756) (lf 90068884478223274941366282))) (node (node (lf 79174032212100) (lf 34638576050203) (lf 3260685) (lf 112157702848584)) (node (lf 14161207443) (lf 40136939708425) (lf 3539301) (lf 7674512144379207122956)) (node (lf 123156108132508) (lf 1531287650685304852) (lf 98967589650476) (lf 123156108132508)) (node (lf 1433647) (lf 131407411765419) (lf 954857684640038952) (lf 1433647)))) (node (node (node (lf 548883) (lf 1450033) (lf 13503584176538449985582) (lf 123152013983784)) (node (lf 385055) (lf 8523341879) (lf 3260711) (lf 981902373222563926)) (node (lf 7896026205551422750854) (lf 5436465223) (lf 3473789) (lf 7231979443291280621590)) (node (lf 55528894341157) (lf 12765696388194831515674) (lf 117659958689846) (lf 55528894341157))) (node (node (lf 2483101701) (lf 3959857203) (lf 15168323762) (lf 837768491569725492)) (node (lf 7600842271574581133446) (lf 4765294659) (lf 3547567) (lf 7010438362724686807048)) (node (lf 1279039888305635340) (lf 62128917192783) (lf 139646432772107) (lf 7231916400593078714404)) (node (lf 2751782949) (lf 193520556818512) (lf 819272) (lf 2751782949))) (node (node (lf 319495) (lf 105015642841239) (lf 17114710206) (lf 102262098165818)) (node (lf 14027071633) (lf 55531042086981) (lf 3539285) (lf 8781442887394336833544)) (node (lf 12819112095) (lf 14430150867) (lf 12080021544) (lf 12819112095)) (node (lf 8633913991695749628042) (lf 1859751) (lf 15033303136) (lf 8633913991695749628042))) (node (node (lf 221195) (lf 12819325099) (lf 3260687) (lf 1053958868151468104)) (node (lf 46732801187861) (lf 58829979623499) (lf 3260783) (lf 7231817308207136849932)) (node (lf 2617548835) (lf 14295802005) (lf 11543543852) (lf 2617548835)) (node (lf 3154468903) (lf 129207784521898) (lf 98960878764072) (lf 3154468903)))) (node (node (node (lf 1204357) (lf 62125695672361) (lf 62129856716849) (lf 9371783753541599313964)) (node (lf 1187979) (lf 140200551833759) (lf 3260715) (lf 123152819322976)) (node (lf 85232590831888008332066826) (lf 6375989323) (lf 3383707) (lf 7305631313796454940698)) (node (lf 98967120789636) (lf 14698496154) (lf 139650191573046) (lf 98967120789636))) (node (node (lf 4630814725) (lf 12282405043) (lf 8523800663) (lf 1008905279020531764)) (node (lf 3288473609) (lf 13624713411) (lf 3293511) (lf 7231844327605877866504)) (node (lf 1302559) (lf 62128917192777) (lf 6711476231) (lf 7231916401692590342182)) (node (lf 2751782921) (lf 15101198496) (lf 116561923440716) (lf 2751782921))) (node (node (lf 1368199) (lf 104465887019158) (lf 3318163) (lf 9371927876426256826426)) (node (lf 1543675923) (lf 1630279) (lf 3318163) (lf 6051198665889813790732)) (node (lf 6509830175) (lf 14698602707) (lf 14227767336) (lf 6509830175)) (node (lf 11068532859376786292772) (lf 16040878279) (lf 774704902646890524) (lf 11068532859376786292772))) (node (node (lf 1269899) (lf 855786745484361882) (lf 3227927) (lf 117655261069384)) (node (lf 954862087519248530) (lf 8043708269824413548682) (lf 3408241) (lf 7305631306099873546252)) (node (lf 11476967587) (lf 14430134471) (lf 102266661453876) (lf 11476967587)) (node (lf 7449468967) (lf 7315742797) (lf 102259413696552) (lf 7449468967))))) (node (node (node (node (lf 155653) (lf 16040468655) (lf 7315693645) (lf 6711476264)) (node (lf 81000833945388945089052676) (lf 1482909) (lf 3277083) (lf 128649974808648)) (node (lf 10256777044239291965446) (lf 114912724082885) (lf 3449251) (lf 6051252713483388846100)) (node (lf 15235080355) (lf 1761493) (lf 123157382692916) (lf 15235080355))) (node (node (lf 1335435) (lf 97318457409680) (lf 1007715) (lf 94564711465004)) (node (lf 1302667) (lf 1144019320927797406) (lf 3522869) (lf 792723702625468452)) (node (lf 8043618172539877081226) (lf 14027448523) (lf 12080701492) (lf 6493992592248802672672)) (node (lf 10846928731713944436742) (lf 53332690001951) (lf 12483166266) (lf 10846928731713944436742))) (node (node (lf 10000375941) (lf 99517749035156) (lf 208915397509228) (lf 981884780365283382)) (node (lf 9731940489) (lf 15235342531) (lf 3490125) (lf 7231862342004387381256)) (node (lf 4228112411) (lf 114912791199888) (lf 98966515908636) (lf 7305793455477668479024)) (node (lf 1400875) (lf 1859747) (lf 123159530176596) (lf 1400875))) (node (node (lf 79791760605864921497911300) (lf 434217) (lf 3293449) (lf 1008918473160097864)) (node (lf 14161191059) (lf 14430036163) (lf 3424613) (lf 7231790286609372577804)) (node (lf 123705863938193) (lf 8043744303020015894674) (lf 15704342568) (lf 123705863938193)) (node (lf 11611234469) (lf 61030076604459) (lf 85769423749148) (lf 11611234469)))) (node (node (node (lf 286731) (lf 12819226791) (lf 69826572574827) (lf 116554944118824)) (node (lf 647185) (lf 4228341807) (lf 3162407) (lf 1053954470105088076)) (node (lf 963857191810515078) (lf 114362968211596) (lf 3391869) (lf 6493992585651732906004)) (node (lf 29140078370853) (lf 1794139) (lf 102266795671606) (lf 29140078370853))) (node (node (lf 1597603) (lf 11879694480) (lf 679987) (lf 1053936877919043628)) (node (lf 1433759) (lf 4228259873) (lf 3350935) (lf 5682263782215928414216)) (node (lf 15944730714125) (lf 16040714443) (lf 98965375057960) (lf 936836689732173856)) (node (lf 12282355879) (lf 105785658223678075989245982) (lf 14362001480) (lf 12282355879))) (node (node (lf 13221798021) (lf 3691307031) (lf 2089198) (lf 981886979388538938)) (node (lf 11879456905) (lf 46734412161093) (lf 3424597) (lf 7305703361494888349704)) (node (lf 6375858207) (lf 5839167571) (lf 10469802012) (lf 8781532981377116962864)) (node (lf 90068884532267569981440010) (lf 13134604257418382180388) (lf 139652204838996) (lf 90068884532267569981440010))) (node (node (lf 9195012228) (lf 11585104751532957909034) (lf 3162383) (lf 981901273039798344)) (node (lf 12013756563) (lf 44535120453641) (lf 3359083) (lf 666609716973174796)) (node (lf 123156108132496) (lf 12544308434414017740820) (lf 11543314476) (lf 123156108132496)) (node (lf 3288719403) (lf 129207851638955) (lf 1008900880973791272) (lf 3288719403)))) (node (node (node (lf 548899) (lf 3288719405) (lf 17114718443) (lf 8264952087519248678956)) (node (lf 647199) (lf 105015911309471) (lf 3309863) (lf 981902374027870294)) (node (lf 1269787) (lf 6376005711) (lf 3506557) (lf 7305766419586253045782)) (node (lf 810742502000967812) (lf 120410684874907) (lf 123157516910646) (lf 810742502000967812))) (node (node (lf 4630585349) (lf 3959873587) (lf 958565) (lf 8043618184630142189620)) (node (lf 1187857) (lf 5033730115) (lf 3162439) (lf 5903651732698609958920)) (node (lf 1279039888305586188) (lf 53331750395977) (lf 98960878764039) (lf 7305703376888051138596)) (node (lf 22542605918217) (lf 193520556818464) (lf 15704342600) (lf 22542605918217))) (node (node (lf 581639) (lf 100617327796375) (lf 3187075) (lf 9371864826031473524794)) (node (lf 14027202705) (lf 55531042021381) (lf 3359067) (lf 5534689831825006821388)) (node (lf 10671579287) (lf 14698586323) (lf 12214255656) (lf 10671579287)) (node (lf 1417261) (lf 1958087) (lf 139653010145376) (lf 1417261))) (node (node (lf 352267) (lf 12819325083) (lf 3293455) (lf 981902372551442504)) (node (lf 117110136283283) (lf 99740291233317385855918090) (lf 3285391) (lf 7305604284502109274124)) (node (lf 2885984291) (lf 117112082825364) (lf 11543642156) (lf 2885984291)) (node (lf 4228243499) (lf 1071985919098699946) (lf 981883680853491752) (lf 4228243499)))) (node (node (node (lf 1335429) (lf 3288702993) (lf 62129722499121) (lf 918828887084433452)) (node (lf 1187975) (lf 860289795624386718) (lf 3457325) (lf 1144037459110953056)) (node (lf 85232590957989897410068490) (lf 7449731147) (lf 9060286475) (lf 6272631660065350516762)) (node (lf 98967590576260) (lf 120410617757850) (lf 12482838586) (lf 98967590576260))) (node (node (lf 9463472261) (lf 12282388643) (lf 1040507) (lf 98962757976116)) (node (lf 5435957257) (lf 14161584323) (lf 3342663) (lf 7305631303900850290696)) (node (lf 2214846491) (lf 62128917192721) (lf 128652189450312) (lf 7305703377987562766374)) (node (lf 3288670245) (lf 1859683) (lf 123158993305676) (lf 3288670245))) (node (node (lf 1630343) (lf 100617260679318) (lf 3482023) (lf 1144016568390025274)) (node (lf 1812111379) (lf 98530627489893313900199942) (lf 3408225) (lf 6124985642184786214924)) (node (lf 53328528777233) (lf 14430134467) (lf 14362001448) (lf 53328528777233)) (node (lf 11068532859376786292748) (lf 15235342503) (lf 810733699665920028) (lf 11068532859376786292748))) (node (node (lf 1400971) (lf 1532085) (lf 3277079) (lf 119853479051336)) (node (lf 954862087049461892) (lf 8634004080183119200394) (lf 3441009) (lf 7453223273088327909388)) (node (lf 12013838499) (lf 14430134423) (lf 12080185396) (lf 12013838499)) (node (lf 7449600047) (lf 7315742765) (lf 1053944574500093992) (lf 7449600047))))) (node (node (node (node (lf 286725) (lf 11745452199) (lf 7315693613) (lf 7516782632)) (node (lf 81000834017446539126980612) (lf 1417373) (lf 3440925) (lf 7517012040)) (node (lf 84023517546408279781031942) (lf 114362968260804) (lf 3187075) (lf 7010483405318030360596)) (node (lf 12013887651) (lf 1843415) (lf 12080414772) (lf 12013887651))) (node (node (lf 1597579) (lf 11879694508) (lf 1007699) (lf 94565516771372)) (node (lf 1433739) (lf 9371806279240076607646) (lf 3277113) (lf 5460866824533992112136)) (node (lf 1286173) (lf 14027448519) (lf 12214919222) (lf 7305793446681575456800)) (node (lf 10846928735012546469894) (lf 69825364451415) (lf 139650460008506) (lf 10846928735012546469894))) (node (node (lf 11074117765) (lf 1499191) (lf 2089087) (lf 100063074910262)) (node (lf 10805715085) (lf 14161633475) (lf 3178833) (lf 6494001586253917896712)) (node (lf 6375596059) (lf 123159329751184) (lf 100066027552796) (lf 7453367408067613327408)) (node (lf 58827831877675) (lf 13134604257418382426180) (lf 14227898452) (lf 58827831877675))) (node (node (lf 9740205152083120300038) (lf 171527438237736) (lf 3326217) (lf 112156897542216)) (node (lf 10403111059) (lf 963883583311200390) (lf 3457381) (lf 7305577262904345001996)) (node (lf 88521290514576) (lf 46734814781461) (lf 917544) (lf 88521290514576)) (node (lf 11879686309) (lf 109412288176133265261609034) (lf 1144000075715608604) (lf 11879686309)))) (node (node (node (lf 548875) (lf 16040583343) (lf 13503521126143666798638) (lf 981902372551442472)) (node (lf 253963) (lf 4228341791) (lf 3211559) (lf 112157703045196)) (node (lf 963870385950048390) (lf 1695823) (lf 3416479) (lf 7010555464011580047382)) (node (lf 55528357437477) (lf 52232909840411) (lf 12214403126) (lf 55528357437477))) (node (node (lf 7158066364012550996100) (lf 11879678096) (lf 1859795) (lf 94565517000748)) (node (lf 1695903) (lf 401441) (lf 3408193) (lf 5903624711100845686792)) (node (lf 18143888187405) (lf 16040714439) (lf 9328951336) (lf 6494001601647080685604)) (node (lf 819750800901554310) (lf 1843297) (lf 14630469704) (lf 819750800901554310))) (node (node (lf 73735) (lf 34638307581975) (lf 17114710206) (lf 102261292859450)) (node (lf 14026940553) (lf 55530505183301) (lf 3473749) (lf 7674638242969750470664)) (node (lf 10805829787) (lf 6107603027) (lf 10469900316) (lf 7674737344151785357360)) (node (lf 6862972516324592599178) (lf 1958115) (lf 15033204832) (lf 6862972516324592599178))) (node (node (lf 9664798854) (lf 11585104751532957909018) (lf 3211535) (lf 1008922871206674504)) (node (lf 14161240211) (lf 44535120437257) (lf 3441003) (lf 8781316788803793485836)) (node (lf 123156108116112) (lf 1531287650685190164) (lf 116559775957036) (lf 123156108116112)) (node (lf 3288719399) (lf 130857656139978) (lf 94564711235624) (lf 3288719399)))) (node (node (node (lf 77978150488493595035746308) (lf 7583703087) (lf 140203773485263) (lf 837764093523214380)) (node (lf 647215) (lf 140200551866551) (lf 3326247) (lf 1008923970986836054)) (node (lf 50031738724379) (lf 7449747535) (lf 3539325) (lf 6051252716781923729434)) (node (lf 98967590576290) (lf 14698561738) (lf 12214632502) (lf 98967590576290))) (node (node (lf 2483134469) (lf 3959840803) (lf 958549) (lf 954862082686779444)) (node (lf 2214731789) (lf 5033746499) (lf 3227975) (lf 6051252706886319079432)) (node (lf 10805813403) (lf 62127843418185) (lf 98965375451188) (lf 7453277329477995986980)) (node (lf 3288670247) (lf 193520556703776) (lf 917576) (lf 3288670247))) (node (node (lf 1122439) (lf 105015642742935) (lf 3252619) (lf 9371900854828492554298)) (node (lf 7674638256168252833928) (lf 112163408068740) (lf 3162463) (lf 5682263784414951669772)) (node (lf 12819095707) (lf 14295916739) (lf 12482723880) (lf 12819095707)) (node (lf 26941055131685) (lf 1958055) (lf 917604) (lf 26941055131685))) (node (node (lf 614411) (lf 105015911276699) (lf 3326223) (lf 1008923970718318664)) (node (lf 117110136283269) (lf 99740291233317385788735498) (lf 3309935) (lf 6051252709085342334988)) (node (lf 2886000675) (lf 1761367) (lf 139649520484396) (lf 2886000675)) (node (lf 7449468971) (lf 7584194667) (lf 1008905279020367912) (lf 7449468971)))) (node (node (node (lf 1597573) (lf 7583703085) (lf 1657386792662171728) (lf 954857684640268332)) (node (lf 1302673) (lf 1144019321196298414) (lf 3522861) (lf 128650377511012)) (node (lf 120407194837147) (lf 6375989319) (lf 1105960) (lf 6493992588950267789338)) (node (lf 1368103) (lf 53332690034775) (lf 116560715481146) (lf 1368103))) (node (node (lf 10000343173) (lf 12282388627) (lf 1007723) (lf 98963563282484)) (node (lf 3288604689) (lf 15235326147) (lf 3195211) (lf 7674566185375712411656)) (node (lf 2214846487) (lf 101553901283135817486237712) (lf 7516782599) (lf 7674638259462424887334)) (node (lf 26940786647049) (lf 7181475939) (lf 13691125836) (lf 26940786647049))) (node (node (lf 40134926016521) (lf 104465886920854) (lf 3178761) (lf 954875276826345544)) (node (lf 1812127763) (lf 12027628456416746422278) (lf 3490145) (lf 6272559594774731063308)) (node (lf 6509830173) (lf 14430134419) (lf 14630469672) (lf 6509830173)) (node (lf 11068532859376786243596) (lf 16040648871) (lf 963856087936204828) (lf 11068532859376786243596))) (node (node (lf 1663115) (lf 1532077) (lf 3293463) (lf 1053962166686400584)) (node (lf 954862087519248516) (lf 8634058124478159274122) (lf 3457393) (lf 6051225691885624573972)) (node (lf 15235063971) (lf 14430036119) (lf 116560312827956) (lf 15235063971)) (node (lf 11879702699) (lf 7584194661) (lf 1144016568389681192) (lf 11879702699))))) (node (node (node (node (lf 548869) (lf 12819226795) (lf 7315497005) (lf 954875276826345512)) (node (lf 6346382602072256233604) (lf 1564735) (lf 3522845) (lf 139646433263688)) (node (lf 100615985488019) (lf 114362968260748) (lf 3219847) (lf 7231844334202947633172)) (node (lf 15235113123) (lf 1843413) (lf 12080513076) (lf 15235113123))) (node (node (lf 1335443) (lf 97318457409680) (lf 811091) (lf 1008900881242652716)) (node (lf 1302663) (lf 516145) (lf 3359035) (lf 5682227753418909384712)) (node (lf 18143888236565) (lf 16040730831) (lf 14228217940) (lf 7674728328156437577760)) (node (lf 10846928735012479320070) (lf 105785658228184424664121374) (lf 13690830920) (lf 10846928735012479320070))) (node (node (lf 11074183301) (lf 4228309031) (lf 69826438225983) (lf 954865381221662778)) (node (lf 14026940557) (lf 15235375299) (lf 3342673) (lf 7010555456314998652936)) (node (lf 4228112407) (lf 123159329734800) (lf 10469572636) (lf 7674728336952530599984)) (node (lf 90067113590792198824411146) (lf 13134604257418382426148) (lf 128657088397396) (lf 90067113590792198824411146))) (node (node (lf 79174032212100) (lf 1531963) (lf 3178765) (lf 1053954470104891464)) (node (lf 12013723795) (lf 44535120453701) (lf 3506533) (lf 7453151215494289850380)) (node (lf 1008894837821505680) (lf 1531287650685304900) (lf 17046683688) (lf 1008894837821505680)) (node (lf 792728653582860428) (lf 109412288176133265261609002) (lf 94562832187432) (lf 792728653582860428)))) (node (node (node (lf 286739) (lf 8781505959783715651750) (lf 13503584177088541343790) (lf 1144034160575987752)) (node (lf 385035) (lf 8523341883) (lf 3227943) (lf 1053954470507790412)) (node (lf 963870386419851398) (lf 5436465227) (lf 3441021) (lf 7231916392896497319958)) (node (lf 55528894308389) (lf 12765696389844703002650) (lf 116560447045686) (lf 55528894308389))) (node (node (lf 1089541) (lf 1466419) (lf 1728691) (lf 1053936878321745964)) (node (lf 1695919) (lf 175926021586976) (lf 3522881) (lf 6493929528659879837704)) (node (lf 1279039888305635348) (lf 1712209) (lf 128652189450280) (lf 7453250307880231714852)) (node (lf 26940786663461) (lf 53332689952801) (lf 15033172040) (lf 26940786663461))) (node (node (lf 188423) (lf 105015642841255) (lf 2089150) (lf 1053944574500208698)) (node (lf 11879587985) (lf 55531042054213) (lf 3490133) (lf 792708307516522504)) (node (lf 10805829783) (lf 6107619411) (lf 11543085096) (lf 10805829783)) (node (lf 8633859947400709554314) (lf 1859783) (lf 128657893703776) (lf 8633859947400709554314))) (node (node (lf 106507) (lf 11585104751532957843482) (lf 3244303) (lf 116554944118856)) (node (lf 1220629) (lf 1663051) (lf 3457387) (lf 6051225687487578062860)) (node (lf 1335331) (lf 14295916693) (lf 123156845821996) (lf 1335331)) (node (lf 7449485359) (lf 130857656139946) (lf 94565516541992) (lf 7449485359)))) (node (node (node (lf 1138821) (lf 3288703017) (lf 17114718415) (lf 8043618180232095678508)) (node (lf 81605370723245044590002182) (lf 140200551833775) (lf 3195179) (lf 1008926170010091610)) (node (lf 50031738740763) (lf 5302214727) (lf 3359103) (lf 7231844337501482516506)) (node (lf 94569074278532) (lf 14698561690) (lf 12214730806) (lf 94569074278532))) (node (node (lf 4630618117) (lf 3959840787) (lf 958517) (lf 963869282075738164)) (node (lf 2214731785) (lf 13356277955) (lf 3260743) (lf 6125039683181291503624)) (node (lf 720662262378037388) (lf 62128917192781) (lf 117653516124167) (lf 792723700679311396)) (node (lf 26940786663433) (lf 15101206689) (lf 17046683720) (lf 26940786663433))) (node (node (lf 1237127) (lf 104465887019174) (lf 3260675) (lf 8634058113476532584506)) (node (lf 1204243) (lf 116561454579844) (lf 3277151) (lf 5903624713299868942348)) (node (lf 12819095703) (lf 14295916691) (lf 589864) (lf 12819095703)) (node (lf 26941055131661) (lf 1630375) (lf 17046683760) (lf 26941055131661))) (node (node (lf 1155211) (lf 105015911211163) (lf 3162391) (lf 117654455763016)) (node (lf 954848892909928580) (lf 129207314784459) (lf 3342703) (lf 7231844329804901122060)) (node (lf 11208532131) (lf 52232641372183) (lf 100067638165556) (lf 11208532131)) (node (lf 4228243495) (lf 7315742821) (lf 100060390408232) (lf 4228243495)))) (node (node (node (lf 1204359) (lf 7583703081) (lf 1657386792662171696) (lf 963864884029227052)) (node (lf 1433745) (lf 1144019321196298398) (lf 3309873) (lf 666609718516678668)) (node (lf 6862900449933387776138) (lf 7449731143) (lf 327691) (lf 7305703371390492999706)) (node (lf 88858040197222780681601030) (lf 69825498701915) (lf 119859250413626) (lf 88858040197222780681601030))) (node (node (lf 11074084997) (lf 11363716796102272647188) (lf 1007707) (lf 1008905279289163828)) (node (lf 5436088337) (lf 13624729795) (lf 3260747) (lf 6125057697579801018376)) (node (lf 6375612447) (lf 101553901350691461298454544) (lf 7516782603) (lf 7305766433879904206896)) (node (lf 2751766537) (lf 1925347) (lf 117661971955796) (lf 2751766537))) (node (node (lf 9740061023700435124228) (lf 450613) (lf 3227913) (lf 963882476215304264)) (node (lf 10134659219) (lf 12027664488512367419398) (lf 3514795) (lf 6493920523659648335884)) (node (lf 10625756950164884652048) (lf 14698569923) (lf 15033172008) (lf 10625756950164884652048)) (node (lf 97318390292645) (lf 130857051930790) (lf 1008892084880998428) (lf 97318390292645))) (node (node (lf 1155085) (lf 1532061) (lf 3326231) (lf 123152013983816)) (node (lf 10256632915856606773254) (lf 1679437) (lf 3482023) (lf 7231817312605183361044)) (node (lf 11476983971) (lf 118211661586583) (lf 117659824472116) (lf 11476983971)) (node (lf 11879702695) (lf 7584194637) (lf 112155286896680) (lf 11879702695))))))
set_option maxRecDepth 524288 in
private def p14132 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb24182413182ba04c21c8c34d07211f1602884b90f3a1de425a800b03411c360a581490e191ebe16e87af00c51db6027837706321db408243ed877e0fb23e1c03305d20b743e0c7af00c11ece07287b28f7f054c072811e8f7b092407f47bb81961ee602087628f6b051c12680fe8587047c09080ed07290b0616182c108611eb625d82da8f530a0c07b477b82e21dfc3bd819e8f47034c11547a180ae055c0584415882a112a3cfc24b01fd1296142822284cb1294132447180ae11c23cdc38b02351e5e1ba810a8f2b055c02b87b48f0b0aec16b45158a2a09aa244c2b705c90946128843082bf12240af451984961e0a28ac4a70a11144e235847508ba12ec289417b82f6065a289c063000e0b6a286c37702090cf6235833c8a170a6c106844a857b12bc22142bb857a0aec218450580be1df43c143b18a2213741d840858f360b72037c06f0109066e028819a89170144245444988761122229c05308a5140e09e8784838f01cc0e344ff80ea1e5227bc0750f5913d619087a889e707dc3d1431986321e5a22cc05b08b1138e09e879e886f0c443d04063809a018a02fc04d00bd0186026806080cb013403243e7887a0f9a1f2c43d07c90f2621983c8833f01440cf41c980e6072208cc0710231046e038811a85bb014c16e42db80a60b6a170c05305c10b7e02982de834701440d141a780a2069a0d0c0510341069602881a4820b013c0824101809e0402081c04f020503fe02780fe85e701d4179408380de020a11fc437047d0db621a836c86d710d41b54369886a0da20e5c07303950bd603a82f484d711041354391887e0e421c7c43f071d09be220826e84db11041364367886a0d9a1e5c43307950f1621983c4878f10cc1e344df8a06138a258c50d0a1511ae282846a895f12c425744a38962128a24ec4b10939121e258848689bb137c26e44cf89be133a261c4df098513be27f84ee89cb13fc27244eb8a3213aa255c4ab09ed131e25584c689b3136427a44d789e6135a252c4f30949110e28a84428a23144c221450b8a16110a284c5090885143e288844288af143c221401588ae00523bbc0510eed1e0e06e804f0f05132602c84c88ee701ec3b941e380f6078a3aec05b0eb90be603e82f8835b01640d642fb80fa0bea0e8c07b03a1073603d81cc839f01ec0e7475980f61d62084c0570211043e02b810e8223015c088406d80aa01b2043c077010d043602b810c8217015c085411f80f2047a172c05b05c91d9615f87648f6f03343c944d5808213523dac20d0f0d126e27f849a8f67015c0a781088f6306dc05c84628983092c23140698956130201fc03f00d111c60a780b0812f11c404b445981a60c94058408588b202123d7c4b308b91eb615a87948917122c04b477783e21dda283c0d30f5512f628384bc8f5701ec0fe80b08f53111c1d5478d812e1e3408042fd80fa0bf23d3c05903fe02c23d1c14300e21e8a3d2c24d08c51e8e06e824d0eb51316187804d056a13123d0c04d098b0bac16e446f88de025a19ec4c5067911be237845f00c511d623a80968f3f0134080479587c60bd222ac04d08a911ae23580968337066c0d0477f809a06cc018805e89270274055822a88c7013423184d90926067c00780050efd118e026846308fa1e52245c48b03491e660e98222897712ac25d445988b2025a236c46d012d1e2e04e8222838f09a40e3445b80b2116a264c1ff0359116e0ff845a88e711cc04b40c38a1a132201dc03b01861d8a3c3c327016100f601e806a8a0300fc035448f8a02123a244c48908bf140422f475b809e025c3c68104894f1464253451781a20edc0b544498892110c3ad8516892f141c24b448b8f16123a233c0510f311166235850508cd114e245849308a6116422e84b90f0d12d6237809688ab025c235846f08a6115422e84b50f0f1e1c031479d8a0212d23cdc49309b212e23ccc17503411e5e15a837705c111e602780b90382025c235846f08a6115422e84790f2b017c00180fe8f2700fc3b1479180fa0c8c05847898f12025a3c7c50108f11e3623c878b8a0211ba3c4c4710ed603fa24fc459093d1e1e00382dc88ef141423b4785809e00c405b877580be025c3ba845c890713cc241477b8ef6122a3c1c14101fd1e06282848a8903141c24044b38a0a12ca090c079024111ee23d84f309211dfe07f805f0efb11dc3bdc50508b91de622c84928337124c04b845908e506560ca801b03351dde0ba819e8eeb141423544fd80b2082c22dc17703590a7e20f829d88b613f2091c0790245060e14f80ab053906060c081830861128628684a08997140c26544d38a32134a3b9c20703990d1e17b830486830d0405083468ee310d41a5836683c705e40f181cc80d701540354761857e1d823b7c07d06520afc17e4167814202b40b3476d896e1dae279847a8ed30f3c218476787fa10cc1e5817d8886138c281850e82f705ec0be84308ecb016c19482e489ab03243b1416d8a0a13520b4c16d013a05a2034c055019601a23b1c05500d11d8603e832905f11d7e03e82b90ebd019e02a80cd00cd1d7e181832305f11d7619282e48eb71464284475982fe0732270c50d09c107660ec87578886126c27f85108eab10bc0a9815504b11d4e21f82f107210d561aa835700591d46200821d08411d3e10e840103b1) (q (ReplayFast.packedGroup 6 0x1342374193832609ec3b94861862e0ad416d450d8292143242fc0b900c5217618f81710109216e118826c86db03c41b647b184961ec21f2c3f707c91f9e1fb87e68cb310ec32c435580560d523c4c04f0f11057e05b815e810b02143fd473585da00cc03044e38922118402f84b7800a0682068c4b705d61dac271801100060342353c0710d4d181e21986068e5f0fbc3ac83de8df70a3c2c5435786a60d5c0914659887e110432c41d78df61cd40eb872e857301f415c4673869619ca111c0af044521660a9810a8f1702ac3c542238142088a15cc2b9005907261f181c8858b0b1417c485784b6095c0ab810a90ab10241f7474d86ee1a9a3a3c6cd0e8e0ba43a6411d823a0e5a429c25b01d210c2428c09f013a0a8241ac4351069213e1bd843090971b2c1bb86ae8e4f014439345a585121692071c84d0aa1038607080e3086120ae0a882a08fa705ac09b46f984c6157a1f2c3bd07c91a4e1a6834b0d2518361a5860c89f70b3c27d438f871e1422330c2d1059e1982315c43d0c55198e21883c187821be2316c02b032d075620581d486b70d6c3e941d5880a10cc2588509105613e4275841f03aa212a1fdc2d1059e198a1fac33704e5021e04383f507f60fdc316484d84be098c2a9484b877a0f9a0bec43d02f9212624e84e8908f06342a844db8656136c17e4845886620aa421c81d079511261548448853f087414f438f89a60e3a420c287089d20fe10e841e904708743e747538656112a34ec3390ea11a4641183088c5f097c2c9462b8a12134c3a94087810e10041fe862a810f1a74202862e8087010c043439f873e1a420bec17d0fcd17ae0c8818f0bd520f6214823e87870f0c21842a3815e0a8a34ac3a50d2914d616480ef06e5011e1a9804b008e0dca273c53509cd20ee16882cf0ccd20e616783668c1710d4305413182ba04c40eb82ae89df10cc27747f18812112a277c4ef0895136e16287f089870b4426d43018a22130c1804837852a113a41ac7c906d920ce07887ca90630d2c3e5482f85a21dc2416c3a1076513be20484ee905710f41de83f7105305f41e344ef887a0ef41fb84ee904f0c8c1a2482582ba1732411c2fd06460c2a151c0ad05451a461d0869090430554150481f865e10721b5c36b103b133c27347f38fe60bf240dc1f70981206602582d6857b0af41574817859e1dc240ac2e507bd030e078815d01861f42409c15d04e520460ae812e901f0ce421d87ce901b05fc10281d0896f02ec25b44c1837213023e0c0510f811db60a4876c8f6307b43d847f7828a1fda405c0d3044d1ef60a387bc838f07cc0e344ff863613fa27bc31709ed13d60a584f48633014c18c47a580961e923f7c14f0215078e10381e28eb308143ac47af87fa0f12347c77d00c1114e3d784528d1b05c40d8819e8d1705d43f744038d1a100c1ff83fd0d15100e346869d08061a3a346c3f507f20fdc34648098c7619bc07885e0900b0b4416785fe89f70ff41e584fb083d1f6e0b881f7033d1e960ef8179032d1dee1a983968df30f0c01646bd819201b235dc0b700bd129622582a082cb033c25281648d73032c03644db88060f121dac34d06cd030e06184db076913760b886f884e713741da41e384e2078a116c245045904060a48377020104d6053801f026a09cc08f42298d721af417386ba815302a404d81e104511c9e05c81b703da11ac3c6845d0006017a392c1750335119e0f884668e3306cc3bd4035806a01ba37cc1af0ffd1bce39282eb0e4d057e0af877e8d670ef41fb83c68d5b07dc3d246ab8d561c6409586f88d5704b409386f28d5311dc07f46a782821f6a292c5250d5a1a9409486aa8a4b1494354812b0d65149609681270d4d148e0c884050795147628e8523100a149228ec2610a391ebe00980050f5d1f8e20287e28f870ac43e14807834e11ec082480580b2015c11c825a8a47148c131851c90070664400c281032d12de23084b705d60b6c00380608fff07b40cd445388a606820e7c1d104fa073a3fec1710ff707e40d04041808201aa3fcc18103591fde1c6811a8feb050406e81048fe70d6c3f8c2c708611fbe0f881a68fdb051c08244ef8a1e13bc1f247eb822609b23f4c35108611f9e1de83c486cb109c1b283c88fcb13e421044fb89be13ea3f1c18d07950ece26e83b28a6b133c1b3452d8e0604a436c452b8a56062c0c8852c8a5714ac0c685348e3b01f403c839886d30d341b4439b80fa01e41cd471b80ee01ec03c86ef0e36075c38e439b86a60e6a3f0c3cd08611f7e287829d083912a627784a8853f0a7c28747dd8a1e13941e241878882061a305c7c906cd181e27084b108460f1a300c77d01fd14563058607059a18020c3c3fb038a14520c2c185030e10c20f5c07303d611ca3edc0dd0f191f060fb814b096911a60aa8277023d07360fe81df02f207321aac0290fa60d5407b40d18f820b6a062c0d1018a1ba21ecc3d90895020e24184690105137626e85108fb301ec10380b08faf0fbc3b740d981b2037436a478d809e1e323eac04b00591f4e1e084308537006c3b1422d82aa09dc103829a844b08b404f82248fa30d2c1b440fd86b20e5a07cc0fd003203e2276c4df09d91f3e287829d08411f3611c82428f970da43e4c4cf0a211f1e17b839482c7081c15041618772058c0b080b0860b) (ReplayFast.packedGroup 6 0x29c37480b90dae0c4405f80d101b30cfc35240b9814e1ba418880110db61af40a681510d4a1b5437586e101760ddc27940ab910e1a92053c0a70d4a1af436b80110db602ac36f81ed017a02e2055c0ab0f4502e600886db0dd60a4c06c807100121b540a981550da61b8405c824d08f60402149c31d05261b92080c0110db6029c35287b705c5036605386a50f6e1b6400886db00a204e404b84730ed61de408080d90da5040600886db02ae1b84123868c81b3029c35287b70db2004436d8051027202e406c8155110a1b8205cc0110db604e43cf40a780221b6c05386e102ae055436986d501721dac28c40b9814e1b84375815502a21b5c05b80b90dca0a4c36a807100221b6c028813908c21dfc36c8101012d0a4e190825387a61bb2080c0110db602ac0f881ed04a502e605386e102aa1b5403881510dae02dc37581570da6036400886db027202ac18e837702021c9c3a6876b0dbe07c423086dd0efe089c36c40a7814e1b4c0a786b8814f004436d824d03ee04e405c80a70dae02dc26040b980221b6c23e87790372004436d824d027202ac35687db0eee02e436c82538dba1b7c113c1df101505be0e882fd04ce1e6a083c0ad013a0d12081c0bd0172037636b86bd0d49029e0a7814d0f061b4a008c011029e1b5c0ab87008023017436986a5014e004436940a78dae054437086eb029a1b541ea86ed064207ec06e80b90925004644886a5016e004409c887d0536029c000800300621e2436c81ef03ea1c0436f82930db9029e008829b016e04e4053805f00121802053c04d002204e405b829b0a0a1dd436a81fb02aa1b82008c01100bb027403640118d4a013409c809d01560f541eb86ed0dca0c7c00886d302ae054c0a786e10daa1bac36b81fb088e01c405b87c308da11cc371849709b2103c02e81ad10ce05bc36e81c703a6086411386de80bb029c05181a9037e094c08382bb0db100461ea86ed07ae1b9418f86a500ba0044375405d8d4a02ac0d681771115004637283770dda04e4122810308fe12ec28182e100ba0034008878903de07d436f878b0db9124e24986de8a070ddc16f447788ba11dc3de429b848a027405581ad10ce05dc36e86d900e607d444c850305361a9244cc2490dc11e0e3c186d485570aac370489783be089a06ec0dd00e204e412487888527116c14981cc8a07054436b85030dd522563dc86d2912707d4448c3d50dd9223e36b888d84aa1c02445c1bf0db111c60678470911309541fc48878d7a1bea19fc6bd067e1b5a442c24902e206c40fb819f0922123c3b584b5001203fa441c2490da5201e101822a85c71a3436c420587ae1b6a0f5c2ab0dad03063768419062a03040f480af06ea0b8c369804f028e069c36d82050dba07ac26c840f088e1baa0d3c147009e093437a84b50eb6003e247800f034d1bd6004800b100d0b8e17186f48fff01cc0ba84dd0ffe1b640db88818f261a923fac1a708f61fd243fc6ed10fb0c8437541b38ec61a920d0c6d304aa1b820b9c17303e206cc0d047d581a61ba43d9c3130dd51c0e08486d282230dd41bb811081970f840e8405580aa032c058470185521b820f9c07303e612d2283c1ed03e21b7c28386dc8d730aa436b42bb85761f5219fc6b90e010b761d186d705ce1c0a0d7c1af02e207b4060832b0dd61b9c37d80750622014c1d182dd09721e743bc84b5033e05240a282450da61ecc36a430186020cfa088c1110da521ee38086d690930c74375480382921baa3ddc6b90dbd0b7615a831705b91ee61bb86ea8f6302ec03144d582ee200a1d1c2eb05ce1a9426a86e286030bac18f843705be0c041d186ea8f1707843c5472585661ee437146bb80e61c920cdc46b0336117400286ba8e2b092c24546a1835e06dc36c86a50d3f03243db86e8819312ac352879301921bea255c0c103f206dc175871683c707b40cd84dd02ea1b640f186dc881b1ec436943f9854e1b82180c00d03de1064060831100a611d419e84ab081a0ad4158869f0d420fe4180406780ce1a92381c6e30f761c0615686de8dfb00fc0d886d88df70ab436b46f586fa0b92355c271050a1dca31fc43d0c7d0de61bc84308b4b169432bc6fb0b3118fe21f84410cad140e19085028c57157c0ae8540823f03ac08f461384be1632119c3f90c55061e1198289030d184608582588a5b14b437e412b8dea1c5409587028beb1aac38045eb8bea18fc0c68612831717ac313818b0c2105f61fb817c8ff30efc1f746b3877e104c1f744db8abe136c2e6c2630b0516861ef87f9049e10c226dc55f0ba2173426d84130b41136e26d855f0ba217341f685a18b9e09ec14085a10ade06340e286b310921d3a26dc4db0b2609842af47f984161fe226dc2390896104c1ea83cd09b6095c429825b08620d6414c810a8fd3095c12d815710a61fa408548798302082c12781ac90ef104c225487583ee069238bc31f08a51bde10481d08de31bc409581270ded1bc6378812d0e2d1c06372870902521c0229dc3e30a7521c6018887090e700c403044e3836e138a161c15504ee0b0a438c1bd00bd21be20083fd0c4521b604e80ad068521ae119826c819b033403648698b0615fc1d0858890cf05fc10281ac90cb07fc115485981ca2162431c00d0026066a15cc321082100e602582b8802b0acc01c801488df))) (q (ReplayFast.packedGroup 6 0x1e2403886d501d603b43b440699106004e009815b0dd9004e03480130dbe08040fe81ff0dc21b7436d8097091a091c345409781ca1b5403480130dbe080437081fd0dba09a40ff86db02ea025c057808901ae00a424b84810396046c1f083e307160bf4373401380d2004c36d820b07f1004e034809f0032004c0db81b28027040c37583210025014608184dd0d3e1b62009c09700a2039436a8071011212d43ce84730ef2004405e86e50ff6122c009824505c20dd408740bd81d2039c3b4409781ca022e0b386d480d3039436a81670042007c00880690162025c36b80c502b61bb423886df062a02f4059808b0dc2036436d80e50daa01c40f1409782b61bb443e80e50daa04ec06586e702b61bb405e8021003e004403480b10166036436d805100e2022406b8029004e025c239848309b2058c35d84110dba0f840b7416381ca1b5409d844501b21b6c02880e50daa01c40448021003e004403480b10166025c24180cb0dce02f404586e101d2039c06b802909161aec12286dd054a099c08d838b05fa0fac21840cb82b61bb405e8021003e004403480b10166036436d805101ca1b54038808901ae009c18d8163088a05c437281c70dae04ec04b84730d76120c26c86eb0dba1fdc0658410838f02cc35e80c507461c5c352417180d200a41728163088a056c376831b0042007c0088069016202cc06c86db00a2039436a807101120dd43758145071a025c26b83aa82c7056c376831b017a008400f801100d202c4059808b0dc2036436d80e50daa022406b86eb00a201c40a2848b012e091424182a504ce1fda05ec0e901ce02f43b486e4817b0084008806901b21b6c0ad86ed0d421b7c02a81ce80d3022c37080d90db6014407286d500e2022400c802101420c3405e81c900d21b940e386ed0f2a0cac37486eb0dce051415a84b50f3a05c2034c1c901b21b6c05e81630dba0c34050805101ca1b54038808906520cb437586e70dda05141c6847500d213fc39281cf83721a920e4c0bd02c61b7418680d90db6039436a80890dd6051435d40bd802202e437480bd0d4a02dc28b86d6817b02e437486bd0dae02f403686de838f1a8436f81b90dfa1a920b1c0e50daa058c0b3c1450dd5058e18680a101b21b6c02880e50daa01c40448019012e11cc25a847509061de43ce806902c61bb40b3832906461b94374817100261fec350822b0dbd05c605084370365059e07286d500e2022418680d90db6014404b848301ae009c373816703a2099c3fb86ea82cf1b9c18680710112014423a806907c2059c1c686ea82cf0c34014801905ea0bcc15982ff05aa1b8a0b1c30d01ae009c196832b0dca1bac373838d0fee0ad40b1408b8116056e07480e70fc1050e00f8021002202cc05c80b1064e1ba2045c0e50daa050c04480d7003e008401380110dda05c405980b901621ba419283230dca1bac3738447071a022c27884bf057213dc1f081cf0db9022e05c86e90dd60c8c373838d0116120c26b8119074e04941d6815b02ce1b5a0b8c6ed01ca1b540a1828701b21b6c02880e901ce022400c802708620efc0e786dd04f205d41348171038e074c43e86bb032e1b640c686eb08a2111c32d417180e2022406b8499092e120c236811b063e0c6c1c586e50ede1b9a0b2c3db0861058e17a80cb84ce032a06cc0e901ce0f442184089811205c4376408982ca10241f6816303d2009c0d6816503ea1b741f581ef0dbe07ec37081c90dca058c04a80910112035c122823d04aa10c4369836101b21f0c07f86e30ed61d7c3d284610dd21b64175887283930f5c0b1416582c605c437681f50dba20340fd816483470bac16e86a482e30f540b1c6db03ee07c437086dd04e21b6c00881e903ee1b840f886dd03f21bb401381d10826058a0b2c2710dc1055e0fc86ed00220c9c283415383f20ddc3fa4151862a0c7c18d86e90dca1b9c03e8458829f051c02780b908ba002423581f7029b0f5436d41398552033c36b40dd8172018417583d70dc902fe0a3804f01720004003800301fe11fc3c784bb086e1b941ee86ed062a07ec25a40ad80e602e40dc82470eee123c3e086ea814f07f4113409d836e217a036c0d300d9023e101878680bb01740a5813f0dc21b5c100801102c9017618f81f500e6014c05c847509760bac00884550a060b7c36983750216009c00c81bf0db207940cb403f83ea0722008c6eb007e1a9405386e90172004436d8139013a0c4c3c986d9011e13743dd403f807e029c37480b900ba1b9400886db015a0bb4371848907a60dd41be86eb0dda1b4c14981f9034e1a9c37081550da900fe05386e90f6602fc36b80dd0d4a053437081570da6055436a80110db6092c28c847d055a1de436f803f0db205c40d881a2829b02fc35c408f814e1ba405c805d0dca004436d80ad00ea01c404786e70daa0afc0a981550da61b840d3837505c9037605386e90172004436d80dd00e2000400486d502a6055436986e10d1e1ed206ec05d0dca094c05386e90172017437280110db6014409c80ad03f212d422f873500c21b8c00182b705ca0dd43c6837d0da502fe05386e90172004436d81390d7a053c0a886a50da6206c37040b9817602fc06e405d80221b6c05c86d302ae1b840fb80a70dd2053c36b80bf00ba1a941758311020306e422940b98f72) (q (ReplayFast.packedGroup 6 0x4404284b50a26123c1ba819f049a042c369408586220cfc35282eb007e017436d81ed036e004c00881470da602140cf84950f02117404e800702160dd43d6408580ba091c36d405d80ba082c37082a7007d017602c801100ba1ba43c886e707ae1b94375805d0dd200fc009801100d21bb404281ef056a0c5c03a8103067e1a940268013002212d43ce831905c21b4c4448110810b02a40a4870280bb00fc19f86a507ae1b941ea86ed03de106402e81c102060cfc3528063005e001c01884370db212e40bb849f032e074c110405d88320c4419f86a505d6040c22e84650966131c180403f8dbe0174102833f0d4a06e404286e90dbe017402d833f0d4a004405386d901421b74233848d092e00fc05586e700fa02c410182010dda1b8418a80ac8157029c36c80a10dba1b7c233848d092e00fc04286e900ba016c19f86a500220bbc18780ad0dc2080405883cf07a60fcc37683e30a5d00fe0ba86df00ba02bc194832d0dce1bb43cc803e8143028436f40a7810a1ba436f805d00b60cfc3528011014e11743c081730ffa1b74376832d0f55029e19f86a501721dfa042c6df0022017419283d70db6016c3d586dd02ea01a4376822b044a08040e986e1010a1234248849709ae00fc373876506ea1bb41e787d7071613d43754085867e035c352405d80ba219436d405d81560174372833f0d4a029c37380b70dc60ba4372805d0156029c37380b70dc60ac403486ed0112021205bc3030685029e055805d067e1a9406480b701ce1b5a042c31f010a21740ba86d9014e1b72073c3b70689032603a80ab00d21bb40fc86e5063e0174009801101120d141db86eb0dae04fc2458051048a0442055c0ab01921b72055c1c301561b9c372833f0d4a1ba4175805d0022039c36d83d107aa1e9c1f9853b0dd9039e19f86a5098a12e43bc80d78372119a055c6e50dd20c4419f86a505d602e402e801100fa1e9c36d80c901561b72064c1fd045502ae0f88100814307f444b4089867e073a02ec6e5044602bc19f86a5100e1e8c37686e903c2017436e406385d61ec202ec05d0dd5014e00980110215001637286db000a1b640d786ed095602aa002c1ed00a602e418680a10026004406486ed06561b9c3758075056a068c031847308d612d43bc845d0f3a0b6c0888245000a2202031c013002204fc0a486d70da61af403186a510c212e425d877908ca022400240bd827e1b5a054c14902960682044c245021101a6034832f0112031443d4089864e0d1436f83b70df501b620686a480d30c9c00880d300da0f541e986a50db61b940268343068a06e41db86eb0dae0a4c09f80b70f861b8c18186e700d201d4369819b00ae141a034c011016e130428381f101521b72031c01300221e5a02ac1ff07ae1b9400883d50dda05443e180b90f461ba2027c6ab08d1007e09186d48027018c37288490dd6009c02786db00d2082c00982450359004e02786db00d2082c00986d30292018c37283770112035c286847f0976007c02a4069809e1b6c3708069017a040c36f81ff003d02f637080630dca035c00986d300d2143423f84bb02920ddc04480558eb60034170404f81ce013c36f80630dca015400986d302920ddc04480d7003e1bd43ad405580c61b9400986d301ae07f410086dd0dc2093405e850c809f004c369814900c61b941bb808901ae040c02a86a50d7a1b5c07486ed0f1a009c03980750dba1b9c02783e90ded03a608180130da6052403186e506ee0224072c6a100a1013e02786d504ee0aaa02ac10300261b4c0448149098101463e2886305c1013e07280510dda03b436d80130da6050404480210022080c0a1804f00aa1304352404f80a21bb400986d3028201c403186e5009e0224186832b064e11d437386eb0dd212ec15a837703460b6a072c0130da603b436d824b00c61b9442486df020603a2028c0ed0db6004c369814100e2018c3728089063e041408786df0206014407586a5049a0394370410f820a018c37280ed0db6004c36981fd04021b743708175049a054c375410581da1b6c00986d3020a092c00f410580261b4c07686db049603aa00fc0630dca004c36980d7003e008400880b3017202c437483230dd61db437340ed80c61b9401380ed041604140d68245109203a2082c0630dca004c36980d7003e00840138011016602e408180b10dd21b7c19184c90dd61b9c122876c81db004c01380ed02061b7c264823d04b103b637083d50dda01a4075c0630dca0c7c074c0630dca004c36980710282035c04487b90eb5018e031820481cf004c12586d281cb080410386df0dba036608181b70d75018e00986d30496018a04bc1b90db5023e37087d90db9019e12586da80c7018c37580130da60c340a483250dd202e406b808906521b9c03a878880c7006403186e900ce023c36f802905ca0d741ba80130da6035c3758149020a1dac08180130da6022427186db02ca0f7407586ed0daa0c84353408f80c61ba400f80210022025c069808f10fd018e37580b900520b941ae837500261b4c04480d702920c4c3ad80710dea1b5436d80eb02c900160028062819706dc04e8005800a067a04bc0130da6035c014809703fe08040fe86db0dc21b7417283750fda02f623d868a812f004c369808901ae007c0108011016202cc06786d7027a) (ReplayFast.packedGroup 6 0xbc01886d903be064a006c00501a61ba400486db0006001c369833f0d4a000404a8091016607ec05f86ed00be11740a786a880130cfc352800b0dae000404880050136004c0f6815703ee07c436f86e90dc21b7400486d504ee11a40e681250db2057c1d786ea8013001c369824b000207c436e800503da1b7c001833f0d4a02cc282803300621b8c3d286d880070cfc35280970002000c37081fb1121000e0008095067e1a9400480031115002e0008005019e1b7c0f786ed03da0532000c0570001000e00281770136026419f86a50026093c15d81c10dc6015436f4001800a026c04c833f0d4a004c000800b0db6000c004824f038206fc36f86d9002201543714009800e1b4c00280b3067e1a9427e86d9037a1b7c06980cf07ae1ba436b86e5112a0342001c00f0002002c36d800d000e1b4c00280b3067e1a940268775000600c43c486d9048a0022006c01300e601c436e86d502fe013a005c0890002001c369800b10060032007c00701090036044800501660cfc352804d096a1dd424784b68017001c369800501660cfc352807300e2023436e86d5045a118a000c0070da60014059833f0d4a0134370814700021b7c00586db049a1c6400786d88017000436f800b0dc20cfc352845b0db200c400280070da6034c37481470166013443386dd03e6117c06e400180160cfc3528001037a06dc01c86d902ee1b6a000c00501660cfc35280070da61b840a380010d5a1b6a000c00b067e1a9400080310db200260bb8005013e06b2000c0070da61b840a3833f0d4a013400280b30eea002c37080070da601cc00080090dba003436c8179007211dc00f4039800a027c19f86a5036e06b436d401f800a02cc19f805f0d490036370833f0d4a002400386d3028e0014059824900a1002e370800d0db6002c00f86e3002601cc36e817f00ea1b9c002809b007200fc36c405181fe1df4438403f867e1a940df851e803f002c0048001048a001c3698147000a02cc19f86a5003e1b7c06986e905da1804030401f8016002400386d3028e001400f80c503d5007e12280070da61aa419f86a508ba0704033400b800e1b4c0a3833f0d4a091400584790dbd00460bb82ba801f004425a800f0f11004600280d30dd2001c36980b3067e1a9403980090dba03fc3d2876b0dc6118439a400d800e067412e4007803e1b6c19f86a50372007c36d8011048a00343c087770dba00fc00388750dc1001e0298005000e033c36b8277026e0e14315403f803e1b6c0068781002209143bb86dd02da001400380cf0dae034c374805306ea02cc19f86a5039a1b6438c87db0faa02443708851088a1bac1d783a8803f00440028007019e223a008c01100260422006c00700a6003436d837b030213240028007019e1b5c006888d0db5003622e833f0d4a06e4002800701a61ba402980b3067e1a941be86e505d60192003c053000e0df43724007800e117436f801f0db607b40298375001a1baa003c0130022042436f801f0db6014c1ba82450dd607b419f86a5036e001418e803f027e1b5c06283a300c6032c00387ad092900fe00280b300a1007e36f801100262224084400d863a12cc00280b3067e1a9402682df05c20bac00680c5017a11aa005c139000b004c008800b0dd60524369810b000a1b941be80850017007c3748057000a1b9402d803f00ba1b6c0f6833f0d4a06dc081801100d21b7404586e300660bb4033846f08ba01d400587810dce067c19487d9048e1b82045c0050dca0adc03486dd00f6007c37480050dca016c01f801101161f6405882e50dc20824060408b80ae0014372833f0d4a00fc02e86db036e040c19486e700ea024c0f186e080d3015c01f805d0db607b419f80d90d49019e01982ed0f61007e03480670dce1bb400286e5064a004402d808f01161f6436e83e300ba1b6c0ba8057007e07b419f86a5036e004c233848d092e12f40e5826706860bfc179838b022e007a047c0670dce01d400286e5064a015c02d803f00ba1b6c0f6833f0d4a06dc08180110d76023c049c057007e017436d81ed067e1a940db8103002600442458245049a1c0a045c6e102961baa033c05d00220014372805b0f2200fc10886ed00ce083c37082bf00fa015c36d81ed0206004c3b28375034e1b4c1bf818508a200b401780670dc2015c01f810300ba1b6c0f686eb088e052c19f86a5036e0134298877480cf001437282bf064a015c02d803f00ba1b6c08180110fb21b743ae87ff06fa021202bc2930dd50016009801100ae024c00240578026004402b82450e06015c02e806680af017436d833f0d4a00fc0db81ed034a1e0422e84950976015c08180130022017c00382e106ea042c042c8030da5015e0098011000b015c3cb8849000a1ba401f805d0db607b408180e500db01a43764057807e017436d833f00d9001616c803f00ba1b6c0f6833f0d4a06dc08180110956001417583110dda021436e807b041202c402b86d30116146c04e408b828e029c370408580ba1b6c19f86a5007e06dc25586ed05b2001404286e1041a028405386d30f4201e404540a7841a00440a0813d0daa1b5c03c81350161028602e86db00e60c4419f86a505d600fc0f681b702060276026846b08ba0192042c05d0db605d40398311067e1a94175803f03da06dc081804d0026)))) (q (q (ReplayFast.packedGroup 6 0x44006859b002a0bfc02880b903a60a04038803507fa110c2888487099e013c01f85dd0c6e14dc0ae8813076603c41b6804d00ae0cec198814502660b4c10a806e807f014400a800d0b36007c00881d300e20bfc140803507fa013c05c8511099e1f4401f85db02ba013410f85f0809f02e406786750bbe03c4418403580a202e429c867f0bc218ec404867702ba08c4061834b0fa20cec19887cb09a2106c257848709460abc099823f05160a3401a403f81e2034a008c01105060352008c051002a166c006801f007e0a14437838b00ce025433a861f043a01340ac82850c3e087417f80b90a12110c28784a7093a128c272829f0812113414382830c6e064442d852303ba013c06d8010812b0d6422580bd089e0f4c1e680aa80cf0a14437834b0172182c3f88051017221bc25884f9053e107c10f809a807f0a1443780b90c46087441185090886144419784a709d6127426780670cee00fc34181c5016d019e14286230ee20b241a3830b0d0601fc0e281da803f16d42d8838500a2007c2d583fd00ce0a041a580b90a8e20cc2bd406787fa030200fc0150b6201441fe80b9003d004e1de81c50025007e38e84b109f20312006c5b50b620ff42cd801500a202e4225840900ce12c427c801f0cba0034336401f8b62112c204805107fa02e414f801f01520ff405c845709be0b44065860a803f02e41fe845709961dc425884f9003d019e225840907fa02e41c280d10cba025425384b109f2035c11886350502019c30e40d7889e0a1c1368113072e0e641af875310ee0bea068c44f050e0ff405c8509094e035c30582d101a2197a06bc34908561fac1cb40d18172115c265882f0b4d033e31082810c71032e21384c2804f08e40134053877e1cba00ac5a900a6014406580d1002a033c06ac63d04c61812067c86f018303042b540158b5a16d402880d1050a16c405c83fd002a035408a8509094e033a06ac25f0bb500562d8805101a604541fe80b90a1e1424272829d09a6129c1c8844b089e01d42048287083e216c1368533085208dc11a821f078e0f14132801481a70a142a340d1850216b406880d30c4a101406b8645030e035206bc34d0172016c07787cd0312211406ac8770d11034e1fe80b90a1e142427284d3094e034c08a839105de112c2278409050e1f7c136832f08520c141e240d381720ff414180bf0bb1034605c86850c4621bc05f40cf908221aa065c64d0ca2032c31882630bf1032e1fe80b9050202fc30a40c9893613941fe874f078e070c1dd83ee8153197c040861a80a7014c20180a90cce1994334805102fa02e4287829d0896102400fc41f043e007a054c05300a202a4064866b0cc205f433e40c98152032417884ee819302a402984030ce220ec1a680b90c1502a602984030152014433786830cf60d3434280b9012a08cc25384eb022a03242f040a98c9e1934323864b05a20bc43f880a8819302dc0e282850c45031628e844b0062113c204820d103e0582029c0c500a6105416240c580a61d843a982f9058e10c420983df10f21132060c0b9017f12c427c87f100cd02e621d80b90b6d001617b800505860e6205cc44f01720a542c6825f017209ec2bd40bd823a006205cc4410b3502de227844b050e1024135842907cd02d61748728816720743d740af885e0dca056c1b50d8102ae128838081531f9c27683e4814f062c2f540a18a5a04ac09681270ddd002e051800a813f178c0ae8680813b055413a811e813717b42f482cf0bcd025e34a869a812b0ffc2844091887e110431940818102024404b8115012a0e1404e86f91022121426583690706026a04ec383012a0244078809b84c6156204bc09504fa098c2aa4095810202441c282810112021421f806d086615ec04785828103020414080938b02098c2ae409185020a14045c08b0a85023e19c8812811b0a24435408b84c6150201dc03b008203341854089810a0ff403640858aca098c2c3408181020d64142827d01fa1efc1c0808507ae0972042c081050a09f407e87bf00e220840aa820b023e096a038c35901fa01c43df83d90701020613e808104fa000c1c28089010a0a14317815d04be1512044c08504fa060c1c182850502097c07c85450b1e0e1407881690e09021614085770502020e1308550810303f42278155003101ce2e8815d0a9901c61ac80fd089e10c40aa811e80db1584131858480d31efc07e4067880220fa032c02506a9018e11e885280c310ec0ea405f84760f0a02ec3390fe21f7a006c3ff0019016e21a87ca80b304541c7404786a6011c0bd405781e204ba02ac0810eae0772029c41307d9014621984350cdd013e118823e809b10d42208841057900fe1ac87c6807310140c884e1094220f41e34037873a0ec2018c4170895007e00f80310c1100ce130858c804f0b04172401b8036009c07b40318a2a007c1658602805f01243c2401f900a145200cc50b089d004e1f384a904d5004601b80b50252020c08c400f804e00640cb400d866e1072005c27b0541002613d8850800f0164008400585ee0fc2001c65705221692000c003048a002436d80011126219c36e4003867e002c000800500061b7c06a81ef00d9000e00486db0002000c44986dc8007003437080090db6000c00386d3067e1a9400280b3002605fc02786d50a0a) (q (ReplayFast.packedGroup 6 0x24c2ac843f005b02c42ab4009805a002404083888073182c213804c805b00b41408008805b002401c800d005a09f42198089010a018c131811d0af1018e02e84410aa900e601c80438ace098c2c44039805a02240218383011200b42198263023215fa01bc27b00d1002600480370072018c06d85af0ba2170c2b7821f059e13ec1e584e9093a1d3c0e180af0812102c3fc85ce80c710cc06b80630b6a172406980ea80c7035c2198063001a02e40634063843e046a01cc0370012049401c4037806e08e40378009006e018c05380db0ba2174c2b7843b043e10cc03081d901ca04042e781c307762152053c063050610cc06b80a7017216d4063c5b70ad601842878101019216ca053c0d70866029c10b8607095a13e434e85d700e60abc147827b0b45029e2b98575043e203a031c23900c601be037844a80e315942a085550882023a031c55f024a10cc2ab85650ace153c19c843b1045017e131856880870e0c02140378012022401b8039010a08940ca821f04c61a8c2bd811f0af900e62198559024e155a01bc085005a02241128195001210cc02f800d067200dc10f86a30f9d00de02f8383010a00b40068089067210cc2ad85510a9e00dc3a8855d007213e202fc00907060214112819500be087c13188690e6d017e044802d008710cc2ad81190acd00b62e6855e8053098c2a1401b8876043a004c0090506044a004c009044a06240068113047209ec3e6803d005200fc02f8389003604a403880cf00620a6414b87730d661fcc095802d018e0d02004c00904f6044a004c2250312018c05380db04721f34077803d005200fc02f8389019e04a4004804301da0c2c09580f501aa20d43364063844a0624219811304721f34077803d005200fc02f8389019e04a4004804301da0c2c09580f50ad60634315860500c617fa076c0ed068104ae0b480d1016a06ec315412984b2095c1e8884e80bf00441b7805e824f0b3c075412587fa10142f741238e62070436140ad824602b205fc72103721ad2056c0bf015a1afa091c1bb036206fc36241138226153c0c78568800b0bdc3e38399085a10bc42c800504b103161a080c50e5502ce08f82cf0165048621d811f87fa02c204ac43b01290476220805c82370ce430387e4823310e41d0843b089220b2075c0eb0846109427383c88167108c21280b9016620e208bc7a90f99044e0c8884680730d4c01c40df84b6037c42b403989c200e429a852281931024064400b84720084051800b0c2104460118017033103de1ac85a0812310cc25886070122064407b40d9887610fc307409d8876036200fc09d003d03d621180f4821f11042fe4109876a0db42f9410580ee02643e9406780f601dc04c80a500cd0196015806482070d3430640f7887e110430b4049848610c40c4804881b7036c07b410188020a7a068c747017b034405e40a9815200042f240ff905601fc15040fd887e11042cf40cb8242055422740c5818a032a07ac43b0882109432980f50ca903de34c84010c4d02d611486f305da02d207ac2d106d6130a014c371005103ce38886b105d21c4a078c43b0161007e2d4801f0b61036e20283fd0c51035e06b80db0ae501261dd80e4805300a402440ed904e0c22075c50f106a182c272836481d3016c1b4867281cf10cc21a85c481cb10cc41440dd87aa0fba06dc40107fa15c206cc4410cb5035e20084050ba903561fd866c818f031c18440d38baa0b3c2e440cf879e0de2000c5f50a4a0ba43788001019e04a437f40d185da0bac3a140cf8e0e0ba438440cb8b6a169c19b85ae818b03142e883350b75031619983390b79012602482d681871ce4174873a818318b416b40298052007407b40bf838206fc0dc872c817b1b2417386ca816f0b3c4218816816310d428784e5059e0f14213860a815f136c2e940ab815e090a054c00d0d0d00de21f8036813f20942a54097885e025c1cb409d859e0b342dc400b814a002a02cc34f074a0162046c39f0119026e220843d0bf5025e04e844e812b110432a402b805600740cb408d812e1a5a032c00f06c500fe00e803e802303d40084055880e0152008c0f30021018e1ff83f480af018c42b404d88661f7200cc2630af5004e1448012802b03d4079835100990036006883704f6015a006c00d070e0e0c2d885b5001a01942a3843301720ff42d7815d10260ecc2588509095a13e4253844b089e0054143841f043e00642cd808d0be2216c08981150ef616b2046c00d047201ba00cc01902aa1dec04a809b011a04542d6409b8c820e7432140958c920e74325407f90da0ee2037c3d5079a1fa2033c22b03cd019603282630aad0196141857a80af184c2bd4051806a151a027c51d0781013628e8662807f1474032402d8a3a02c2008c51d00590036008800d0af6097c41b858c806b03c42bd401f85a2169a00ac4090832114414382ae802309ec006c5a9001a0bfc2cd801500a202e400f8011006a14fc29e86850d02027c2f1803f0c4a10142588509088612b4253848704e601341d9821b04260c4c227833d050e0514098826e807f178c05c82810c7a01c4078867906961f4406187cb09a20cbc1fb84870d1204cc17b807f060d00d602880b9006a21bc05f80510b36007c008803510de00fc2ec815d009a087c2f3403f817202fc3104035803e) (ReplayFast.packedGroup 5 0xa04015800f10ae0f441eb8501035613540038431008a00241c48363000203fc12c810b0fde01fa000c30b06120edc1c9854b000216c2004c5010056011c0048005070e0f5c00b809f02d21a44062808d0151007e0228690803700140364017877e1d6406e4011817e06c40df86b6801700fc00840098eaa0d5a002c0050042005c01180090016200408b400b870608e4010800b10ae00661ea844a8013001400b80250012006c1c382d70a4e006416781110132005c3b180a500ce08ac02f852b0245006e00480050222026400b8763014601dc0108079003603ec0b58105005202840df8524803700141cd809300120444052809900fa01dc03d8067010a08ac02f852b0e3608640eb838d0e6d0026290800580120e141c380270036010c11c802d089600d4140828304f6035c01c82cf003e16d42b585b7000a01842d94039886603ac01c818d0876110430c40358012009c1c28387008608e4016844b00361724140828304f615b42a4818d0069010e00d8009070e018c00c82cf00920a140048027003600641c38063059e02241c2804d0086112c04b802c809b10ec01c4049811202140ca805f044a063410c87e30e62138402084f9015a1b041eb873305d6108201ac095086615b42e5821900c201542e380050b71006e0048387070a00d411c802d08960a04092827b00361562016c3cd07aa015a00dc01b005900d60048387006a021404485590aae0b3c0908043089609f4209809b007100d60048387024a15642ab8035089620dc209809b016100d62ab812501e2010a013c009009a009c140808500120e140268027006a0a14049843f07fa014201ac009070e018a013c387070a00d402c80270b6a1a4c1678367099a13943f18572804f08e413d8049001a00c401380530c7e047a029c41300a501261fe8659016201241a685ac8093016c077824300ca012202cc28304f6089421985c90b520ff42e0843f00b200c40658027043e15b42ce85490f9e063408a876705ce1c7a02cc43f00b2172a01ac387070a00d402f8085012602240c6843f00c60d3413f80690086003405b82cf0afe139c291406980be018410c818d0866024405880e503b213e42d983bb0386215420f406384c615f201ac195070e0e1407c805f010a02241128029031a086438582630afa15fc05b803480a310cc0588511099e014407440598b3a152402c85be809b00240268281024a15941c38239070a0a0c2ac810300c600341678367099a13941e587af03120eec3e6843101c200fc1b1406381b200b2026c009009a0a1400483870866022c04980890ab2155c21f82cf0f920422026c387024a))) (q (q (ReplayFast.packedGroup 4 0xf4c3a587650e8a0c6c03a800107ae0f3c015800f0e72205408681f9037200c415187490e1e1c3438a401d802a0004130858a803702b400ac015002f0a0c00b85590ac215940598556802f155c2b084330aca0ff41c3855f04f601c200ac00101c5004e02580c0801300044268008802300042c882610ab5002e000800b006617da005c2610aad00260418576800f09ec1408243045e001c22584090826021c2a985630aaa153c0098560800f00641408225015a001c004844a800f0a041128019015a1af40034009882e104c35e8243085e0a04141827b00d6010401d801d01560bec1ca800d044a111406b80fd01ce02bc02e856500e615cc2ea8005031a1c8a003c0cd0771001610f82170ae5000600080050a510006003801b000a00041c2823906b60a0c140809f02d2003c1c185010b6220640678129016a0d04004825b006e213c1df801f009d002613d84d507a20f5400b804501ee1a42003c01b000a00041c2823904f61f341418015013e05a401e85b1005e033c0948007016a082c1ea81070949001e000801b000a0e14141809f02d200442b0400180360a0c000801b047200b42254001800a006c11c800101de037c00382810b8a09ec04e83d1002e10c4043834900b5001e00d823901be06a40054001800a006c11c827b0486) (ReplayFast.packedGroup 3 0x10ec047801e800b00042c940038002000c1208281000600f400c82250035000e003800d070e0624280801700160a0411280050026000a006c01504f6000426d800d00220074220833904c2165421983fd1026007e141854480231594007c2610b2d000e00f802100061cc4174873307ae02b400b4003800603441eb873d03720052001c3850002004400b81b90056003c3ae810d018609ec27e8019000603cc39f83770e81008600f83850d9a1b0436780010056003c3ae810d1096004200fc385017a0f4c000801f0d821b441eb83cf0056003c3628815021a00c415186cf0d5e1b1c12584470b31007e17680bb0e62)) (q (ReplayFast.packedGroup 1 0x2c0028003087600040078387000e000408f85948007000400480030b31001600280010021001e000858e800b001400080090b2a000c21983fd0b32) (ReplayFast.packedGroup 0 0x4801704c2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14132 : (runProg 6 (evenMask 217) (s14132,get4 s14132 0) p14132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  intro h12 h28 h32 h46 h64 h76 h94 h96 h100 h111 h115 h116 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u124 (R u116 (R u115 Z2694 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2697 115) 116) 124)
  have u84 := (R u124 (R u116 (R u115 Z2701 115) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u115 Z3046 115) 121) 124)
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u108 := (R (R u124 (R (R (R Z3120 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s14132 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u71 Z1163 71),(R u62 Z2787 62),(R (R Z5128 u84 84) u100 100)⟩,⟨Z267,(R u126 (R u94 Z1544 94) 126),Z3443,(R (R Z5690 u100 100) u120 120)⟩,⟨(R Z515 u12 12),(R Z1949 u46 46),Z3854,Z7061⟩,⟨(R u65 Z851 65),(R (R Z2241 u111 111) u123 123),(R (R Z4791 u12 12) u76 76),(R u65 Z851 65)⟩⟩,⟨⟨(R u65 Z28 65),Z1205,(R (R Z2904 u52 52) u64 64),(R Z5251 u100 100)⟩,⟨(R u71 Z322 71),(R Z1603 u96 96),Z3564,Z6031⟩,⟨Z649,(R u7 Z1997 7),(R (R (R Z3980 u12 12) u76 76) u84 84),Z7398⟩,⟨(R Z940 u51 51),Z2407,(R (R Z4819 u12 12) u76 76),(R Z940 u51 51)⟩⟩,⟨⟨(R u65 Z65 65),(R u94 Z1331 94),(R u62 (R u57 Z3131 57) 62),(R Z5445 u100 100)⟩,⟨(R u7 Z344 7),(R u65 Z1700 65),Z3670,Z6795⟩,⟨(R u7 Z716 7),(R (R Z2077 u100 100) u120 120),(R (R (R Z4733 u12 12) u76 76) u84 84),(R Z7702 u111 111)⟩,⟨(R u28 Z987 28),(R u121 (R u115 Z2547 115) 121),(R (R Z4860 u12 12) u76 76),(R u28 Z987 28)⟩⟩,⟨⟨(R Z163 u12 12),(R u32 (R u28 Z1399 28) 32),Z3355,(R Z5655 u100 100)⟩,⟨(R u65 Z421 65),(R Z1791 u51 51),Z3776,Z6892⟩,⟨Z788,(R u121 Z2128 121),(R (R (R (R Z4762 u12 12) u76 76) u84 84) u114 114),Z788⟩,⟨(R u94 Z1104 94),Z2719,(R (R Z4996 u100 100) u114 114),(R u94 Z1104 94)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u71 Z1171 71),Z2825,(R (R Z5142 u84 84) u114 114)⟩,⟨(R u7 Z305 7),(R u32 Z1554 32),Z3471,(R (R Z5702 u100 100) u120 120)⟩,⟨(R Z540 u76 76),(R (R Z1975 u110 110) u118 118),Z3873,Z7075⟩,⟨Z864,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z4798 u12 12) u76 76),Z864⟩⟩,⟨⟨(R u65 Z32 65),(R (R Z1232 u96 96) u120 120),(R u57 Z2946 57),(R Z5295 u120 120)⟩,⟨(R u71 Z328 71),(R u32 (R u28 Z1612 28) 32),Z3594,Z6716⟩,⟨Z654,(R u71 Z2016 71),(R (R (R Z4028 u12 12) u76 76) u114 114),Z7469⟩,⟨(R u115 Z958 115),Z2426,(R (R (R Z4839 u12 12) u76 76) u100 100),(R u115 Z958 115)⟩⟩,⟨⟨(R u65 Z70 65),(R u28 Z1347 28),(R Z3234 u64 64),(R Z5523 u100 100)⟩,⟨(R u71 Z365 71),Z1712,Z3708,Z6831⟩,⟨(R u7 Z723 7),Z2083,(R (R Z4741 u12 12) u76 76),(R Z7709 u111 111)⟩,⟨Z1046,Z2585,(R (R (R Z4865 u12 12) u76 76) u120 120),Z1046⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1461,Z3376,(R (R Z5660 u100 100) u120 120)⟩,⟨(R u65 Z428 65),Z1822,Z3783,Z6896⟩,⟨(R (R Z807 u76 76) u96 96),(R (R Z2159 u44 44) u46 46),(R (R Z4768 u12 12) u76 76),(R (R Z807 u76 76) u96 96)⟩,⟨Z1129,Z2761,(R Z5063 u84 84),Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1182,(R Z2851 u51 51),(R (R Z5172 u84 84) u114 114)⟩,⟨(R u7 Z314 7),(R u32 Z1560 32),Z3503,(R Z5790 u114 114)⟩,⟨Z545,(R u7 Z1984 7),Z3877,Z7257⟩,⟨Z882,(R Z2320 u46 46),(R (R Z4804 u12 12) u76 76),Z882⟩⟩,⟨⟨(R u1 Z38 1),(R u57 Z1242 57),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z5328 u100 100)⟩,⟨(R u71 Z333 71),(R u1 Z1663 1),Z3620,Z6755⟩,⟨(R (R Z676 u30 30) u46 46),Z2038,(R Z4187 u84 84),Z7514⟩,⟨(R u28 Z972 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R (R Z4843 u12 12) u76 76) u100 100) u114 114),(R u28 Z972 28)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1379,(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z5529 u100 100) u120 120)⟩,⟨(R u71 Z369 71),Z1729,Z3715,Z6838⟩,⟨(R u71 Z739 71),(R u121 Z2112 121),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u71 Z739 71)⟩,⟨Z1075,(R u116 (R u115 Z2643 115) 116),(R (R (R Z4886 u12 12) u76 76) u120 120),Z1075⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u94 Z1475 94),Z3386,(R Z5668 u100 100)⟩,⟨Z459,Z1879,Z3822,Z6924⟩,⟨(R u1 Z814 1),(R u108 Z2177 108),(R (R (R Z4778 u12 12) u76 76) u114 114),(R u1 Z814 1)⟩,⟨(R u7 Z1141 7),(R (R Z2770 u118 118) u125 125),(R (R Z5076 u84 84) u100 100),(R u7 Z1141 7)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1195,Z2888,Z5234⟩,⟨(R u71 Z318 71),Z1598,Z3522,(R (R Z5840 u114 114) u120 120)⟩,⟨Z621,(R u7 Z1992 7),Z3881,Z7300⟩,⟨(R (R Z914 u84 84) u114 114),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z4812 u12 12) u76 76),(R (R Z914 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z45 1),(R u121 Z1265 121),(R u57 Z3030 57),(R Z5356 u100 100)⟩,⟨(R u7 Z340 7),(R u65 Z1692 65),Z3649,Z6785⟩,⟨Z705,Z2047,(R (R Z4489 u100 100) u114 114),Z7580⟩,⟨(R u28 Z978 28),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z4849 u12 12) u76 76),(R u28 Z978 28)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z1390 u92 92) u123 123),Z3326,Z5565⟩,⟨(R u1 Z389 1),Z1765,Z3756,Z6887⟩,⟨(R u32 Z768 32),(R u121 Z2121 121),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u32 Z768 32)⟩,⟨(R Z1098 u30 30),(R u115 Z2651 115),(R Z4925 u100 100),(R Z1098 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z1499 u125 125),Z3425,(R (R Z5677 u100 100) u120 120)⟩,⟨(R Z489 u76 76),Z1919,Z3827,Z6939⟩,⟨(R u65 Z843 65),(R u108 Z2217 108),(R (R Z4785 u12 12) u76 76),(R u65 Z843 65)⟩,⟨(R u7 Z1148 7),(R u62 Z2780 62),(R (R Z5103 u84 84) u100 100),(R u7 Z1148 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1165 71),(R u62 Z2789 62),(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨Z269,(R u126 (R u94 Z1545 94) 126),Z3446,(R (R Z5694 u100 100) u114 114)⟩,⟨(R Z518 u12 12),Z1951,Z3861,Z7068⟩,⟨(R u65 Z853 65),(R u124 (R u108 Z2271 108) 124),(R (R Z4792 u12 12) u76 76),(R u65 Z853 65)⟩⟩,⟨⟨(R u65 Z29 65),(R (R Z1229 u84 84) u96 96),(R u57 Z2942 57),(R (R Z5252 u100 100) u114 114)⟩,⟨(R u71 Z324 71),(R Z1604 u96 96),Z3570,Z6359⟩,⟨Z651,(R u71 Z2007 71),(R (R Z3986 u12 12) u76 76),Z7400⟩,⟨(R Z941 u51 51),Z2408,(R (R (R Z4823 u12 12) u76 76) u120 120),(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1338 u92 92) u122 122),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z5446 u100 100)⟩,⟨(R u71 Z361 71),(R u65 Z1701 65),Z3677,Z6798⟩,⟨(R u7 Z719 7),(R (R Z2079 u100 100) u120 120),(R (R Z4735 u12 12) u76 76),Z7705⟩,⟨Z1023,(R u121 (R u115 Z2548 115) 121),(R (R Z4861 u12 12) u76 76),Z1023⟩⟩,⟨⟨Z164,(R u32 (R u28 Z1405 28) 32),Z3357,(R Z5656 u100 100)⟩,⟨(R u65 Z422 65),(R u115 Z1805 115),Z3778,Z6893⟩,⟨Z799,Z2131,(R (R (R Z4764 u12 12) u76 76) u84 84),Z799⟩,⟨(R u94 Z1107 94),Z2735,(R (R Z4999 u100 100) u120 120),(R u94 Z1107 94)⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u71 Z1172 71),Z2827,(R (R Z5151 u84 84) u114 114)⟩,⟨(R u7 Z306 7),(R u32 Z1555 32),Z3498,(R Z5739 u114 114)⟩,⟨(R Z541 u76 76),(R (R Z1976 u110 110) u118 118),Z3874,Z7084⟩,⟨Z875,Z2295,(R (R Z4799 u12 12) u76 76),Z875⟩⟩,⟨⟨(R u65 Z33 65),(R (R (R Z1233 u84 84) u96 96) u120 120),(R u57 Z2947 57),(R Z5299 u114 114)⟩,⟨(R u71 Z330 71),(R u32 Z1614 32),Z3613,Z6732⟩,⟨Z657,(R u71 Z2019 71),(R Z4128 u84 84),(R Z7480 u111 111)⟩,⟨(R u115 Z961 115),Z2427,(R (R (R Z4840 u12 12) u76 76) u100 100),(R u115 Z961 115)⟩⟩,⟨⟨(R u65 Z71 65),(R u28 Z1349 28),(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128),(R Z5524 u100 100)⟩,⟨(R u71 Z366 71),Z1723,Z3710,Z6832⟩,⟨(R u7 Z725 7),(R u57 Z2086 57),(R (R (R Z4745 u12 12) u76 76) u114 114),Z7711⟩,⟨Z1049,(R Z2586 u52 52),(R (R Z4867 u12 12) u76 76),Z1049⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z1469 u30 30),Z3382,(R Z5664 u100 100)⟩,⟨(R u65 Z430 65),Z1825,Z3801,(R Z6898 u111 111)⟩,⟨(R (R Z809 u76 76) u96 96),(R Z2161 u46 46),(R (R (R Z4772 u12 12) u76 76) u100 100),(R (R Z809 u76 76) u96 96)⟩,⟨(R u7 Z1132 7),Z2764,(R Z5066 u84 84),(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u32 Z1184 32),(R u115 Z2862 115),Z5201⟩,⟨(R u7 Z315 7),Z1591,Z3505,(R Z5793 u120 120)⟩,⟨Z599,(R u7 Z1986 7),Z3878,Z7258⟩,⟨(R Z911 u84 84),Z2339,(R (R Z4806 u12 12) u76 76),(R Z911 u84 84)⟩⟩,⟨⟨(R u1 Z39 1),(R u57 Z1248 57),(R u62 (R u57 Z2970 57) 62),Z5332⟩,⟨Z334,(R u1 Z1666 1),Z3642,Z6764⟩,⟨(R (R Z678 u30 30) u46 46),Z2041,(R Z4265 u100 100),Z7515⟩,⟨Z973,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z4845 u12 12) u76 76) u100 100),Z973⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1381,Z3318,Z5541⟩,⟨(R u71 Z370 71),Z1732,Z3733,Z6884⟩,⟨(R u71 Z742 71),(R u121 Z2115 121),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z742 71)⟩,⟨Z1076,(R u116 (R u115 Z2645 115) 116),(R (R Z4888 u12 12) u76 76),Z1076⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R u94 Z1476 94),Z3388,(R Z5672 u100 100)⟩,⟨Z476,Z1895,Z3823,Z6925⟩,⟨(R u1 Z817 1),(R (R Z2187 u110 110) u122 122),(R (R (R Z4781 u12 12) u76 76) u120 120),(R u1 Z817 1)⟩,⟨(R u7 Z1143 7),(R Z2771 u125 125),(R Z5080 u84 84),(R u7 Z1143 7)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1196 32),Z2894,(R Z5247 u100 100)⟩,⟨(R u71 Z319 71),(R Z1600 u96 96),Z3531,(R Z5842 u114 114)⟩,⟨Z625,(R u7 Z1993 7),(R Z3927 u100 100),Z7308⟩,⟨(R (R Z916 u84 84) u114 114),(R (R Z2346 u110 110) u125 125),(R (R (R Z4814 u12 12) u76 76) u100 100),(R (R Z916 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z62 65),(R u121 Z1276 121),(R u62 (R u57 Z3125 57) 62),(R (R Z5357 u100 100) u114 114)⟩,⟨(R u7 Z341 7),(R u65 Z1694 65),Z3651,Z6786⟩,⟨(R u7 Z707 7),Z2050,(R Z4500 u100 100),Z7581⟩,⟨(R u28 Z981 28),Z2507,(R (R Z4852 u12 12) u76 76),(R u28 Z981 28)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z1391 u92 92) u123 123),Z3335,(R Z5576 u114 114)⟩,⟨(R u1 Z392 1),Z1787,Z3759,Z6888⟩,⟨Z773,(R u121 Z2123 121),(R (R (R Z4759 u12 12) u76 76) u84 84),Z773⟩,⟨(R Z1100 u30 30),(R u115 Z2655 115),(R Z4940 u100 100),(R Z1100 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u126 (R u94 Z1533 94) 126),Z3427,(R (R Z5681 u100 100) u114 114)⟩,⟨(R Z490 u76 76),Z1920,Z3828,Z6953⟩,⟨(R u65 Z845 65),(R u108 Z2219 108),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u65 Z845 65)⟩,⟨(R u7 Z1149 7),(R u62 Z2781 62),(R Z5111 u84 84),(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1167 71),(R u62 Z2790 62),(R (R (R Z5135 u84 84) u100 100) u120 120)⟩,⟨Z270,(R u126 (R u94 Z1546 94) 126),Z3454,(R (R (R Z5695 u100 100) u114 114) u120 120)⟩,⟨Z519,(R (R Z1971 u110 110) u118 118),Z3866,Z7073⟩,⟨(R u65 Z854 65),(R u124 (R u108 Z2274 108) 124),(R (R (R Z4793 u12 12) u76 76) u114 114),(R u65 Z854 65)⟩⟩,⟨⟨(R u65 Z30 65),(R (R (R Z1230 u84 84) u96 96) u120 120),(R u57 Z2943 57),(R (R Z5255 u100 100) u120 120)⟩,⟨(R u71 Z325 71),Z1605,Z3585,Z6713⟩,⟨Z652,(R u71 Z2010 71),(R (R Z3990 u12 12) u76 76),Z7461⟩,⟨(R Z942 u51 51),Z2413,(R (R Z4825 u12 12) u76 76),(R Z942 u51 51)⟩⟩,⟨⟨(R u65 Z67 65),Z1341,Z3211,(R (R Z5451 u100 100) u120 120)⟩,⟨(R u71 Z362 71),(R u65 Z1703 65),Z3689,Z6807⟩,⟨(R u7 Z720 7),(R (R Z2081 u100 100) u120 120),(R (R Z4736 u12 12) u76 76),Z7706⟩,⟨Z1032,(R Z2581 u52 52),(R (R (R Z4862 u12 12) u76 76) u114 114),Z1032⟩⟩,⟨⟨(R Z166 u12 12),(R (R u28 (R Z1418 u12 12) 28) u60 60),Z3359,(R (R Z5657 u100 100) u114 114)⟩,⟨(R u65 Z424 65),(R Z1813 u100 100),Z3780,Z6894⟩,⟨(R (R Z805 u76 76) u96 96),Z2145,(R (R (R (R Z4765 u12 12) u76 76) u84 84) u120 120),(R (R Z805 u76 76) u96 96)⟩,⟨(R u94 Z1113 94),Z2740,(R Z5046 u114 114),(R u94 Z1113 94)⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u71 Z1175 71),(R Z2848 u51 51),(R Z5157 u84 84)⟩,⟨(R u7 Z308 7),(R u32 Z1556 32),Z3500,(R (R Z5740 u114 114) u120 120)⟩,⟨(R Z543 u76 76),Z1977,Z3875,Z7239⟩,⟨Z877,Z2310,(R (R (R Z4801 u12 12) u76 76) u100 100),Z877⟩⟩,⟨⟨(R u65 Z34 65),(R (R (R Z1234 u84 84) u96 96) u120 120),(R u121 Z2961 121),(R (R Z5300 u114 114) u120 120)⟩,⟨(R u71 Z331 71),(R u32 (R u28 Z1623 28) 32),Z3615,Z6733⟩,⟨Z663,(R u71 Z2022 71),(R (R Z4168 u84 84) u114 114),Z7490⟩,⟨(R Z964 u84 84),Z2454,(R (R (R Z4841 u12 12) u76 76) u100 100),(R Z964 u84 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1358,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z5526 u100 100) u114 114)⟩,⟨(R u71 Z367 71),Z1724,Z3712,Z6834⟩,⟨(R u71 Z733 71),(R u57 Z2089 57),(R (R (R Z4748 u12 12) u76 76) u120 120),Z7713⟩,⟨Z1070,(R u116 (R u115 Z2640 115) 116),(R (R (R Z4883 u12 12) u76 76) u114 114),Z1070⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R Z1470 u30 30),Z3384,(R Z5665 u100 100)⟩,⟨(R u65 Z431 65),Z1831,Z3805,Z6900⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z4774 u12 12) u76 76),(R (R Z810 u76 76) u96 96)⟩,⟨(R u7 Z1135 7),(R (R Z2766 u118 118) u125 125),(R (R Z5067 u84 84) u114 114),(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u32 Z1191 32),Z2865,(R Z5223 u100 100)⟩,⟨(R u7 Z316 7),Z1592,Z3506,(R Z5796 u114 114)⟩,⟨Z609,(R u7 Z1987 7),Z3879,Z7293⟩,⟨(R (R Z912 u84 84) u114 114),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z4807 u12 12) u76 76) u114 114),(R (R Z912 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z41 1),(R u57 Z1253 57),(R u62 (R u57 Z2971 57) 62),(R Z5353 u100 100)⟩,⟨(R u7 Z336 7),(R u1 Z1672 1),Z3645,Z6779⟩,⟨(R u94 Z681 94),Z2042,(R Z4292 u114 114),Z7516⟩,⟨(R u28 Z975 28),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120),(R u28 Z975 28)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1384,Z3322,Z5550⟩,⟨Z386,(R (R Z1761 u100 100) u114 114),Z3750,Z6885⟩,⟨(R u71 Z745 71),(R u121 Z2117 121),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u71 Z745 71)⟩,⟨Z1077,(R u116 (R u115 Z2646 115) 116),(R (R (R (R Z4891 u12 12) u76 76) u114 114) u120 120),Z1077⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1485,Z3390,(R Z5673 u100 100)⟩,⟨Z486,Z1897,Z3824,Z6932⟩,⟨(R u1 Z823 1),Z2189,(R (R Z4783 u12 12) u76 76),(R u1 Z823 1)⟩,⟨(R u7 Z1145 7),(R u62 Z2774 62),(R Z5081 u84 84),(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1197 32),(R (R Z2899 u52 52) u64 64),(R Z5248 u100 100)⟩,⟨(R u71 Z320 71),(R Z1601 u96 96),Z3534,(R (R Z5857 u114 114) u120 120)⟩,⟨Z629,(R u7 Z1995 7),(R (R (R Z3978 u12 12) u76 76) u84 84),Z7309⟩,⟨Z917,Z2402,(R (R Z4816 u12 12) u76 76),Z917⟩⟩,⟨⟨(R u65 Z63 65),(R u121 Z1277 121),(R u62 (R u57 Z3129 57) 62),(R (R Z5360 u100 100) u120 120)⟩,⟨(R u7 Z342 7),(R u65 Z1695 65),Z3663,Z6788⟩,⟨(R u7 Z710 7),Z2053,(R (R Z4501 u100 100) u120 120),Z7583⟩,⟨Z982,(R u57 Z2512 57),(R (R (R Z4856 u12 12) u76 76) u120 120),Z982⟩⟩,⟨⟨Z160,(R (R Z1392 u92 92) u123 123),Z3351,(R Z5653 u100 100)⟩,⟨(R u1 Z398 1),(R Z1788 u51 51),Z3762,Z6889⟩,⟨(R u32 Z774 32),(R u121 Z2125 121),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u32 Z774 32)⟩,⟨(R Z1102 u30 30),(R u115 Z2658 115),(R Z4993 u100 100),(R Z1102 u30 30)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u126 (R u94 Z1535 94) 126),Z3428,(R Z5683 u100 100)⟩,⟨(R Z492 u76 76),Z1923,Z3829,Z7054⟩,⟨(R u65 Z847 65),(R u108 Z2224 108),(R (R Z4789 u12 12) u76 76),(R u65 Z847 65)⟩,⟨(R u71 Z1158 71),(R u62 Z2783 62),(R Z5114 u84 84),(R u71 Z1158 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u71 Z1169 71),(R u62 Z2792 62),(R Z5138 u84 84)⟩,⟨Z294,Z1553,Z3458,(R (R Z5697 u100 100) u114 114)⟩,⟨Z531,(R (R Z1974 u110 110) u118 118),Z3868,Z7074⟩,⟨(R u65 Z856 65),(R u124 (R u108 Z2280 108) 124),(R (R (R Z4796 u12 12) u76 76) u120 120),(R u65 Z856 65)⟩⟩,⟨⟨(R u65 Z31 65),(R (R Z1231 u84 84) u120 120),(R u57 Z2945 57),(R Z5292 u114 114)⟩,⟨(R u71 Z327 71),(R u32 (R u28 Z1611 28) 32),Z3589,Z6715⟩,⟨Z653,(R u71 Z2013 71),(R (R Z4012 u12 12) u76 76),Z7463⟩,⟨(R Z943 u51 51),Z2425,(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z943 u51 51)⟩⟩,⟨⟨(R u65 Z69 65),(R u28 Z1346 28),Z3231,(R Z5522 u100 100)⟩,⟨(R u71 Z364 71),(R u65 Z1704 65),Z3696,Z6830⟩,⟨(R u7 Z722 7),(R (R Z2082 u100 100) u120 120),(R (R (R Z4739 u12 12) u76 76) u100 100),Z7707⟩,⟨Z1044,(R Z2582 u52 52),(R (R Z4864 u12 12) u76 76),Z1044⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z1447,Z3372,(R Z5659 u100 100)⟩,⟨(R u65 Z427 65),Z1819,Z3782,Z6895⟩,⟨(R Z806 u76 76),(R (R Z2157 u44 44) u46 46),(R (R (R Z4767 u12 12) u76 76) u84 84),(R Z806 u76 76)⟩,⟨(R Z1125 u118 118),Z2741,(R (R Z5061 u84 84) u100 100),(R Z1125 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1177,(R Z2850 u51 51),(R Z5171 u84 84)⟩,⟨(R u7 Z309 7),(R u32 Z1557 32),Z3501,(R Z5747 u120 120)⟩,⟨(R Z544 u76 76),(R u7 Z1981 7),Z3876,Z7240⟩,⟨Z879,(R Z2318 u46 46),(R (R Z4803 u12 12) u76 76),Z879⟩⟩,⟨⟨Z35,Z1235,(R u121 Z2963 121),(R Z5307 u120 120)⟩,⟨(R u71 Z332 71),(R (R u32 (R Z1630 u30 30) 32) u64 64),Z3619,Z6753⟩,⟨(R (R Z675 u30 30) u46 46),Z2030,(R Z4176 u84 84),Z7506⟩,⟨Z971,Z2463,(R (R (R Z4842 u12 12) u76 76) u100 100),Z971⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1378,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128),(R Z5528 u100 100)⟩,⟨(R u71 Z368 71),Z1726,Z3713,(R Z6836 u111 111)⟩,⟨(R u71 Z736 71),(R u57 Z2095 57),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z736 71)⟩,⟨Z1072,(R u116 (R u115 Z2642 115) 116),(R (R Z4885 u12 12) u76 76),Z1072⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z1471 u30 30),Z3385,(R (R Z5666 u100 100) u114 114)⟩,⟨Z440,Z1871,Z3806,Z6918⟩,⟨Z811,(R u108 Z2166 108),(R (R Z4777 u12 12) u76 76),Z811⟩,⟨(R u7 Z1139 7),(R (R Z2767 u118 118) u125 125),(R (R Z5070 u84 84) u120 120),(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R u32 Z1193 32),(R u115 Z2868 115),Z5227⟩,⟨(R u7 Z317 7),Z1597,Z3519,(R Z5817 u114 114)⟩,⟨Z615,(R u7 Z1990 7),Z3880,Z7299⟩,⟨(R (R Z913 u84 84) u114 114),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z4810 u12 12) u76 76) u120 120),(R (R Z913 u84 84) u114 114)⟩⟩,⟨⟨(R u1 Z42 1),(R u57 Z1254 57),(R u62 (R u57 Z2972 57) 62),(R Z5354 u100 100)⟩,⟨(R u7 Z339 7),(R u65 Z1689 65),Z3647,Z6780⟩,⟨(R Z700 u110 110),Z2044,(R Z4477 u100 100),(R Z7519 u111 111)⟩,⟨Z976,(R u108 Z2498 108),(R (R (R Z4848 u12 12) u76 76) u100 100),Z976⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z1389 u92 92) u123 123),Z3323,Z5562⟩,⟨Z387,(R (R Z1762 u100 100) u114 114),Z3754,Z6886⟩,⟨(R u71 Z748 71),(R u121 Z2119 121),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u71 Z748 71)⟩,⟨Z1079,(R u116 (R u115 Z2649 115) 116),(R (R (R Z4902 u12 12) u76 76) u120 120),Z1079⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1487,Z3422,(R (R Z5674 u100 100) u114 114)⟩,⟨(R Z488 u76 76),Z1905,Z3825,Z6938⟩,⟨(R u65 Z840 65),Z2207,(R (R Z4784 u12 12) u76 76),(R u65 Z840 65)⟩,⟨(R u7 Z1146 7),(R u62 Z2777 62),(R (R Z5090 u84 84) u100 100),(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1200 32),(R (R Z2900 u52 52) u64 64),(R Z5249 u100 100)⟩,⟨(R u71 Z321 71),(R Z1602 u96 96),Z3550,Z6029⟩,⟨Z646,(R u7 Z1996 7),(R (R (R Z3979 u12 12) u76 76) u84 84),Z7346⟩,⟨Z938,Z2404,(R (R Z4818 u12 12) u76 76),Z938⟩⟩,⟨⟨(R u65 Z64 65),(R Z1313 u30 30),(R u62 (R u57 Z3130 57) 62),(R Z5397 u114 114)⟩,⟨(R u7 Z343 7),(R u65 Z1698 65),Z3666,Z6793⟩,⟨(R u7 Z714 7),Z2055,(R (R Z4503 u100 100) u120 120),Z7698⟩,⟨(R u28 Z984 28),(R u121 (R u115 Z2544 115) 121),(R (R Z4859 u12 12) u76 76),(R u28 Z984 28)⟩⟩,⟨⟨(R Z162 u12 12),(R u32 (R u28 Z1395 28) 32),Z3353,(R Z5654 u100 100)⟩,⟨(R u65 Z415 65),(R Z1790 u51 51),Z3763,Z6890⟩,⟨(R Z780 u12 12),(R u121 Z2126 121),(R (R (R Z4761 u12 12) u76 76) u84 84),(R Z780 u12 12)⟩,⟨Z1103,(R (R u115 Z2665 115) u123 123),(R Z4995 u100 100),Z1103⟩⟩,⟨⟨Z247,(R u126 (R u94 Z1536 94) 126),Z3430,(R (R Z5687 u100 100) u114 114)⟩,⟨(R Z514 u12 12),Z1924,Z3830,Z7060⟩,⟨(R u65 Z849 65),Z2230,(R (R Z4790 u12 12) u76 76),(R u65 Z849 65)⟩,⟨(R u71 Z1161 71),(R u62 Z2786 62),(R (R Z5127 u84 84) u100 100),(R u71 Z1161 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14132 ok14132)
