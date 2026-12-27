import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s24709 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053942377423388726) (lf 90117) (lf 90117)) (node (lf 125906229436549) (lf 8855473095452583051340) (lf 125906229436549) (lf 125906229436549)) (lf 5436465227) (lf 131407411994831)) (node (node (lf 112710479093893) (lf 6863008534118911098904) (lf 112710479093893) (lf 112710479093893)) (node (lf 1369121227842879504) (lf 8781325793804024987656) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 52232641372183) (lf 16577847487)) (node (node (lf 117108257235077) (lf 9150539909450900865052) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015911276715) (lf 7969687075554907602964) (lf 105015911276715) (lf 105015911276715)) (lf 15101321423) (lf 3424565)) (node (node (lf 15944730714125) (lf 8634085131775761973300) (lf 15944730714125) (lf 15944730714125)) (node (lf 14430036163) (lf 8191291210914331230250) (lf 14430036163) (lf 14430036163)) (lf 135805726941351) (lf 3482023))) (node (node (node (lf 1335431) (lf 1117009264881107028) (lf 1335431) (lf 1335431)) (node (lf 15637815463) (lf 8486529211176512684116) (lf 15637815463) (lf 15637815463)) (lf 16040714443) (lf 132507191877809)) (node (node (lf 81605370723245044590002182) (lf 8265096191712208519192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282405043) (lf 7674593206973476683784) (lf 12282405043) (lf 12282405043)) (lf 9076770979996205891734) (lf 3178761)) (node (node (lf 84023517438318590189256710) (lf 9150620974244193681436) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325111) (lf 7305631311597431685142) (lf 12819325111) (lf 12819325111)) (lf 123709957996704) (lf 3195205)) (node (node (lf 2080595991) (lf 7896161326730020814902) (lf 2080595991) (lf 2080595991)) (lf 14564335813) (lf 1621361844068098150) (lf 702645113813434392))) (node (node (node (lf 11074117765) (lf 1035953265466703883) (lf 11074117765) (lf 11074117765)) (node (lf 129205167038635) (lf 1117018059967332442) (lf 129205167038635) (lf 129205167038635)) (lf 14027432081) (lf 1108019663920054450)) (node (node (lf 11879456909) (lf 8855473066865280729112) (lf 11879456909) (lf 11879456909)) (node (lf 1098977826827436180) (lf 6051198665889813790732) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 15101272279) (lf 3277079)) (node (node (lf 2214797335) (lf 7822239241346715402292) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 7674611229068567592982) (lf 14161600707) (lf 14161600707)) (lf 57731139018789) (lf 3293521)) (node (node (lf 15100813469) (lf 1080963973643976758) (lf 15100813469) (lf 15100813469)) (lf 1663051) (lf 1630363545429098538) (lf 1116976279532273688))) (node (node (node (lf 9739988966106397196292) (lf 8855139800492854706200) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130303739076749) (lf 7674476113383164837896) (lf 130303739076749) (lf 130303739076749)) (lf 1744981) (lf 2023639)) (node (node (lf 10403111059) (lf 8412535038512355262492) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161174) (lf 7231799293808627335180) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 745557) (lf 3227943)) (node (node (lf 119307817394325) (lf 9150503893848021368884) (lf 119307817394325) (lf 119307817394325)) (node (lf 13758931077) (lf 8560262112390119358490) (lf 13758931077) (lf 13758931077)) (lf 57731273252903) (lf 3309929)) (node (node (lf 12013887651) (lf 954875277229064268) (lf 12013887651) (lf 12013887651)) (lf 44535388921869) (lf 16175177933) (lf 954862086109429812)))) (node (node (node (node (lf 155659) (lf 1116994971229945914) (lf 155659) (lf 155659)) (node (lf 10847144907794593103878) (lf 9150548947436481200212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 5302214727) (lf 1974385)) (node (node (lf 918828891648401540) (lf 819738701105381400) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369155862660481040) (lf 6272613635771236352008) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 122610110881943) (lf 16510730430)) (node (node (lf 117110136348821) (lf 1053928081825939484) (lf 117110136348821) (lf 117110136348821)) (node (lf 104466155389082) (lf 7969786154746709934100) (lf 104466155389082) (lf 104466155389082)) (lf 53332690018385) (lf 3309881)) (node (node (lf 88521223397517) (lf 8855464075059188760628) (lf 88521223397517) (lf 88521223397517)) (node (lf 15503909063) (lf 7969930285327948841008) (lf 15503909063) (lf 15503909063)) (lf 9076870068535266394278) (lf 3473779))) (node (node (node (lf 1597603) (lf 1035945568885194763) (lf 1597603) (lf 1597603)) (node (lf 15637717129) (lf 9150621005030519259220) (lf 15637717129) (lf 15637717129)) (lf 1712209) (lf 1085497268139327664)) (node (node (lf 13825605766) (lf 963853889181499416) (lf 13825605766) (lf 13825605766)) (node (lf 12550856883) (lf 7453367386077380771848) (lf 12550856883) (lf 12550856883)) (lf 53332287348821) (lf 3293449)) (node (node (lf 100615582834835) (lf 8486313016404165951532) (lf 100615582834835) (lf 100615582834835)) (node (lf 1556640) (lf 7010501420816051503126) (lf 1556640) (lf 1556640)) (lf 7181475939) (lf 3260743)) (node (node (lf 6375596055) (lf 8486457137089800208438) (lf 6375596055) (lf 6375596055)) (lf 14564237449) (lf 16175145191) (lf 837753102634795032))) (node (node (node (lf 13221798021) (lf 1053968763756265483) (lf 13221798021) (lf 13221798021)) (node (lf 128655344099490) (lf 8486529217773582450784) (lf 128655344099490) (lf 128655344099490)) (lf 15101206673) (lf 2007221)) (node (node (lf 14026940553) (lf 7527082315773431414812) (lf 14026940553) (lf 14026940553)) (node (lf 4228309031) (lf 7010429357724455305228) (lf 4228309031) (lf 4228309031)) (lf 15101272277) (lf 3195163)) (node (node (lf 5972893719) (lf 8412535051706494795828) (lf 5972893719) (lf 5972893719)) (node (lf 8338874188302428700867) (lf 7674701301061115166742) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1603338648727093284) (lf 3318163)) (node (node (lf 1008894837687255184) (lf 8634085132875273601078) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 99740291233317385788735498) (lf 131407411962027) (lf 963856091224653852))) (node (node (node (lf 10268844169) (lf 8264916047727113371672) (lf 10268844169) (lf 10268844169)) (node (lf 1062946280693858444) (lf 7674512142180183867400) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 119311307415701) (lf 16577650871)) (node (node (lf 14161240211) (lf 9150404801462079504412) (lf 14161240211) (lf 14161240211)) (node (lf 8120623157) (lf 7969669056758351577100) (lf 8120623157) (lf 8120623157)) (lf 794701) (lf 3162411)) (node (node (lf 972861642219094152) (lf 8412670159695316156468) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 125908377247941) (lf 7969759141945038684196) (lf 125908377247941) (lf 125908377247941)) (lf 108203214755541699262988326) (lf 3441003)) (node (node (lf 55528894341157) (lf 9150539935839179931724) (lf 55528894341157) (lf 55528894341157)) (lf 130306155323595) (lf 15906480301) (lf 1035926877187244043)))) (node (node (node (node (lf 548883) (lf 1080976068271767559) (lf 548883) (lf 548883)) (node (lf 15503515811) (lf 1053958868151517268) (lf 15503515811) (lf 15503515811)) (lf 7449731143) (lf 62129454063665)) (node (node (lf 385041) (lf 8633895965198249279512) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 7969714090555602108424) (lf 132503030833297) (lf 132503030833297)) (lf 122609976631447) (lf 3187075)) (node (node (lf 7822230220957885309074) (lf 8486511165991677591580) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11732412989545260630046) (lf 7969930269934786052116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332287299617) (lf 3522875)) (node (node (lf 87971467575444) (lf 9150639001836842729524) (lf 87971467575444) (lf 87971467575444)) (lf 15637995717) (lf 9076870067985174806694) (lf 3449251))) (node (node (node (lf 1409359877) (lf 126450683035659) (lf 1409359877) (lf 1409359877)) (node (lf 127554490237064) (lf 9150621006130030886998) (lf 127554490237064) (lf 127554490237064)) (lf 12396716473473078771728) (lf 2007267)) (node (node (lf 2214731785) (lf 1080947480969560088) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 8781541966586139164680) (lf 12550824083) (lf 12550824083)) (lf 53332287348761) (lf 3211535)) (node (node (lf 819738705199775878) (lf 8264961094718503436332) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 4765294659) (lf 7305658333195195957270) (lf 4765294659) (lf 4765294659)) (lf 15369789635) (lf 3195211)) (node (node (lf 53328528777233) (lf 963870381855916086) (lf 53328528777233) (lf 53328528777233)) (lf 15638077577) (lf 1908965) (lf 83571944144920))) (node (node (node (lf 319495) (lf 1117019159478976523) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 9150621011627589025888) (lf 24741897609229) (lf 24741897609229)) (lf 5839167571) (lf 8121147447)) (node (node (lf 7674638256168252833928) (lf 8412526031313100505116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642841255) (lf 7674512144379207122956) (lf 105015642841255) (lf 105015642841255)) (lf 16711950553) (lf 3178785)) (node (node (lf 2214797321) (lf 9150404814656219037748) (lf 2214797321) (lf 2214797321)) (node (lf 11953940561512599404548) (lf 7453367393773962166294) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 9003074085041039229124) (lf 3424613)) (node (node (lf 2886000675) (lf 8855464076158700388406) (lf 2886000675) (lf 2886000675)) (lf 129206509461699) (lf 1071986469458690218) (lf 1035913685262712860))) (node (node (node (lf 221195) (lf 7896017195049270280216) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 6124994647185017716744) (lf 7449485359) (lf 7449485359)) (lf 1098995421161226388) (lf 1121531563521933528)) (node (node (lf 86321931657363) (lf 8412634117704157593628) (lf 86321931657363) (lf 86321931657363)) (node (lf 171531867439128) (lf 7674638245168773726220) (lf 171531867439128) (lf 171531867439128)) (lf 630813) (lf 3522861)) (node (node (lf 50031738724379) (lf 8265105214304626065460) (lf 50031738724379) (lf 50031738724379)) (node (lf 1630279) (lf 8560145025396877279270) (lf 1630279) (lf 1630279)) (lf 131407277777095) (lf 3244399)) (node (node (lf 12148056227) (lf 1080976068271882316) (lf 12148056227) (lf 12148056227)) (lf 114912724033677) (lf 110620845065368920025317422) (lf 918834388602028086)))) (node (node (node (node (lf 1204357) (lf 1026937272333533268) (lf 1204357) (lf 1204357)) (node (lf 11879637157) (lf 8486511196778003169364) (lf 11879637157) (lf 11879637157)) (lf 14966989007) (lf 132507192107241)) (node (node (lf 385031) (lf 918817892907712536) (lf 385031) (lf 385031)) (node (lf 16174686353) (lf 6272640657369000624136) (lf 16174686353) (lf 16174686353)) (lf 135804653068439) (lf 3318163)) (node (node (lf 1237015) (lf 8486529180390187106332) (lf 1237015) (lf 1237015)) (node (lf 11732412989545260630046) (lf 8781343815899115896854) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123709622460577) (lf 3277119)) (node (node (lf 2214846491) (lf 918834385582129206) (lf 2214846491) (lf 2214846491)) (lf 14027382921) (lf 66528037642343) (lf 3416479))) (node (node (node (lf 4630814725) (lf 1035951066443415563) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 1080987063388209242) (lf 58827831877675) (lf 58827831877675)) (lf 15101206735) (lf 2023603)) (node (node (lf 5436088337) (lf 9150593950447406153752) (lf 5436088337) (lf 5436088337)) (node (lf 1387137825643986964) (lf 8560289124092278980616) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 66526426865689) (lf 3326223)) (node (node (lf 963870385950048390) (lf 8265096202707324796972) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624713411) (lf 8560036930209727168534) (lf 13624713411) (lf 13624713411)) (lf 15504007331) (lf 3178833)) (node (node (lf 10805813401) (lf 1008906378532306998) (lf 10805813401) (lf 10805813401)) (lf 1044949476048404616) (lf 1925227) (lf 1026904286984699928))) (node (node (node (lf 1368199) (lf 7526974227183351070744) (lf 1368199) (lf 1368199)) (node (lf 1351106279510409228) (lf 5460866824533992112136) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 14295916691) (lf 16712130791)) (node (node (lf 10134659219) (lf 7527091322972686172188) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322663) (lf 8781316788803793485836) (lf 135802505322663) (lf 135802505322663)) (lf 6107521051) (lf 3326241)) (node (node (lf 119307280507029) (lf 7822338320538517733428) (lf 119307280507029) (lf 119307280507029)) (node (lf 117111747289283) (lf 8781541974282720559126) (lf 117111747289283) (lf 117111747289283)) (lf 9003074085041038983332) (lf 3424615)) (node (node (lf 15235063971) (lf 954865381624414266) (lf 15235063971) (lf 15235063971)) (lf 128656552321218) (lf 15906726117) (lf 819749699241558060))) (node (node (node (lf 42334217805837) (lf 8486313005409049673752) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243495) (lf 7305586267904576503816) (lf 4228243495) (lf 4228243495)) (lf 52232775720983) (lf 136905574121688)) (node (node (lf 117110136283283) (lf 8265096193911231774748) (lf 117110136283283) (lf 117110136283283)) (node (lf 1414164371814629418) (lf 7010438369321756573716) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 12913153249393756454942) (lf 3260721)) (node (node (lf 102265051635858) (lf 1080962874132348980) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027736550504384708614) (lf 7674701312056231444522) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 131407143526599) (lf 3342703)) (node (node (lf 15369347237) (lf 9150593979034708475980) (lf 15369347237) (lf 15369347237)) (lf 1062963875027697804) (lf 16175194347) (lf 1008906381149601846))))) (node (node (node (node (node (lf 155653) (lf 1080963975187660854) (lf 155653) (lf 155653)) (node (lf 8412526040113556504708) (lf 9150621000632472748108) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465223) (lf 16040943823)) (node (node (lf 112711552966797) (lf 7527091320773662916632) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 8559982879317617229832) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311441748167) (lf 16577716415)) (node (node (lf 117110136316053) (lf 1008892084881145884) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911211163) (lf 8560009907512451268628) (lf 105015911211163) (lf 105015911211163)) (lf 14967038159) (lf 3522869)) (node (node (lf 18143888187405) (lf 8855446060660679245876) (lf 18143888187405) (lf 18143888187405)) (node (lf 15503777987) (lf 8560226092389193351210) (lf 15503777987) (lf 15503777987)) (lf 131407143297191) (lf 3359091))) (node (node (node (lf 1597575) (lf 1008923973335646294) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 8855464092651374805076) (lf 15637733513) (lf 15637733513)) (lf 14966972615) (lf 132507057856721)) (node (node (lf 1187975) (lf 8412670144302153367576) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 8781397851398063046664) (lf 12550840499) (lf 12550840499)) (lf 9076798002144061472918) (lf 3211529)) (node (node (lf 84023517546404981246148614) (lf 9150666010240467468316) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243169) (lf 7674566193072293806102) (lf 12819243169) (lf 12819243169)) (lf 123709555343520) (lf 3162439)) (node (node (lf 4228112411) (lf 954863182601158710) (lf 4228112411) (lf 4228112411)) (lf 15638077637) (lf 1621361844068098148) (lf 774702707851493400))) (node (node (node (lf 13221601413) (lf 1080989263955099748) (lf 13221601413) (lf 13221601413)) (node (lf 102266125508770) (lf 1117019159478976602) (lf 102266125508770) (lf 102266125508770)) (lf 123709085556881) (lf 2040053)) (node (node (lf 14026940557) (lf 9150620972045170425880) (lf 14026940557) (lf 14026940557)) (node (lf 134152566636692) (lf 6124985642184786214924) (lf 134152566636692) (lf 134152566636692)) (lf 123709622509721) (lf 3293463)) (node (node (lf 48930482233367) (lf 7896026217641687826484) (lf 48930482233367) (lf 48930482233367)) (node (lf 15235342531) (lf 7231979443291280621590) (lf 15235342531) (lf 15235342531)) (lf 1603338648727339076) (lf 3342673)) (node (node (lf 10805780625) (lf 1116992771199811638) (lf 10805780625) (lf 10805780625)) (lf 99739700883462732043010058) (lf 1630363545428901930) (lf 810733703893778460))) (node (node (node (lf 1188959098322862084) (lf 9150287705672744402968) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 792728653582860428) (lf 7969624018563054534664) (lf 792728653582860428) (lf 792728653582860428)) (lf 5704933445) (lf 2023607)) (node (node (lf 12013723795) (lf 8486322014807327686684) (lf 12013723795) (lf 12013723795)) (node (lf 1107986125593821334) (lf 7305586270103599759372) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 745549) (lf 3260711)) (node (node (lf 720660063086346376) (lf 7896161325630509187124) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369674949) (lf 7674611234566125731872) (lf 15369674949) (lf 15369674949)) (lf 56631493189671) (lf 3342697)) (node (node (lf 15235113123) (lf 8265096220299510841420) (lf 15235113123) (lf 15235113123)) (lf 42336231399437) (lf 16175177901) (lf 1008905281637974068)))) (node (node (node (node (lf 286731) (lf 112159246467148) (lf 286731) (lf 286731)) (node (lf 10847144912192639614982) (lf 1008922871206723668) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 6375989323) (lf 62129856913489)) (node (node (lf 918828892453732493) (lf 8264961083723387158552) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450157) (lf 7231844327605877866504) (lf 1450157) (lf 1450157)) (lf 135804250415303) (lf 16510599358)) (node (node (lf 117110136283269) (lf 1080949679992815644) (lf 117110136283269) (lf 117110136283269)) (node (lf 102816283967642) (lf 8560145015501272629268) (lf 102816283967642) (lf 102816283967642)) (lf 53332690018337) (lf 3359035)) (node (node (lf 86322065875085) (lf 8634112153373526245428) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044291) (lf 8560262132181328658494) (lf 127008023044291) (lf 127008023044291)) (lf 8781695141208057757862) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 1080981567373705302) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 15637815433) (lf 9150639019429028773972) (lf 15637815433) (lf 15637815433)) (lf 62128917192781) (lf 811059)) (node (node (lf 1187857) (lf 8265105198911463276568) (lf 1187857) (lf 1187857)) (node (lf 12282388643) (lf 7674728314962298044424) (lf 12282388643) (lf 12282388643)) (lf 66526426882133) (lf 3326217)) (node (node (lf 118207768879251) (lf 9150395803058917769260) (lf 118207768879251) (lf 118207768879251)) (node (lf 12752126112) (lf 7305649325995941199894) (lf 12752126112) (lf 12752126112)) (lf 7181492323) (lf 3293511)) (node (node (lf 6375858207) (lf 8634031089679745056822) (lf 6375858207) (lf 6375858207)) (lf 15637979273) (lf 16712016103) (lf 918817895927611416))) (node (node (node (lf 1105927) (lf 1080990363466727526) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 8855464099248444571744) (lf 1417261) (lf 1417261)) (lf 16174948497) (lf 2023543)) (node (node (lf 11879587985) (lf 7822230220953321111580) (lf 11879587985) (lf 11879587985)) (node (lf 4228309015) (lf 7231790286609372577804) (lf 4228309015) (lf 4228309015)) (lf 123709622493337) (lf 3244315)) (node (node (lf 2214797333) (lf 8486322028001467220020) (lf 2214797333) (lf 2214797333)) (node (lf 1613893) (lf 7969849206241004863510) (lf 1613893) (lf 1613893)) (lf 130307497681061) (lf 3342687)) (node (node (lf 1335331) (lf 8855446061760190873654) (lf 1335331) (lf 1335331)) (lf 113813212455107) (lf 131407411765419) (lf 85770967400476))) (node (node (node (lf 1187977) (lf 9150359763266782461976) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 7969660047360073564168) (lf 3288719403) (lf 3288719403)) (lf 1098997070630109380) (lf 2039929)) (node (node (lf 7748434236364146507923) (lf 7822338307344378200092) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120623129) (lf 7969732107153134878732) (lf 8120623129) (lf 8120623129)) (lf 794653) (lf 3195179)) (node (node (lf 972865490711134344) (lf 8486457135990288580660) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 117111747289221) (lf 7674611237864660615206) (lf 117111747289221) (lf 117111747289221)) (lf 131407277777123) (lf 3457387)) (node (node (lf 10773348923200854310916) (lf 1008918473160212556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 130305886871749) (lf 8855504637150434525356) (lf 1053941277911760948)))) (node (node (node (node (lf 548899) (lf 1117004866834595916) (lf 548899) (lf 548899)) (node (lf 15503646887) (lf 1080980466318393428) (lf 15503646887) (lf 15503646887)) (lf 7449862223) (lf 1657386792662138928)) (node (node (lf 647185) (lf 8855256894083166552088) (lf 647185) (lf 647185)) (node (lf 1450129) (lf 8781370829800298774536) (lf 1450129) (lf 1450129)) (lf 118211661586583) (lf 3195139)) (node (node (lf 7822230218758660702340) (lf 8634085118581622439964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1432179320012849198) (lf 7231817313704694988822) (lf 1432179320012849198) (lf 1432179320012849198)) (lf 123710025179345) (lf 3162431)) (node (node (lf 87971467575436) (lf 9150666023434607001652) (lf 87971467575436) (lf 87971467575436)) (lf 13356277897) (lf 1908841) (lf 3473785))) (node (node (node (lf 2483101701) (lf 136348502523994) (lf 2483101701) (lf 2483101701)) (node (lf 127555161342088) (lf 1026943867054456922) (lf 127555161342088) (lf 127555161342088)) (lf 12396716473473078755344) (lf 2007251)) (node (node (lf 3288473609) (lf 1116976278525394968) (lf 3288473609) (lf 3288473609)) (node (lf 6863008549520194945170) (lf 7674755336560062316552) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 66526426882073) (lf 3244303)) (node (node (lf 963853893275631750) (lf 8412535047308448284716) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5033730115) (lf 7674593214670058078230) (lf 5033730115) (lf 5033730115)) (lf 15369789603) (lf 3244363)) (node (node (lf 10625473221738958618640) (lf 8265105215404137693238) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 15638143113) (lf 16712081641) (lf 1008889885857349639))) (node (node (node (lf 581639) (lf 1117021359509012586) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9150639026026098540640) (lf 26941055082509) (lf 26941055082509)) (lf 6107619411) (lf 7986798647)) (node (node (lf 1204243) (lf 8633886960198017777692) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 7969660049559096819724) (lf 105015642841239) (lf 105015642841239)) (lf 15101272217) (lf 3244321)) (node (node (lf 48930482233353) (lf 8264979113515059462196) (lf 48930482233353) (lf 48930482233353)) (node (lf 13758931139) (lf 7674728322658879438870) (lf 13758931139) (lf 13758931139)) (lf 9003074085041039229092) (lf 3457381)) (node (node (lf 11208532131) (lf 9150611981338590085174) (lf 11208532131) (lf 11208532131)) (lf 113263389532354) (lf 1062978719843958954) (lf 1035913683047514123))) (node (node (node (lf 352267) (lf 810731501850624024) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 6493929528659879837704) (lf 3154468903) (lf 3154468903)) (lf 1098997070629994644) (lf 136905708437736)) (node (node (lf 99516071190675) (lf 8855355975473992138780) (lf 99516071190675) (lf 99516071190675)) (node (lf 1531963) (lf 7969930265536739541004) (lf 1531963) (lf 1531963)) (lf 1826911) (lf 3178801)) (node (node (lf 85232590831888008332066826) (lf 1008905279020679220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687948871) (lf 8560181054193896308774) (lf 56630687948871) (lf 56630687948871)) (lf 131407277777063) (lf 3260783)) (node (node (lf 15369281699) (lf 1117004865827717196) (lf 15369281699) (lf 15369281699)) (lf 130305886822541) (lf 13503521126143398363182) (lf 954863185621057590)))) (node (node (node (node (lf 1335429) (lf 1035944471588290644) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 8634085149367948017748) (lf 11208532105) (lf 11208532105)) (lf 16040730831) (lf 132507192107217)) (node (node (lf 385055) (lf 9150503878454858579992) (lf 385055) (lf 385055)) (node (lf 3691421747) (lf 7010510420318724866056) (lf 3691421747) (lf 3691421747)) (lf 135804116066455) (lf 3326211)) (node (node (lf 47830836387863) (lf 8855464061865049227292) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819325111) (lf 6051252714582900473878) (lf 12819325111) (lf 12819325111)) (lf 123709958062288) (lf 3309887)) (node (node (lf 2214846487) (lf 8265060179407863906358) (lf 2214846487) (lf 2214846487)) (lf 15638143175) (lf 66528037642341) (lf 3383707))) (node (node (node (lf 9463472261) (lf 1080987064931844192) (lf 9463472261) (lf 9463472261)) (node (lf 90067113590792198824411146) (lf 1117015860944044122) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 16174948559) (lf 1859795)) (node (node (lf 5436219409) (lf 8486529178191163850776) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 5534689831825006821388) (lf 99517816152213) (lf 99517816152213)) (lf 66526963769369) (lf 3162391)) (node (node (lf 1253401) (lf 1008900880974168108) (lf 1253401) (lf 1253401)) (node (lf 14161584323) (lf 8781397859094644441110) (lf 14161584323) (lf 14161584323)) (lf 15772442819) (lf 3211601)) (node (node (lf 123705863938201) (lf 1026920777310224438) (lf 123705863938201) (lf 123705863938201)) (lf 1044953874094915720) (lf 61030076604459) (lf 1035911486239457304))) (node (node (node (lf 1630343) (lf 7822122132363240767512) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 6124949611188743929864) (lf 97318390292645) (lf 97318390292645)) (lf 14430134467) (lf 16712130775)) (node (node (lf 10403094675) (lf 7822239228152575868956) (lf 10403094675) (lf 10403094675)) (node (lf 135801968320663) (lf 5903633720499123699724) (lf 135801968320663) (lf 135801968320663)) (lf 52232909840411) (lf 3195173)) (node (node (lf 88520954929289) (lf 918833286070501428) (lf 88520954929289) (lf 88520954929289)) (node (lf 125908377182403) (lf 7674755344256643710998) (lf 125908377182403) (lf 125908377182403)) (lf 1892455) (lf 3457383)) (node (node (lf 11476983971) (lf 8265096210403906191418) (lf 11476983971) (lf 11476983971)) (lf 128656686538946) (lf 15906726093) (lf 1035922479140667403))) (node (node (node (lf 81000834017446539126980612) (lf 8633886957998994522136) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468967) (lf 7674521149379438624776) (lf 7449468967) (lf 7449468967)) (lf 48934106488855) (lf 2007277)) (node (node (lf 99516339658901) (lf 8412670146501176623132) (lf 99516339658901) (lf 99516339658901)) (node (lf 1414164371814629402) (lf 7305586274501646270484) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 12913153249393488019486) (lf 3309873)) (node (node (lf 10470252690) (lf 1116991671688183860) (lf 10470252690) (lf 10470252690)) (node (lf 12027736550504854511622) (lf 7674728333653995716650) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 131407143526567) (lf 3408241)) (node (node (lf 12148056197) (lf 8486529206778466173004) (lf 12148056197) (lf 12148056197)) (lf 1062962225558880396) (lf 16175194343) (lf 1026920779659116598))))) (node (node (node (node (node (lf 286725) (lf 1116992772206690358) (lf 286725) (lf 286725)) (node (lf 1368103) (lf 9150666036628746534988) (lf 1368103) (lf 1368103)) (lf 6376005711) (lf 16040911055)) (node (node (lf 774704907479523460) (lf 7822239225953552613400) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11216124826914795126800) (lf 6051252706886319079432) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311441748119) (lf 16040845503)) (node (node (lf 99516339626117) (lf 1026906483659063324) (lf 99516339626117) (lf 99516339626117)) (node (lf 104466155454634) (lf 7674611227969055965204) (lf 104466155454634) (lf 104466155454634)) (lf 123160269340878) (lf 3178809)) (node (node (lf 2214830093) (lf 9150593965840568942644) (lf 2214830093) (lf 2214830093)) (node (lf 14430101703) (lf 8781587021274110623786) (lf 14430101703) (lf 14430101703)) (lf 135805189808295) (lf 3391859))) (node (node (node (lf 1335443) (lf 1026938371845161046) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 9150611997831264501844) (lf 11879620745) (lf 11879620745)) (lf 16040714439) (lf 1085498367919587504)) (node (node (lf 1695889) (lf 8855392002071987912728) (lf 1695889) (lf 1695889)) (node (lf 12148170915) (lf 7674611221371986198536) (lf 12148170915) (lf 12148170915)) (lf 9076798001593970114710) (lf 3227913)) (node (node (lf 84023517546408279848181766) (lf 7822230229749414133804) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752126112) (lf 7969714098252183502870) (lf 12752126112) (lf 12752126112)) (lf 1859683) (lf 3211591)) (node (node (lf 6375596059) (lf 8265096208204882935862) (lf 6375596059) (lf 6375596059)) (lf 14027366537) (lf 15638257893) (lf 810731504870522904))) (node (node (node (lf 11074183301) (lf 1117018060974129252) (lf 11074183301) (lf 11074183301)) (node (lf 128654404575394) (lf 1117021358502264922) (lf 128654404575394) (lf 128654404575394)) (lf 132505178579089) (lf 2007269)) (node (node (lf 10805715081) (lf 9150638986443679940632) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 6272559594774731063308) (lf 1499191) (lf 1499191)) (lf 16711885015) (lf 3326231)) (node (node (lf 1677910025) (lf 819754094268170292) (lf 1677910025) (lf 1677910025)) (node (lf 14161633475) (lf 7305766419586253045782) (lf 14161633475) (lf 14161633475)) (lf 1603338648727339044) (lf 3473755)) (node (node (lf 15100813465) (lf 8412724203990356328502) (lf 15100813465) (lf 15100813465)) (lf 99740291179273090748661770) (lf 1630361895557480490) (lf 819740903148535836))) (node (node (node (lf 1188963496369373188) (lf 6715389545532692463640) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1062946280693907620) (lf 5534689829625983565832) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 5704933397) (lf 16577781975)) (node (node (lf 14161207443) (lf 8633895967397272535068) (lf 14161207443) (lf 14161207443)) (node (lf 1107989974220062870) (lf 7453160222693544607756) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 745501) (lf 3309863)) (node (node (lf 7969714099905612644488) (lf 954862083089530932) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14295801989) (lf 8560262115688654241824) (lf 14295801989) (lf 14295801989)) (lf 61029808136231) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 8412670172889455689804) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 44535388872717) (lf 15906676941) (lf 1026919680147488820)))) (node (node (node (node (lf 548875) (lf 1026932874287022156) (lf 548875) (lf 548875)) (node (lf 10847144912193109417990) (lf 1026937269984641108) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 7449731147) (lf 62129856913457)) (node (node (lf 918828892453707908) (lf 8412535036313332006936) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879686289) (lf 7305631303900850290696) (lf 11879686289) (lf 11879686289)) (lf 119311441649815) (lf 15973728446)) (node (node (lf 6641530511650192507012) (lf 1116978477548650524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 855786745484361882) (lf 7674755343157132083220) (lf 855786745484361882) (lf 855786745484361882)) (lf 53332689952801) (lf 3391803)) (node (node (lf 88521223348365) (lf 8855473082258443518004) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 8781560015069509140550) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9076843046387410583718) (lf 3408249))) (node (node (node (lf 1089541) (lf 1117010364392734806) (lf 1089541) (lf 1089541)) (node (lf 96768164659336) (lf 1117010363385856086) (lf 96768164659336) (lf 96768164659336)) (lf 12396644407632502292496) (lf 1666396739890462770)) (node (node (lf 1140957193) (lf 9150548914451132366872) (lf 1140957193) (lf 1140957193)) (node (lf 12282388627) (lf 7969885227341442498568) (lf 12282388627) (lf 12282388627)) (lf 48934106603545) (lf 3195149)) (node (node (lf 118209782161559) (lf 7822239236948668891180) (lf 118209782161559) (lf 118209782161559)) (node (lf 1441952) (lf 6272640665065582018582) (lf 1441952) (lf 1441952)) (lf 15504023779) (lf 3342663)) (node (node (lf 1318945) (lf 8855392018564662329398) (lf 1318945) (lf 1318945)) (lf 15638143185) (lf 1908967) (lf 954846692946640920))) (node (node (node (lf 73735) (lf 1080990361923141643) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 9150612004428334268512) (lf 26941055131685) (lf 26941055131685)) (lf 8855446076609906966672) (lf 8121147495)) (node (node (lf 14027071633) (lf 810733700873879580) (lf 14027071633) (lf 14027071633)) (node (lf 3691307031) (lf 7305577262904345001996) (lf 3691307031) (lf 3691307031)) (lf 16711885013) (lf 3277083)) (node (node (lf 1677893641) (lf 8633895980591412068404) (lf 1677893641) (lf 1677893641)) (node (lf 55531042086981) (lf 8191210135125922136086) (lf 55531042086981) (lf 55531042086981)) (lf 130307766132901) (lf 3375461)) (node (node (lf 2617548835) (lf 9150593966940080570422) (lf 2617548835) (lf 2617548835)) (lf 129206509478091) (lf 129207851638955) (lf 1008892087498440732))) (node (node (node (lf 1253513) (lf 7527082313574408159256) (lf 1253513) (lf 1253513)) (node (lf 3288719399) (lf 5903633718300100444168) (lf 3288719399) (lf 3288719399)) (lf 1098997070630109332) (lf 8121032793)) (node (node (lf 1220629) (lf 918820091930968092) (lf 1220629) (lf 1220629)) (node (lf 8120606745) (lf 7674611223571009454092) (lf 8120606745) (lf 8120606745)) (lf 696397) (lf 3309867)) (node (node (lf 972865490711117960) (lf 8855392017465150701620) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 125908377182341) (lf 7305766428382346068006) (lf 125908377182341) (lf 125908377182341)) (lf 128108608643271) (lf 3539307)) (node (node (lf 10773348927598900822020) (lf 1026932871938129996) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 112713566560397) (lf 1957999) (lf 1080962875676033076)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963886877550231636) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 1117009263874228308) (lf 127005875298467) (lf 127005875298467)) (lf 14027448523) (lf 13577312605488242360368)) (node (node (lf 385035) (lf 9150404799263056248856) (lf 385035) (lf 385035)) (node (lf 1974449) (lf 6125057697579801018376) (lf 1974449) (lf 1974449)) (lf 135804653068487) (lf 3227907)) (node (node (lf 7822230220957683957892) (lf 8855446047466539712540) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1432179320012849182) (lf 7305604289999667413014) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 123710025179297) (lf 3211583)) (node (node (lf 86321998758028) (lf 9150422830154240180278) (lf 86321998758028) (lf 86321998758028)) (lf 14564335815) (lf 62129454243941) (lf 3187075))) (node (node (node (lf 4630585349) (lf 1026943869403299936) (lf 4630585349) (lf 4630585349)) (node (lf 127555161325704) (lf 1035951066443415642) (lf 127555161325704) (lf 127555161325704)) (lf 14027448525) (lf 2023651)) (node (node (lf 5435957257) (lf 8412724187497681911832) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 8560199052099731406856) (lf 1482805) (lf 1482805)) (lf 66526963769429) (lf 3260687)) (node (node (lf 7896026202252887867526) (lf 9150404810258172526636) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 5033746499) (lf 7969741119849947774998) (lf 5033746499) (lf 5033746499)) (lf 15772475619) (lf 3260747)) (node (node (lf 10625756950164884619280) (lf 8486466144289054965814) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 1044953874766020804) (lf 1974505) (lf 1008889888475185176))) (node (node (node (lf 1122439) (lf 1117024658043895920) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458404) (lf 9150639029324633423974) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 14430150867) (lf 7986667575)) (node (node (lf 1543675923) (lf 8855247889082935050268) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 8191020978444014092300) (lf 100617327796375) (lf 100617327796375)) (lf 16711884953) (lf 3277089)) (node (node (lf 5972959257) (lf 8486340042399976734772) (lf 5972959257) (lf 5972959257)) (node (lf 14295802051) (lf 7969876227838769135638) (lf 14295802051) (lf 14295802051)) (lf 9003056068993060733092) (lf 3539301)) (node (node (lf 11476967587) (lf 8855473083357955145782) (lf 11476967587) (lf 11476967587)) (lf 1053955576194228418) (lf 1071985919098699946) (lf 1080949681536499740))) (node (node (node (lf 614411) (lf 8264952076524132401176) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 7010438362724686807048) (lf 4228243499) (lf 4228243499)) (lf 1761367) (lf 136905708437720)) (node (node (lf 99516339626131) (lf 9150503880653881835548) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115755) (lf 5903633724897170210836) (lf 34638576115755) (lf 34638576115755)) (lf 53332690034775) (lf 3211569)) (node (node (lf 85232590957989897410068490) (lf 1026919677798596660) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027664488512300269574) (lf 8560262118987189125158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 135805324288199) (lf 3285391)) (node (node (lf 125906229436579) (lf 8412724216084984234060) (lf 125906229436579) (lf 125906229436579)) (lf 1062963875027697860) (lf 13503516619794991923246) (lf 963870384875814966)))) (node (node (node (node (lf 1597573) (lf 1035944469373550603) (lf 1597573) (lf 1597573)) (node (lf 15637733541) (lf 8855446078252865290324) (lf 15637733541) (lf 15637733541)) (lf 13893198023) (lf 132507192074449)) (node (node (lf 647199) (lf 7896161310237346398232) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 7231871349203642138632) (lf 3959857203) (lf 3959857203)) (lf 9076798002144061571270) (lf 3350935)) (node (node (lf 47832447000599) (lf 9150611967044938924060) (lf 47832447000599) (lf 47832447000599)) (node (lf 1564859) (lf 6125039690877872898070) (lf 1564859) (lf 1564859)) (lf 1013431976446263456) (lf 3350935)) (node (node (lf 4228128799) (lf 8412634131997808754742) (lf 4228128799) (lf 4228128799)) (lf 14564253833) (lf 1621357445551800420) (lf 117656804573195))) (node (node (node (lf 10000343173) (lf 1117015861950873696) (lf 10000343173) (lf 10000343173)) (node (lf 90068884478223274941366282) (lf 1035953265466703962) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15101206733) (lf 1859763)) (node (node (lf 9731940489) (lf 8855464059666025971736) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 5682263784414951669772) (lf 134152566751396) (lf 134152566751396)) (lf 14564384981) (lf 3211543)) (node (node (lf 1677910037) (lf 1116987273641672748) (lf 1677910037) (lf 1677910037)) (node (lf 15235326147) (lf 7231889371298733047830) (lf 15235326147) (lf 15235326147)) (lf 8634112179769926238370) (lf 3244369)) (node (node (lf 10805813393) (lf 1035927976699183158) (lf 10805813393) (lf 10805813393)) (lf 1044953874766020744) (lf 58830516477995) (lf 1035911484024225803))) (node (node (node (lf 1122313) (lf 702645110793535512) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 7231754255613330292744) (lf 97318390243469) (lf 97318390243469)) (lf 14430134419) (lf 16712130743)) (node (node (lf 12013707411) (lf 819740900128636956) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 6124994649384040972300) (lf 855784546461073558) (lf 855784546461073558)) (lf 12765570287405265141786) (lf 3162407)) (node (node (lf 119307817394327) (lf 8265060178308352278580) (lf 119307817394327) (lf 119307817394327)) (node (lf 14295867589) (lf 8560262110191096102934) (lf 14295867589) (lf 14295867589)) (lf 61029942616135) (lf 3178857)) (node (node (lf 12013854883) (lf 9150539925943575281722) (lf 12013854883) (lf 12013854883)) (lf 1679437) (lf 15906726061) (lf 1116987274648551468))) (node (node (node (lf 95118293082253) (lf 8855247886883911794712) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 7969669054559328321544) (lf 7449600047) (lf 7449600047)) (lf 52232641470535) (lf 1999084)) (node (node (lf 117108525703317) (lf 8486457122796149047324) (lf 117108525703317) (lf 117108525703317)) (node (lf 1414164371814563866) (lf 7674521155976508391444) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 12913148743045081579550) (lf 3326257)) (node (node (lf 12483518610) (lf 8412724202890844700724) (lf 12483518610) (lf 12483518610)) (node (lf 98531217821735768159698950) (lf 7674737340853250474026) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 127008828350631) (lf 3441009)) (node (node (lf 15369412773) (lf 8855464088253328293964) (lf 15369412773) (lf 15369412773)) (lf 1062963875027648652) (lf 16175194319) (lf 1035927978913873974))))) (node (node (node (node (node (lf 548869) (lf 1035930175722176523) (lf 548869) (lf 548869)) (node (lf 10846928735012479320070) (lf 8265105231896812109908) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 7449747535) (lf 1080995317913796814)) (node (node (lf 918820095555379332) (lf 7896026202248525037592) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369155862660497424) (lf 6125039683181291503624) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 122610110881991) (lf 16510730462)) (node (node (lf 117108525670533) (lf 1035913683048022044) (lf 117108525670533) (lf 117108525670533)) (node (lf 104466155454618) (lf 7969759133148945661972) (lf 104466155454618) (lf 104466155454618)) (lf 1843297) (lf 3277113)) (node (node (lf 88521223397525) (lf 8486529193584326639668) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503843527) (lf 8560262121186212380714) (lf 15503843527) (lf 15503843527)) (lf 9076870068535266394310) (lf 3424627))) (node (node (node (lf 1597587) (lf 1035945571099918422) (lf 1597587) (lf 1597587)) (node (lf 15637815461) (lf 8855473099850629562452) (lf 15637815461) (lf 15637815461)) (lf 16040845519) (lf 1085498367650955440)) (node (node (lf 1695879) (lf 9150539907251877609496) (lf 1695879) (lf 1695879)) (node (lf 12148170899) (lf 8560145008904202862600) (lf 12148170899) (lf 12148170899)) (lf 1777753) (lf 3260681)) (node (node (lf 84023517546408279781031942) (lf 8264952087519248678956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1556656) (lf 6125057705276382412822) (lf 1556656) (lf 1556656)) (lf 6913040483) (lf 3227975)) (node (node (lf 4228112407) (lf 8412670160794827784246) (lf 4228112407) (lf 4228112407)) (lf 15638143173) (lf 15638257893) (lf 819738704125280280))) (node (node (node (lf 13221666949) (lf 1053968765702455398) (lf 13221666949) (lf 13221666949)) (node (lf 128655344107691) (lf 1117024657037197402) (lf 128655344107691) (lf 128655344107691)) (lf 16175079633) (lf 2007253)) (node (node (lf 11879456905) (lf 6715425576528734748700) (lf 11879456905) (lf 11879456905)) (node (lf 3691405351) (lf 6493920523659648335884) (lf 3691405351) (lf 3691405351)) (lf 14564384921) (lf 3162395)) (node (node (lf 48929945346057) (lf 8264961099116549947444) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 7453340372176197894166) (lf 15235375299) (lf 15235375299)) (lf 1603336999258325028) (lf 3277151)) (node (node (lf 15100813457) (lf 8486511180285328752694) (lf 15100813457) (lf 15100813457)) (lf 99740291233317385855918090) (lf 131407411962059) (lf 954848891969896476))) (node (node (node (lf 1188963496839159814) (lf 7822194189957278826520) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1062946280693907596) (lf 5903624711100845686792) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 119311307530389) (lf 16577781943)) (node (node (lf 12013756563) (lf 8855256896282189807644) (lf 12013756563) (lf 12013756563)) (node (lf 3691421721) (lf 7674521151578461880332) (lf 3691421721) (lf 3691421721)) (lf 794709) (lf 3326247)) (node (node (lf 972865490711134356) (lf 8265096207105371308084) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15369543813) (lf 7010510435711887654948) (lf 15369543813) (lf 15369543813)) (lf 108203214782563847118798886) (lf 3391851)) (node (node (lf 1351717) (lf 8855392030659290234956) (lf 1351717) (lf 1351717)) (lf 114912724082885) (lf 15906676909) (lf 1035926879402246196)))) (node (node (node (node (lf 286739) (lf 1035940071326973963) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1035944469373599828) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6375989319) (lf 62129856716849)) (node (node (lf 253969) (lf 8486322012608304431128) (lf 253969) (lf 253969)) (node (lf 11879686289) (lf 7674566185375712411656) (lf 11879686289) (lf 11879686289)) (lf 122609976631495) (lf 135255903944894)) (node (node (lf 7822122132367603810436) (lf 8412724189696705167388) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1564735) (lf 7969903248337021779988) (lf 1564735) (lf 1564735)) (lf 6510223393) (lf 3473723)) (node (node (lf 720662262378037388) (lf 9150620987438333214772) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564253893) (lf 8781623070961850581072) (lf 14564253893) (lf 14564253893)) (lf 9076870068535266164902) (lf 3424633))) (node (node (node (lf 872488965) (lf 123154362794074) (lf 872488965) (lf 872488965)) (node (lf 127555161342116) (lf 9150593984532266614870) (lf 127555161342116) (lf 127555161342116)) (lf 12396716465226540220432) (lf 2023669)) (node (node (lf 5435957261) (lf 1026904284635807768) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 8560181037701221892104) (lf 12550824099) (lf 12550824099)) (lf 66526963769431) (lf 3162383)) (node (node (lf 118209782145171) (lf 819749696221659180) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 7231871356900223533078) (lf 1597507) (lf 1597507)) (lf 15772459235) (lf 3162443)) (node (node (lf 53328528777241) (lf 9150539923744552026166) (lf 53328528777241) (lf 53328528777241)) (lf 14564335753) (lf 16175145189) (lf 963853892201398296))) (node (node (node (lf 188423) (lf 1117019160485757030) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 8855473106447699329120) (lf 26941055131661) (lf 26941055131661)) (lf 1728595) (lf 8121147479)) (node (node (lf 14027202705) (lf 8264952078723155656732) (lf 14027202705) (lf 14027202705)) (node (lf 34638307581975) (lf 7453151215494289850380) (lf 34638307581975) (lf 34638307581975)) (lf 14564368537) (lf 3326235)) (node (node (lf 5972893717) (lf 8855256909476329340980) (lf 5972893717) (lf 5972893717)) (node (lf 11953868503918561476612) (lf 8560145016600784257046) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 130307497435301) (lf 3391845)) (node (node (lf 2885984291) (lf 8486529194683838267446) (lf 2885984291) (lf 2885984291)) (lf 129206375243971) (lf 1071986469458690250) (lf 1026906486007955484))) (node (node (node (lf 106507) (lf 7822230218754297856024) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 6051207670890045292552) (lf 4228259887) (lf 4228259887)) (lf 9002984002601856041108) (lf 1693419988264484952)) (node (node (lf 46732801187861) (lf 8265060165114212745244) (lf 46732801187861) (lf 46732801187861)) (node (lf 171527438237720) (lf 7969759128750899150860) (lf 171527438237720) (lf 171527438237720)) (lf 696349) (lf 3375405)) (node (node (lf 1269787) (lf 9150539922645040398388) (lf 1269787) (lf 1269787)) (node (lf 8412670172895966150788) (lf 8191210143922015158310) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108608643239) (lf 3162479)) (node (node (lf 11611185315) (lf 1035940071327088716) (lf 11611185315) (lf 11611185315)) (lf 130306155323589) (lf 62129856929895) (lf 1116991672695062580)))) (node (node (node (node (lf 1106053) (lf 1008922873824018516) (lf 1106053) (lf 1106053)) (node (lf 1035927981061849222) (lf 8412724220483030745172) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 14027448519) (lf 1657386792259289136)) (node (node (lf 647179) (lf 9150422813661565763608) (lf 647179) (lf 647179)) (node (lf 16174686353) (lf 7305649318299359805448) (lf 16174686353) (lf 16174686353)) (lf 122609976533143) (lf 3252619)) (node (node (lf 7822230220957885309060) (lf 9150593952646429409308) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1432179319744348190) (lf 7674539171474529533974) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 123710025113761) (lf 3244351)) (node (node (lf 87971467526284) (lf 7822338321638029361206) (lf 87971467526284) (lf 87971467526284)) (lf 15638077639) (lf 66527500755045) (lf 3219847))) (node (node (node (lf 4630618117) (lf 1035951068658057312) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1053965465221333082) (lf 1400875) (lf 1400875)) (lf 123709085573325) (lf 2023635)) (node (node (lf 3288604689) (lf 8855446045267516456984) (lf 3288604689) (lf 3288604689)) (node (lf 3557072917) (lf 8191327221019652587528) (lf 3557072917) (lf 3557072917)) (lf 53332287332377) (lf 3293455)) (node (node (lf 963870386017198214) (lf 954857685043019820) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 13356277955) (lf 8191102048734865047574) (lf 13356277955) (lf 13356277955)) (lf 15504007363) (lf 3342667)) (node (node (lf 88521223381137) (lf 9150548930943806783542) (lf 88521223381137) (lf 88521223381137)) (lf 972891882010476680) (lf 2040041) (lf 1008889885857349643))) (node (node (node (lf 1237127) (lf 6715317487938654404632) (lf 1237127) (lf 1237127)) (node (lf 1351104630041640972) (lf 1103463281961631756) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 14295916739) (lf 2040055)) (node (node (lf 1812127763) (lf 9150395794262824747036) (lf 1812127763) (lf 1812127763)) (node (lf 105015642742935) (lf 8559955859918876213260) (lf 105015642742935) (lf 105015642742935)) (lf 9150593986187843240088) (lf 3293473)) (node (node (lf 5972893705) (lf 9150422829054728552500) (lf 5972893705) (lf 5972893705)) (node (lf 15369543875) (lf 7969885235038023893014) (lf 15369543875) (lf 15369543875)) (lf 9003074083391570215076) (lf 3359079)) (node (node (lf 12013838499) (lf 9150620988537844842550) (lf 12013838499) (lf 12013838499)) (lf 128656686547147) (lf 16175177963) (lf 1116978478555529244))) (node (node (node (lf 24740957888517) (lf 8412526029114077249560) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468971) (lf 7231799291609604079624) (lf 7449468971) (lf 7449468971)) (lf 52232775721031) (lf 1121531563521933528)) (node (node (lf 117108525670547) (lf 954848888949997596) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 6124994653782087483412) (lf 34638576050203) (lf 34638576050203)) (lf 53332690001951) (lf 3244337)) (node (node (lf 102814874558611) (lf 1053941275965472820) (lf 102814874558611) (lf 102814874558611)) (node (lf 12027736546106338197510) (lf 7674638261661448142890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 128108608413863) (lf 3309935)) (node (node (lf 12148121765) (lf 8486511192379956658252) (lf 12148121765) (lf 12148121765)) (lf 936861435992506508) (lf 132507192090855) (lf 100064618561590)))) (node (node (node (node (lf 1204359) (lf 1080980467862077524) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 9150593983432754987092) (lf 11879637129) (lf 11879637129)) (lf 14966972619) (lf 132507192074417)) (node (node (lf 647215) (lf 954846689926742040) (lf 647215) (lf 647215)) (node (lf 3959873587) (lf 7305658325498614562824) (lf 3959873587) (lf 3959873587)) (lf 8191327264458147414166) (lf 3482023)) (node (node (lf 84022336846697872777953286) (lf 8855473069064303984668) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564855) (lf 7231844335302459260950) (lf 1564855) (lf 1564855)) (lf 123709958062240) (lf 3547567)) (node (node (lf 6375612447) (lf 9150503894947532996662) (lf 6375612447) (lf 6375612447)) (lf 15637995657) (lf 1621361843598311524) (lf 126452897726475))) (node (node (node (lf 10000375941) (lf 1035953267681312868) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1080989262411497562) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 16174948557) (lf 1728691)) (node (node (lf 10805715085) (lf 9150611964845915668504) (lf 10805715085) (lf 10805715085)) (node (lf 134152566751380) (lf 5903624713299868942348) (lf 134152566751380) (lf 134152566751380)) (lf 119311441764505) (lf 3227927)) (node (node (lf 18143619768329) (lf 7527091336166825705524) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624729795) (lf 7305676347593705472022) (lf 13624729795) (lf 13624729795)) (lf 1876069) (lf 3260753)) (node (node (lf 123705863938193) (lf 1053942375477100598) (lf 123705863938193) (lf 123705863938193)) (lf 1044953874766004360) (lf 1630363545429098570) (lf 1080947482513244184))) (node (node (node (lf 9739988966106397196292) (lf 8412417942723020161048) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 130304007577741) (lf 7453115184498247565320) (lf 130304007577741) (lf 130304007577741)) (lf 963886882651390098) (lf 2023655)) (node (node (lf 14161191059) (lf 8264961085922410414108) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 7010438364923710062604) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 794715) (lf 3211559)) (node (node (lf 119307280507017) (lf 8412634130898297126964) (lf 119307280507017) (lf 119307280507017)) (node (lf 15369609413) (lf 8560009910810986151962) (lf 15369609413) (lf 15369609413)) (lf 61029942616103) (lf 3228009)) (node (node (lf 15235080355) (lf 1008908577555562554) (lf 15235080355) (lf 15235080355)) (lf 44535388921925) (lf 16175177957) (lf 819754097288069172))) (node (node (node (lf 112710479126669) (lf 9150395792063801491480) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450033) (lf 8559964864919107715080) (lf 1450033) (lf 1450033)) (lf 65427317907527) (lf 16577847519)) (node (node (lf 99516071190661) (lf 8855392004271011168284) (lf 99516071190661) (lf 99516071190661)) (node (lf 1414162721943142426) (lf 7969669061156398088212) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 15101321431) (lf 3391797)) (node (node (lf 1286173) (lf 8486511179185817124916) (lf 1286173) (lf 1286173)) (node (lf 13893165251) (lf 7969930282029413957674) (lf 13893165251) (lf 13893165251)) (lf 135805726941383) (lf 3457393)) (node (node (lf 15369281669) (lf 9150611993433217990732) (lf 15369281669) (lf 15369281669)) (lf 1695823) (lf 16040943847) (lf 1035927976698888203))))))
set_option maxRecDepth 524288 in
private def p24709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5634d80148d2b1a5400a405f8162013402f4bff85ee068c13a831097cf01445f34bb181ae013c5ff45538c8a154a160c64905812e6e02c8b9a842f016410b446d8c8e11b2098c057026104de02b81368273015c09c413580ae04d2099c0570265154632285508ab319142ac45558c8a15522abc6450aad11ce323847288df191c237446b8c8e11aa238c64708e10afe32482be8587192416146738c8619ca33bc6430ced2e763248bb0972301645c841b38bca19f202fc1b300bd1c5610185b10465019e28880668ce302fc0438b9d0109196e02b815b02611316262865b0ce11b8616486e08dd701c40d182f704f20744167823f0dd61e5c38a438d80b60e3238bcc110e2d1c6e3a4871a977302cc5dc46e184f201440d186e118a9328616686e48e6f1c7439b46c78f2a1b1a64fc02706dd3276012817c99370e242504c3b987608fa393c15503691ad6028872681431ad405047158e2a315264cc4d30a45325e0678c2a992b033c6104c93818e02a2648c42501511b863708716991f015c0544c8d809a3012645c60f085d322628a84a0990f1c8c350469d809a01d434e8c1c990b1b243924c838c1e0a1a640c43109d210ba630c33518c12fe65fc80a097cf09cc5f34c7f80b602a2607c0cf01511cc63cb87308e4f0b2410746af809a028435787950d42018c0028be885230a4405440438086021a359c0a1181e0482030c0a10d5e1acc3ca878b0d421c9c030800706e931e605086af0d661e543c586a10e4e31e41ba4c3780b202a2033c067186e06d263ec507085931ee0268c79800e018a63bc2cf0dc931d606580a898e711040544c6998d20f6a638c0b308121a5a60ec401009a3072637c04d06ed31b605086af0f2a1ce42174c6b8c120a1a634c0230151319e05f80a898cb013400380608d731ae40504c63809a04fc0904c618b760f2262fc50d174d317661a873c8d2f013434b4c49827e312262dc6af01411a96352878b0dee0a1a62cc04d00cd315e05086af0f2a1a840314be997d208225dcc1450dc91e665dc82868f0b1e643c2862c98a301346284c5585ee0c42629cc350ded2f8e5f1806698a300cc02f4c4f827e02c413686e4989b01340304c17809a00d40304bf38a1a10c2372c04d181a1d243728207001e00145f94c0d809a1aa43618c1697f3303410647198eea1c625fac0a117ea06d2349c01501422fe434946ed8e921bb2625c057091204ca396c71d0e591ac635880a0974f02842188ba70d5d06ce61b81b2847701cc11d470d8f321c32624c04d0162066c0d9811f18221b4a618c0c104ba30c23c7c7910f1d1ade35b80a08dc31e2c3708be6988f07041954c4581b605f2621c2df04320c9a620c32d0eff02fc3bf4c3f819a30f620d80a88dbb02f436e4c3b81422fe437546e98f2a1ba261cc78b0dc130de3698c358f161a92619c13f03652ff602780a1181e049a385c79b0e151a4611e86e90d222ff237ac6eb0dea0a0a356c7970d5930c60208084985f0e7c1174c2d8f2e1baa615c4170151303660686e0985307041964c1f80a2307a604c04301111b7601d80848d3b1cb4050869d0d711a6636e86e50d221a64350872b1811309e35980a08d2f028435786b30d221a5c3508727181330240314c258f161c9a611c6e50e921caa610c4190151307e0e88208983b0cd41bb4c1b866a12041be4c19828a301235fc04f0166051405086af0d661a4434b86a10d7e305e02f8003023d0a1614280a08deb1e5c37a4c15882a02a2609cc0f0141302e60580a098231e2c35f4c0f8d7e30363c586b298171ad45d9811e850b1adc14286fb8d321bea604c00706ed1dfe0c6877e8d771e5435d4c07809e00cc058813f180b017c5f1c0a117c61a82366c7750d99300e0ed824898030ffc0544bef97de1b725ffc1a1023d2ff6379828097f71e5436e46c98f2e1b22391c7950e452fe63cb86b097ef06cc0508bf597c61b42360c6c10eea1b8a5f9c11f00be2fc635d8bef8f2a1a825decbbd01512fb634c86e497d7070429047678f321d9a5f4c6e501421a6435b4be783a2081a5f2c28101421bcc5f1c7950d5d1dfe01f80848d3f1a7c3bf4be183fa0af25efc5fb0d112f76323835d08d52f6e0ee81df0c812f6632b8bd78c8616dc3394bd583862f4e149832c97a301ac1dc4bcf80fe0ff237fc7990dfd2f3632482a1057d2f2e26384a09793075c0154bc78c8e115425f80fd08d91e1e3c3862c978b195c3444bc3819a0cb25e0c1c10a450c261838309055e0912380c7910e010a6614c80a88a7b0094013853c977f078c1224bbd837a01fc0c94bbb8c6219f2502c5e506d20fd2501c30b03aa0912500c31d060d27fe24b848f01d5128e19f84a293fb107419f83da857b192415e49fb93f627f42ca859b140527f65028597140127ee4ff89fd0b3227ea5dcc6dd0f2a1bca389c7950e252ede05281c8976b1ca45d9c7750d8115d62b685750c812ec615182bc975f198428241d9814e00aa0ebc1d703b219025d6c41f07b52eae21380a88cf3134433c4ba98c8619e233ac6430cae19d25d3c7950e71128e20e83d2893f128c31b849e83eb08040fa802a974b18cc33e4ba383b6090a5d0c78d0e9f1e643a74b9f8c662e762f4867c9737160c5c84b9981be03a40c84b97887211240544b9581d205ea5c9c45708b200aa5c8c1db042d) (q (ReplayFast.packedGroup 6 0xb345b74d5d838a0cb26adc4cf08d9356620685f30e921ada3b5c5290a891c3e3b5870e9a17102468541e385160cb20f0c1e103c619026abc07304d61ada6aac0cf0899354e20683350aca0df26a8c56506f5353e06b86b29a9b01d4205876e9a9709e40d58c2681ff03fc1614d498a1213ea6a3c30302f1351612d8d4383aa090a69dc0571a7535061f083df159534fe34f879299eb33d41ba414795a6051c55d4d3d8baa176c1e94d3b80b6127a69cc4250d0d34de06680bf15a1341e2018d0706f51bd62dd86f49a6b01140894d338b06085a698c5db0ba134be06a80d7157934b6073817c8d67013c3594d2b809200aa11ec26b039e093411e4d29882215741bb4d2781c204e2609c19b18260492692c3030485097e12f80c181820222691c31b05520c12690c083032d347668e832c909307144244d1d992a148a689c5270a8934460fb82bc90a303ec15f411782060afa088c11700320442426c5d70cf92126291851f192a0cb2420c0c3011120e60e2852290631324236482985460afa40ec6690949189614a8624901f0d8c23947ff83fa0b0a3f4c06d02d910fe2f08295087d1f6e264846a8fa70da42ab479f8c9219f23b6c52f0b9d1d160e083288e7701b41df461b852a0cb22f1c7210e7517160fb8b9c8b87041c23844538a6614c4015406f906201bc3a2876b0b8621242e288410c8a19f42f284e3101d0bf6317867c80df01bc40e84e11061095e0e380a880df0bf4323825705fa344c41c84530c8e01bc34385fd0f3e06fc290861b0cf906fe0df80a880df18e432382fd00de095e3e9867d0bc213c4407406f8c8e01bc039867d0bbe178c68888410fb61db4378825703ce07a43f487bd82120b0217ecd131072114c17e88310b87138c270880f103a13762ed8ce888a701c403a84f309fe20c4414845309b90bf64248d23101e2134689883905fa18dc317864b0cc2198c32b88290ffe214441884e10f7a207217ec84900ea01cc34586870bda170c17e876c8f7b34843de878d0ece3472691c4e3106134862cd88410992347e1b1846a8f7b19bc25384b305d211b43de81030fd134762e281b310811c46264851a85fb1c4417e48078a5e154a17ec07100e60c3c17e88069a370a8c1824807863a201a2e2c07500e6171268cc78f0ed1345e14583269a2b2e740f882449a27137c4184d1180ea01cc2ef85d7108221242e2c5290b89343e028872b184a2fb4613800b0411343603a840d0edd18b62b3875b0c591ab6356872495e302d405680b315e1342e19a8d0986ee341e6438062972b108c2478b95037e1412682c0cd1841340e02784810f0e2ed40934d0184de0c4267fc03519fb02cc0314cfb8a6a173a67cc6b70e360c4267bc03506ee33d66438c4c99e7038432d4cf18596047a677c0e7054605e2057c19d00bd01ee0988139091205b201bc0af006e0f9403d4ced8cda168265ec5d919791bd612681cf0de915fe2bc857f0c8133ae3bf818d007e097c12e8cd319d3191c33e4343898213fc28d434186860d0432043ef87de19f2673c72d06e930ee039827505ee30ea672cbef0411338e0e68c5117de081a670c2a10579337e211838c99bb198427f868a99b71aac3a1843099b3176c2e94cd78c061a1a66ac5e10cf9334e087811701ba0af2668c4bd08aa2f72667c51108593336198837499971a8462c4cc981b204e2663c057187933161048cc380260dda660c2c5041932fe136855f0c1a17c265ec52f0ba50bbe1778be699770b345d846238c4619f265cc0ab18b132de1ee8350996b12040934cb38df60a1a658c55b071932be20b838c8c53036409842ef8dc61c1c1774447888e18a221fc43f0c511bd613586f5047932b62ed867c9957009407182bf040532a61af85e517761542653c6bb176132963698ca3986a316264bc4030edd1a46039824d0d2131c60a68c4c98df2fc46264691839e1a4219dc33d06761902130c04104c20fcc0444c63989a2fc45d84c618cc213fc3434c5b827e2ec262acbed0d52018a338c03f031a19c2627c13b18b10b7616e863905c9308e6118376983719b41784c07986a018a033c04d00cd1a46135869097d301445f44bf980a22fe25f9c07518e11a76204869c8d33014c34c479b8336301a3cbc0b508591e562028bf28f2309bc143478b80ea31823c4c41309f91e1e2058c1a8f07016c64b47818336318a3bcc19b189d1dde2018c6e8cf3190c33c4063809a018a032c04d00c9081e028820680f701bc03d423d80e608f20b9c07102e505d6038817486f3014c1bc437780a60dda1e2c07507890dd6029837486fb014c1be437b80a60dea105c0510415083e028820e84130144104420d80a20832093c04f024d048602781208247013c0914125809e049208fc04f023d0f0e03a83c2878f01d41e3423f80e608fa1e4c0750791131632184c48eeb1e443c347598f221d623a8c7910ea11a563c586948ebf1e2c3af476f8f2a316a397c7950edd1c7e3ca872e8e231c7c38847038e3e1c0a378c71f0de11dae3c0876a8eb71e043ad47538f021d4a34dc79b0d351d963cd87648eaf1e6c3ab471d8e3a1de23b1c71d0ec51d2e38e874a8e871c743a147498e921dda3b0c7490ec11c263a487088e8f1dd43a347078eea1c1a36ac7750da91c863cb87208db71e5c36d462d8f1218b234dc7830c59) (ReplayFast.packedGroup 6 0x11740154df585d226b26f9c5991acd2d4e1af8b529be303840bd4def8b36184a6f6c4df12f5375e0fc85589b7f0a2c0fc82689b6f1174320481d88ba04bc40e4da5817631b2664ccc902d53656321867c9aff14b42d285529af70ba44e249c985d22722609c04f182535e63c6866e9aa306b41924d4b851609a26a4c2e911c1341e32b868a9a070ba4473478f8f1e19ba44ec4af113933c641082e90fe5337605a8d7e9877068c61d4067816a019a655c0d91955320e05a8dde815f05440574c65816a31925dfc0bb19052ee60288d4a970b10146a44b83816a341a5c0c1a91a052dfe1368bb88d3b02d434e4b7d834a35e25bdc4111aa12de60d38cf08f2b02e43ca4b77816e1e423c5c4090f151e260d587888f0f014c3c34b6b8802375a5b1c5951a251db62ec876c968317245df4b0582ba2eda576c5650d312a962da83b89057132429148278c72280216fc2a905bd209625e846a8c2b0c7c6bd406180c200040068cf48a871984344404b809601645b5805716820154552814507db0b34172cd910f4d03563b7800d06e9012e02582e500b6015c6db8d3b014e01541db813b16fa01645b580d50ac22e0c2b28b850ab62d0455285b50d0a181c5bc8cdd1b6209e416781a71b961b9466c80ad07da2bb2025c05b16fa015c5a082e5027601645b580d50aca2e1402a8aa50a8602cc136804b17021a146df8b788a87016c02a83b706962df402b8b4116fe11ec02c8b6b01aa15845c18565170a158c5bb861f105618543bd874f0b62150c41242e5899e134c26382e51046139c40a42e589a6133c02d8b7d00b22dac06a8565170a015c5a0848117021a1433f8b79059e0b943f984e70ff1035606a882700ae2d0402a8aa5028a3682413cd9501aa2dec5c1859b00aa016402b8b41154a08cc0a282950f7d035602a805b104e2df402c8b6b00ae2d04552813b059a0354582816116c602c40cd8ca1181a027c5f68d099a12082a6cacda516f601645b580571682016c1668d950ff6199c1718deb8c7a16326cacb7b0cbe36526d3c52f0bb2154a6d2c82700ae2d0402a8aa5028a1eec26784d31b4d2dee413805b16fa01645b58057168201545bd8aa4904f016c5be805916d6015c5a0805516fe0ef46d2847b0b5a213c4138d3b1bd6206c25a84ff106d34f669e85d09bd7368c3348de3859a1ff25bdc3a716f631c61988035059a378c350872317f60ddc04f820c81ab0b340a280d5006231c408f809b011e08345f78c4c98e300c43618bb317da1a9c106809118e137a631f82e29bcf0a8c1834cc9826e33240b64de58842172c30346999a121a626f1c14500c935d60e88d7494cb138427784ed11d9227e42d84e109da226242dc89f09ca216a0a7c14f14c93786185825b1405377e28884309bbb027c04e82070d8204926edc1cd04f2081a6ecc5390055375e19983df078537560ed82449ba705440588c4c86a300e42a083509ba3162c2c382db0cca04e26e7c1d3042d2e9e0dc832894d718445d3469394d6051457f40d780e2035c0d08692896312b425884b3143d37366e68817095e20526e6c4b50956208a6e5c0a70146016c02a8023002e16c42da836f089a0eda6d0cbd90f8136062b28d809aaf029c2f08da08c6718cc31784a48a27144c282423b84761bb46ab4dc9835212040904dc78aa218ec2384d8b8ac209b405b8d0f06fa00340098d8a9b8b0b3c3bc4dc3839a081a3cec63f0c721292025c40f009606a4240879d016609b43b786b30d42000c6264dc183a22fa260fc273183d36fe0d38c769b7b050c0cd81b49567007c00b86490c8e044a530cab307c629826ddc729184a2ecc6138009024136e629685529b6f18ec31a84a09b6b149c2a1458f84f231da2c5c58f0c6a162a6d9c6bb023d353e0d08d4e9b6319846d14daf8fba1fbc0f488449a13004c0028d089b5b00d462683510e421a8a6cdc05700aa366a6d5c109039136a6350872306e919ce32b86729b4f206c27388369b4b016c02a85b7077933de1988cf69b47016c02b8455094136862ed86069b3f05245364d9b95ea366c0a58d9d828229926cdc05715ea0154533ca6d027a299a57ac151029a051457a4d99841e1b040934d978cba19ca195c31d06552c8e02c805705420b8a547c05700aa2c8c53d8141151d2c8e0a881451645365602d80591b2714b42c64d9180b2015c6c7c31f05b907b60e687250e561b6c5f6876103da082c174859e98cb1a9c3948c6506e936362e585cd0b0d34060ce8d009b1709b45f44ca1828a328234cc6990411362631d863f03c9361e07380dd0321361612482a9060d360e0e68d8184f608226bfc42d180f301c39e4d7d86720f4a5fbc19d17ed35ee33186889af3136c0ba4d77809e06a435b4347868e19026bac273041d35ce0728493027135c60d381268aaf0db402285568887071c2214c45832631140cb4d6f8842171c1a383d48887110c290486590ca01e442b4d6d911e165c4464d6b8bf635a632f86869acf19343374caf877632bc1df4d658a52150a6b1c663063e1a2a6b0c193032200fc0444b538a5a2d4a2dfc5ef0a5616fa133c5e90106099a6afc35706ce00aa64fc019193d196632c867299cb07dc1314bdf99ca018a5b3c2cb16cd2dbe0e2832896a716942a84ae78cbe2f7a570cb5315ce0f7c5704b5387c20f8c5a94b4d969a))) (q (ReplayFast.packedGroup 6 0xbac43e42378ed208dc3238455053508de3b48e09046e3aa450948738a4e165c6b38ba10a891da668a82370ed2129c45480fd1d091da6754823710e60c7472b89b11bf238a40f482e90e02165c2cd89bd15ce2702346c4e7141d08de26f8a1f098a3aa411b897b0d1a38244e1468d88ea0b9c737429b863a19845a08542846f3aa42628a1f148a14a45168833127a3abc0f48a01063a395c6938305138608dc6ea829b048a38443b481d5037206f42e088b3015217b408e868d0d122c9c211865f165615945214eaf898a25ea754ce931a2926c63278651136122a625784bb115138ae0f881fb0055384618183288fd3131c3f44d15904e22ac50f8a251a2a25f41748e571389289641388ab0c85287e45584c5104e29342738a24915722ac3ba8a1f1c2234547048e2a9277138449d4e2b89c238ac7124e9785d2260a708ca1f11561dd468a89671c12384250fc775098a38bc50f477589ce1dd2683c06d07751dd645587751a2a3824509c5ab05d2341a11dc26b047524de05d860f04e20a12455ce57115624dc5098e9705d23a9e27089b89d2f24dc72b88ab1a2a284c18e8ba7928e2e9c74b4a13898a38ba49bc8ab1cae131450f89a51a2a0ba44b348ab89ce395c18e8d150eea16ac7578a110c9e12bc45581e90e02137c2cb859b141e2b9c50948ab89be24da3bac4c51d4d1c063378ba10ed5195625c84ab1155113e2708a3282ef00940bb429b8536195422787008cab0a6c32a87749a0f139c71d4bc589ce24e232bc5290b8116ce3788754898b16cc2628656941b139c754464389ce137c50645ab89ce137c4b244c5863a341c5e286430cfa178426285ab0c0d341e5e284271a0d3b161ae8e689d8710841a383da98e710d46394ec180b632422d9c643104e195c26285b31d7f17ac33e4d1b86820e3268ac31d1a2a346a75ec2eb11493aee22d8dfe9d73107c1eb4eb783fa155275ac41507ad3ace1b3855492b3139c27489589d63107c1ea4eaf85d22682413c1b3104e278a439c31d1cae21cc4a24ead8a5a1552701c3891c05388e0dc861a9417177c2ac49e39c46278a439c2eb174e21ca0cac191032a02fc04449e393c613a426f89e093c7278c2718a0a9d5707fc2ac4ea989be284a753c4df1429059e0dc81911a4e059a752cd2702d53a8e02b805502d13a8617487f89d3f0c6c09982dc9d07015402c82329cf71f8c73d46578cae0c7473a8e8317893a764a28e9b85d621ca74cc9471d2f0bac43a4e958a5617bc2e049438ca2193c4a14e9382120afa747ce8f10f93a4643c82eb12953a3e175894e9d13015402d80a3014e3a22746ce8d10ea12cc4b84e8d897612bc4384e8b9d0e25ca744c44d07713a1e27484df12b53a1618e846d0c6e39e673c8e749d07109c2824e7b9cee00ac0bbc1770615209e1b188269cef0abc158802a9caf0aa419086631cad209e41384711cb30c7472c8308904f39ec73b88269c6b27f471a4827904e39d273bce7708e2061c740c31d065139fe27484df1131170e27484df13310fee2e183fa9cf70c7422a8e7a86130c741844e7d8c9e19444d94e7b8c6e39e628284270d112d061828b410c8139de31b8e75863a1a2a448c2e905da2242739c33907a939c617389cc9cc30ba4730482588aa2092737c8b3178e28b2736c2e7116539ae26686749cd303f426784729ccf0c6c16f4b538bca2d4a0d9c6450365222617688889ccb0b9c45c4e639372138c4cd4e6185da222a704c31b1a4619a470446598b56196272fce5f1423139c26f8a109cbf38cc50d4e5d82c20ca272dc18702f526064c084df12ed38d609884a4947713ac71a49f99476138c26f89f8947728ec27489f28c5718ac15c4e59830e0ca272bce090609395652084df1499245e72a8a3b09ca245a72ac4df09d624324b9c95d09c625ca185c245061525d64ba84df12f9233e72a88cf09ca25ca72ac4df09d62332729c2e91ca30bb44464e4f85d2271426f89ba99ab191c66a4e45974219ba3a8c4f112c11c063808751057239142a3499f85ce267a471c2e911c5393617482ed10ad392e174899a9c9313ac3eb4e478a6607cc2a94e45869603b42384e43930a13ac46b4e419c8223d427489169c8313c427589f893eb27d427484eb11e127d64fa84f1121d1d6616487690eb2159a71fce3f12ba13c44674e3f89d213ac464495f92be13c44684e3d942a137c50f4e3b9346137c4d24939926e137c49c49e989c627a271cc99709c6268a47cce3909be139447c4e39941613ac47b430d85520c32718c4ef1c6138de17588769c6b137c4844e3389c2139c51b4e3189c2139c4814e2f89c2139c51d4e2d85d224c2715c2e9137138a6174892e9c4f01b41de4e2589c2139c4b94e2389c213b427389ea9c4305ec01282448c5f18bc318858693cb13c44f24e1f92b213c44654e1d89e2256270dc58b043e0ee270cc7610e55135626a86749c2f13b449f4e158536194c34d4e138c9a252a708c2e91349383e14a83269c1b199c1714e0b85d2237a704cdd505bd381e32b8686868f0d141a34e059c0a381c47584e911f1381e27584f113c5381627684e709de23ba6b3c5971acd380e33285869c030c043204dff8cc2190268cc5bf1a3237ca2e1c3db082a0ff21b5c36b0b8537ee0118dfa9bfb116c0154dfb814e0f6a6fcc2e9137d164632f85909bef) (q (ReplayFast.packedGroup 6 0xdce0b08562858f058441b805b00b211443fc83730b5a32720b0c5691b221fe4163805900aa05841184569858e2f6441e805900aa165c41a85690fc607f411845699b221fe4228cbd905d220f21b9c05900ae18f431a82e2858f33d41638031023a1ed45ec883d05d21f8c5098b3b05850b1e2c9816183ce00c45ec883d0c9e0b3417487e303fa20d429385450e9a1d4c3ab87930ad211ec6b3403186e6129c5ec883d00621ed417582ed0ff21f8c1508b2319c22f8433381e7106a21cc41b403197b220f402c80570c421f341b9803115c605845e687f905920b1c3ff82c3057e20d40f386390c7a2bec2c984510ac716b441b445186e600c45ec883d0c9e158c689874d099e1a6c228881695f72f6441e805b00b2015c02a82330b1a0c8c41b8597169d2b8e02b805515c51f361b98bd9107a015c02a8cf505d21f8c3e68ae3996e058a3e6c0a300b6015c00f801702c206e457d882905861f340bc81f7162a02140c08ae2996f03ec59dc10315ef1f3427788168c431f8c174862086e72f6441e805900ae0dcc3da82eb0c43363c3fc437380ae01540b5816906e6205c31080fb09de1f32310c01f002e06e408a437380ae01540b48bd90c4220f2018c47517b220f402c80571b5600c457b8373166a3734310c1030fc60ba467a437380b2015c0188af71b5604ec02d8b3100aa29c42678161102e2c740588c590d561d0c31085ad0b620eb41d38837106a2ccc5978373069a1e5a310c05700aa016453880b118b21aac3a1805b16622ce411986211666100c276842c8c43015c02a805914e23164350872300b62cc45ec883d014e0e8459783311a522cec310883b1aaa166c1ee8dac8063016402b8dab0276016c598805514e22f6441e80a701da00c40b484cf00ca205c35086a30e461c846dd8b390466376c1d08b2f066234a459d8621107635542cd8cb69bb7016402b805514e200c402d8b311666100c2768cdc9b7736ac02b805501da05a4267881700b229c4018805b166216b42d883ad074e20dc41a8b33165e0dcc1a68cdc9b57015c02c8bd9107a11d43da84b3166a135c3da805700aa01645388bd9107a028c0a6815105da2bdc58e8dab0fc5365e2db8d969ab31fe43338b2299eb36443fc4c6583c236125dfc271177d2dfe1668b7e887f16d421f48f99c6223e23e9c5e50fa5308e03a8d589817013c60549bf809e36ea4d5c2c91bb51e4613786b70df61e42472c565184636023c0c13f18ca2ecc3c08011000633d2415c389098e0ef2400c8e5100226fc41589aa937f13844df4e119a7e3822400c801172d382632784b30cdd37f6630841b0152033c1964df98aa2391c6af4dd9854e0afa6dbc5fd015123960e088e509ca26fa6bdc6370c7203aa05ec0bd0111356e298835b0aa1353e36486a29a6b16043204d238382065a64ec6670b192da60de832c95df11640be4aeb832e064c06d8d34808f011c089420188b60d2207ac20101e9095611c825484a73274121424f849e09341298aee849f2bac1278b688d271a4c0a6813d14f93456070813099ab0ce40154c99824200243b74c69884a129261dc34507a52e9e02b80e51bfa04e25a0c63f057d07d62408d4e81eb07d452680f49657199c522864095cf1d942e04aaf81ca190207ac0f5057d29fe3348db694a703d40154a4d854a0a9c0154a4585560ab40154a2594fe12045574a1f831203840b143f981060fe2509c0fb0585283e159864080c3014c03040dd81ba037c32049f983a230ea0dfc1bf015201f462249e98bba19f24dec0170046015402d836f0775263609884a092eb349c0c849738b2e166c4c6493d9166138c44d48b58376148a455c42118d1209e21e83b68eeb138427689988b6738ac15e44c580da134c1df42598b6609621b5c36b09c227a21b5ca1509da27ca154c167046f07047404177887a32620b3c167104e08dc2628a4d055234540b38827046e13145268ea912fa05dc5e382ed116905de4138167098a08dc5268ea912fa34540bb82e9138a348c6ea836a8db30ba44be42a985460aa46bd897c85630bac45a423785620aa4151823702ce209c72789748563059c41384df0562395c4dd42b1846e059c41382b105d225d21b5ce670c6e1dd474f42b19d262892157c2af1ca22522157c2e91c6d08de4138167098a39520b3c2af056222ac11b8167055218e436c8bc71cc10abe0b382a3046e22ac157863f1cb225cc238836b06b239ea158c4c5046e059c15189850c7e22ac15489cd107a0ac415789f906d600ac1ac847101fa39923bac0fd1ab508de0b382a9046e26f449e877505d233442e1493d82ce0a8c1548237137a24f45e384df1d3924f649e816694033ae471a49c985d20bb444249bd82ce18e436c493d854616aa11bc4c502ce0a8c1548a1f0c7e37b415882af046d1b6618e8e78846f137c4fc883313860dac015835908e203f473641678db208dc0b384c514a6395c4e4416782ce382468a8167178e24f411b8e610db1059e49e82371a2a1b6472b8e2d03d20ba40b3859b1396335473141679cfa1c0473084a701fa059a49ec6d9046e131468a8e57139a27e4173893c936314dc6ec493d9d8a22e229cc53904221632454ce2512cd1b6636c82371a2a3a4c18e8e57174d1da61ac84708db308dc26289851d26287a11bc4df046d11563a186d88537) (ReplayFast.packedGroup 6 0x74456282450492092c1818283157a1bdc6128c351a52018c5668a590be22b5420981a5060117c602d8423100e02a456880c5080e24dc0cc8abe861718341368cbf080e104c5688ad50616001440386a514b10c2e306855f04da1e64104430184da01445f486b7050a072c0e8874904962b142f88d25048616e4180830a98bb157c3578c5c8e8302745688eaf159a0cfc20e860d09460f6c1ee85b9085e32fc3a4874097bf03445d546af8002002c5ef43eb8ab6108c02d8583158609b468280a915a2031452c857907d62b3a2bcc07508021aba1f5c0c514b2160c561855b14ae1a14564857915760fac1678acb1c5a2fbc67f457987060e242bc855b00b635cc1628e2d17f61a8462c8063027600b409980e516553b265bf8aba9d8f316452c43eb8946295c1f5867c9ae704e46b980e30afd31de55d814718ed37c655e81971be135f62018ec70ee21cbc612873906ee2bec19883dd1afa2b2a763c2710c1e100c2f94eb9838604c2636c00d04e2183c05d840300a61ae4636874309d210c2757cbbf0aba09c430784030de61cbc2f94ea9958e09c430780bb1d522b5c6598c7b8e561aa463d8d289d5309c405d8e251586183c10e8ac100661a9635280629b3f088c1148ac30ff22b02644c60b0c1a2b443c18ac6964b101c05a860f19b6316224ac2d71722395c601448b9912129203ec07d032d120e24584830c81123e247849517b52a466cf8a91028a2c926cfc1571b3d30ce0588c329d43373c11a4d6d9ada225274fc49b0c812c7e10c8324961b05440a28b1e87c73a7c58683e315a13a7e1f283df159d3a761378af6980f02d46038c569d2704fc0924e85833611ec0924ddf8806377a5a6c4071699315e1ef8c5698bb09ec3574b4d816a10c462e8c4c95eb1acc4df8a6780220dd2171c2e31699052e57a814b14cd38d61af8e34904b0d8c4124ae78992203a377c6390c7a161a33bc25504722b9c377465d8cba19da6dfc5e71b7d39f631e85549bd718e46f54541958215045654c858f0e32145be4e578cbe14d472b4a8d82822a32159c029004e0aca6b2c5e50aa128ee7228d64946f13ac27388fa922728ec48984e5146d39ee286819f036939e61e685ce98a7314c5df4ba185d2273a4e4c425191d26265d08b629183165c46040ef81de27224c3cbf1024525ce4b989870b322622634cc690d0d39ce0e6820a9cdf070428f496985d225a21f8cc8700c9010e1f88042944f04c401282169447288c2cb8a269cdb06e40b642ff84720bfa1a2c34507b5399e06e802a9a2f0c7c68b4e65863a0c9a72cc30f05f1395e2ff85869cab179c2a94e5186d211aa4c5c31f1ac61854194832712ab109c63a45898cbe17fc2c449299252255411c898a9c9f02cc3088d8e9b5b36b462840bd8b36246201dc03b0179392630f8de49c6b17942ac4e31859238b2518ca31118612b45144e2d84f20832714c561196d38962088aec815b02b40314dfd8c0e109c3454ddb8a36033428f4b5f843e3682472cacb15862b340c1c411039a0cc44724181830606045af4a7d828205440aa8a7c9b9b03740864dbb83c2090a6bec41f1af936b662982809aa30c3c6a84dab882a39ca17dc29f05f53676174887c8297052c0d68af51b39368e6cd87a09b430b5c1924691958e2b043488ac49b1f09ac1434d6785922c9a2b4c2cd0ad13566070813299eb107419f838c99e3157c6c186e70ec616720f6c56103da0dda65bcd0f06ee32d6006801317d10b1e2ec82c69953104c2fa4c9d81b204d2645c1c509fe37f428e4c57880210ba079ca4d005603cc15f482b80da20aa5e5c103099e11ba5b9cdcf04652db610982dc967716b411a417b81b605ea59bc04919a92bee05d8c8a95ef013462b435187be0d42571c2cd17cd284e2078ccc90e711ec66648078192015461047e188120cd41ba47cd835232d22e8c5d90b62201a163c52f0ba1059631080310fc21f3416381651c911f0e19181628e2b016402a801700421c5411642c78f861f34310803105d236440b282c6907b0d741db47cd8fc21f0c0188d910f991f8626a862082cb015c02a81648f8720ec3f086210062015c02a84cf02d203f427587c29077139c0184621907618846c887de8c4320ec3d282eb0c4120ee6c8878f10760b9c6d0483b97b2201241bcca91d1120d60568d0a905f1a9c626482385ce201240bc27906211fe620881cd11c91f8e27387f28f9b139c67847c789ce13ac3e347b589be13ac3e54165837203f426781648f1f0ba417687a68efb16e43034757900610ac3f8469b83ce09fc116462197b21fba2b4c2cb16d9158e42a842b102512fe26f883285c70b2c1648b36858f13ac3e2403197b220f40188823097e1f8c16386691d410b1e5ec883d058e12fc3f1863f00b2015c1718ea0858f12fc3f180311046016c02b84a1058e205c270882e897f2f6441e80311046016c02b83730ff20bac3da8563097e18fc5e544bf97b220f4018882306e61fe417584bf0f69158e5ec883d0062208c1b987f905d61ed431c84bf822e214457b4451897a368a1b9c66916450b1e018882317b220f425f82ed0f69058602c8055052a16d41194031858e1f8c0b088371ab20b1c3f1805900aa00c41b9823103fa20d4119827f02c220dc02d858b0bda2f6441e864f059a0a5441d859b1bde2dcc3be847b0f1d)))) (q (q (ReplayFast.packedGroup 6 0x296409f819b00e601340678ad101561e042408c5115aa1a8461a876f1de209dc56481df8d0a2b620eec0ab018e29640678ad101962afc7848ac303ba077c014813f014a295c1c6848315a6314428886a70daa36f2785ca570802100c2028acf159a2b542478cf49e13066c1398ca09e0f04ec09f813115753c0e135824d1b59304e23a8481182520760d481a5033e2aec55e8abf19e613dc52c411994ae009407381190c8229fc33282168233034c012811908ea016431a857b042e0b14781812317661a9c782868510393c1621280a91d8f01ac0558ec69e072aec0a48141028a2b4c55f8a591dd6031464884a49e031c8c35d8f01058a0b5c55d814502493c065cd8b91159a3bfe2ad837a98bf101462f4ef981562b4469b80c9072a2afc52c8ad302a6316277bcca115851b062dc82488023004400981210d820822766c7290e562ecc5f68121001e082264cc73d0e72304464c4c9380aa324a652c2c505ae3b3455d4315858a0bcc1908315159104a656a8ef908ee2b4c0ae8abf033e2fec5f782c502760134055812915920b5c5618c590d4e1b54652876f0016081a652c19f015602940518c0f1dee2b42094c19f0e262fbc09482c5027601340558efd1de62b1c0678ad10a1a32940da4efd80e202540008abd0622017c1798efb82fe05e277ccad517de1c8c0e18abf00ba05b409d80ab06ea001c1988c4d15961a9c36a8ef907422b4277cc19f02763bde28681b4990f0174065816317de04b40b6813b019e2b440558ef5071e2b346438c1c9deb033c56880cb157e02ac0528acb1a82305c3558743085a141c286850515a93bce0ce826f0edd3b0e1bb8c87990e3162695c2d715920b5416d8bef0252015c09d82c514ae108405480ab1a562b4c0ae8abf17ee2b142e58ec297ef0674039827501422fdc38c817f17fe0c4455e82f302f13bc60398275184d34ae055842100ba04ec253816d01962b1c1378eef0d4e1aa438386fb18360a1c56b86090ae63794303821d0b721a425f7c057025a01a45f7816d07d62b4461f8ad90826341456a43eb812602742018401080a101c5668acf15aa2b6467a895507d62b1a5f7c06914b2024c04f812d02760b146958ad1080610042038acd159e2b641c78cf51596156c2c18c1717de2b0a695c3ff025a0e54566840f0a262b525f7cbef0419303e1368c0f158d01a60348ad107321e64566406980ae10142038ad515b201a45d5433b867634aa777c05914ae31446268ac1005a074c01a802b06762b2a776c13b02ae312c5694edb86ee158476d4eeb80aa03141ce83af159a2b441d98ad717563b620afc19b03322aec55e815f09123562667c0b9035a014c200807504562b1c74e8ccf184e066c0cc8df115753ba6569815f18953a1616b8ac2999f3a7461287e108ea30e4667819d033606645648abb157a349c16282d71586370c1148ac0999f3a740298075080202e43b78739076602e42008ad31d0a333a74ec26d1dd13a161d58d4089ef014c56380bb0066018c350872317f613dc561826d039a32fc1038ad9058a109c2108ad5159e35343f081a9034a11d455d8d27157913de56380bb0066018c35587430d421c8c1ff84f70ab63aa456c842708422b5456780750fc211d4240847715762b4c0ae8a271ab20b5c55e8ac903463a7227bc3ff01763074567842115b2183c27b84309bbb00cc6854c1382722aea533c40715b1201e5338ac30292201c609809f04d609bc1388ac515922b640ed87e106f62b3c2ad85cb042e0c84601480780b21ca43968bb30d563a140918125157e000c04781a9189a2b5452c80c50446201c5d58ad71db22b42609ca67158605246098a590166314435086bb02460494008809d06e9304e0a48ddd080602ec1ba800d18262afc111865d15ad37765688ddd0f33103c3cc8ad49bbb33341d28aca94cf052413682cd039a370c6ee86e30dce2ecc3968a6702453ba61118ac29dcf16e411e8ac49b3f367c1d5833115953b961158ac69dc73b8c7738ee515753b9e23d85e29dcb03146474ee3884e2b5423b85e387662b4a1a8c3311db207b456380bb0c223b842108acf18ae178c1a84ee1818a01540544edf816a018a76ec26f15913b46768837683db197456983a915960cc420182251582150401c81ed1db7087c5614ed98cba2b4c1d48acb06622b64757860b158e0894769465d818a015476c8335159e1974676c421015128c66478aba8cbb129c2c9840306e22b64757855d158e19b4676837b08ea11ec55d815b026e04cc32e821f01ca11b42c58a3099db182c2ae8cec9db33b6456c855d1a52182c676c72b0ec233b276cc0c508063b641ba847b08ee2aec56a8427191d3b6606280550152309439e872b17da100c2138ad50a123b5456382251582087c56189ab1daf0c8c5644ed5817618442184d7d87662b5a636cad307522b2a27bc4110eee30741bd8c6d159e13dc6be8ad49da715742a08d291da338642ce4733866a1e2c3998c251a513b3e20f83449d9b05045d84be980a21ae45f4873700260f226e0c0731b8136ae1d88ad70c1a159420883af15a619b42d0875d0e462fec6d54bbf9d961bdc5df4ecb8aca10446128c391b570ddc6b9c0131b0132fe05d827b1c4924de56583e71b551e66201880715a11a964fe8ace8be318342af826d00a2072c0058013000a) (q (ReplayFast.packedGroup 6 0xcc5604a1388ee284c27d8cf18e8e1ca2676c145157532ce240837a99231a8435d8b789903104c111821f15ae2b1c138860d016e32cc6bb4c6d85962b2258fca59159209bc0588b1f158200cc6d6824b049a2b140ed8b9b17220914566855b0b96342c5674c2f8c1a0a1a58fc1ad163d2e9e13d83ff0be50fc62ae83f106f52bc6212838c902309dc56c826b158e07ac0ee4495813e024402c8335092a156c5c882171b9e2b140128ac104d600cc56380630d421c8c1ba847502722aec24081dd17562b5224ac091092a20445634495866a027c1bb872d0d560dc4048859314ae09ac6858c59158a00b40ed8b910b0215ec0a28abb092a2e9c70049c98122033c61b8783083610545668ad9159e157410f8a59102308646ee8ac0900f158468447638196323a3afc40300663b7c3558743016a1d7c56c860b19011d7e20180331dbe1a843918421084e2b3c56a8335183a1f8423b848108ea2b4c55d855b00663b7c35386d50d421c7c363875f02ba1cfc55f475f8266289c6ac80d305ae2af456481a309b60f0e0b984f107851cfe05a873e8ebb10a41118221043a15cc52c8ac715e22b04019872f159a3b7c35086a70d521ba438987230daa1bec00a84f7084e2afc56a873f82a239ea00aca5915e22b1c30385b9047a2b145c88de5058a2b3c3f0801515760b5c564826f06260a04179824b1745005623a8ac700b200542408ad315aa02a4282851501a11cbe019857308520e442d08acb0b723b7c35086e90e3e08f45628de5159e0f8c200833307891c16305860f15ae168e1108ac68b431094303459f95960cc4769430b843e088c5638eaf15ad07b60f68ad90aba35f20f6c59f158607b4201806b0b3e2b0c0078abf00aa0c2c39f8bab04462b5456b850d1da9167e0078abf00aa16842b2856115b22b5c6678acf19da031c563826d0b3e370a2d0c1cd0416167e18586e28a1f2b3c1a8c33506ed0c2e0078abf017205040cd86d50a1e06d2062c2cb1575005623d8806801f167c00780c5159a005456b821b15820d44568821f158e015456583310ebd031600780c503db087c56340c5818a005400781ed1392167c2d18ac91dc22b5c56c860d04de09fc56583ff0846105c20e8ad515a2189c56783f707c606ac03a88110db507b600785a315922aec0d38c2f15b209f40f6870505961c4c18b41ed801e168c564801515ae087c56382cb1b4a2b4c0a48c1a801f1684569800f073a2b32007c5a115a63bac56a83a915960c2c561801515ae031402a85610662103c1bb8c250e7a003c55d8c8f187e10845688acf03da2b1c05d861118ad003e561801515ae15842d08ad307522b2c1988eeb15aa103c1bb872b17da1ca45d982cd0416003c3e6465d987a2b422d0c30b0b422b4402a8c3e8b430c2c00a8ad7018a015432e8c9115990c2e185859f87522b4c00a8ad7074a0e4c568865d15990c2e00a8ad715862b642af827b0b3e1d8c5698c6d044a2b1c33685a10eba2fec3978e310412366456485f10b720c2a3b1c01515ae0ebc1ce8ad11db22b322cfcacb002a2b5c561855f0c1618345688ac7044a2b042a08d830dce1cb43b1859f15a63bac56a839908262b341988eda8b3f19b42cf4c6d958215046784015873e2b3400a8ac91dca3a741118ac31b3e2b641148ac107620eac1648dc315a22b2c373840306621cb47718374802b168c115822915862b040e68015158e09b46e186e70e5a367c56c87991dc633341d58aca8b47031402a821b043e088c5608ac715ae168c0548acd1c32106c568835186a219746364e1980aa2b6476c855d0c1a2b4468283af082a2b545698acf0cda11dc3f08e190b411d7e61f8ad90c1a3b4a2d1c055018a02a420b8ad1084a2b64305842315aa0ffc1918ac70176196c336850908621cf43af85a304360e4c2a04da5834e09bc1ce8a59016605146068cf38e360c5a617c4251dc1196e1ce8ad282b715842af8acd19222b6200acac1058a2b0c02882cd157633cc32d815b045e2af40698137075630bc1d8807108ea2b2c5668ad10072100c1988ce70029366605d8ad1012202ac02a820d059a2aec0548cc7082e2b646d58acc955f00240058d988db7183c6d2459d83360674241cabb07cf0b5c56441eb80e6160c56680530ae62b5c05580a503d6296406480c519262b4455f8ac708061844135824d050a0a0c0cf86fd15aa1d0c0af8ddf15a507ae0e781e70b062b342b98ad70ab602ac052803300c6342c35086a30d522b3c37484830db61bec563826b049a08f40f582830b721504308833915a20f9c1ea4483819e2b442418403080e2b342c18ad88907032c55f80cf15a202ac019855b00e6295c2418acd170611d42ce827504ee2b2456c857b0b022abc55d8dbd8902320e3428ad4955f0b5c09c876181c62aba2cec04d0f361dbc55d8199033a2af456482d71a4d120e0658abf019e2b440198edf0ab6079c35086a90d562fec3b0874309062b0c2c1857715b22b5c305859d190615045f8c38f15a5120e0e78273041107760638a590066032c55f80cf15a202ac0cd813f1e122b0c0ee840108063c2c5678acd042e33d41628475189a2fc474941dd8156031c52c80cb157e3c24561813f033600cc03980a514ae120c56681dd042e0b14626879b0d4209d435d8ac9024a0b4416c84751a35120e0658abf018e) (ReplayFast.packedGroup 6 0x2540488a57058a0ab416b82d90c822aec0748abd0432087c5608a5900660514631411983d6025452b8119159e096c1208ad884b7009c0128d330b06171c15683208483007c08c8acf083a02a41388293158d046604a809b0122034c12d82c5055a09d456482d704822aec08c8ad904ee09c45628ac71a8a2b0410f8a59028a15ee01983c798de047a08ccabb004e160c578845d023203aa13ac2ad03d602540138a5704fa09d456c8ac50b061724190ca7f15e10906179825b058a025404d80d305ae2aec1208a59001e2afc0a0811f0d7a1b24148842508462b6456a827716fa2b141818abc8523007c5ef424184b6025416b8abb058a026c069801f028a047c5d986a704822b4420b8ef90151090604d825b012a0b5c55d82c501a6051408f8bb30d4e20a41e0801f04823c1456c424183d6006401285ed04ee1db4562824118e2080c6ac425b878207ac04a80270032007c0128a57042e34cc29a8cfb0aee161456c876d0baa176c2ee8ad704e2090c5638e7719121e0c10c821f0c822b445608a59172600cc603836f159507ae04a80d3003e07ac56c827d04ee09c45648ac5158e300c6ea830305e6096c55e8ac104420a3410f8ad7015229644e4803315a21d7c76f8acd0d42108c20e86c715aa2df45674127878e049a0f5c09501a600940f58425084e10845668ad5159e0a4410b82c506422aec24087cd078f2ed43f04321804a0254148821714ae038407282db05ae2b246328ee2852318140f5c095003e0094054829104922b141358ac7052e07ac5094297852e181a148c01f015202540138019004a295c73b8291061a085c303829706423b74563430d8af634d2148c027003e006473b82f3012a034c01280e501d22aec1ed8abd159e0a442ad8583159a0c1c6428c828523085c1908d850619025604880d3004e006400f8025158609ec13c826d04e62b645648ac7158a303c568809518ea324c55f8a590d2a0bcc73b8303157a0f1c1228de105222b04342860700662b54340850d0d96039455d83db027e2b3c6288d4f16f91b2e2ad809f0122295c320857f159a342c66e8acf07ba35ba1e3cac304f22b2413d8ad919062b0c1398ac504f62b642e58acf0b7209e4564869506062af4179826d158e02546498a59003e31d455f8c0f15a2027c06984db16fa1b2c3678c350e6e0f241e38007066a3504566838f1da62b4a34acac304da2b1c04a801f015209cc562802501330a3c1214095958609ec56c8421159e10945668335084e2b5400f8c0f15a209cc562826d158e09e4564809f0136026404a80d3004a180c122824904b60bcc1818ac1157a073426d8b7d0d961b3c34a874b006613e452c850d1b59303e13d8ad90836303a785c4211e13171c1ed4efb82ae2b4a219c509080a02d42194ef394b2142405a8c59080a02d435584338e8610ca3cbc79714b13bc66f28ac48f2f142405a8157182e1aac3a183e30a12101405a8c170d561d0c76d87968e7301342848405016a1dbc39c87971db60f8a5d3c55f04f60824373871d174d3a1602780511d0a2aea775c40708222b443c18acc981b2afc055813f03360b14606871b062a34bc6cfcd9f023d34be09f819b01a6000c6978efb00bd38661108ad71c320a4c61b4ee384ea2b12770c1a7009e02d4350800900061dbc13c826f15862b1c10f8a59043208845608ad71c3230dc05780cb157d3866212875f159902be35386d5034e04fc0578ddf89d606d2638c0b518992d360198a1384322b02393c40704fa309a30fcacd0c3e15741158ad68c3f14340cf8acd0662100c1bb8c250e7a1e543058ad70766284c569456b883e324c20f856b15b2187c55f8acd159610a452c83b90e4e159470c4727880602d40a88cf68c3f2b3420180b5001e032c52c8c371586159413d86988ad7107c5668acb0852324c52c83b9076e15ac55f80cb0ec630dc1a28abb18e22b0a2b5c61f083e324c52c8403016a295c393855b19ee04ec09f8abb00ae122462581370032009c072856b16551c9e01a8403016a37943428ac5159201cc0ce827515ed06b63968acb0a2202d40d68acd00a6100c6ef8331199a1824307837708ee2b642ad8ad51bca1a145628ac900e6067477986d10e4d06b628880b5035a2b5420284339db610b20d6cacb0a2210cc1cf81ad14b22b6401a81530c1e2d32219c511016a2b5c30884331db70f742514bdf80d602a20d6c1ad0852016c13f839f17bd0f8e05a8429159e0f8c200842c9db3109464948e5816a2b0c56681cd1b021b9c3a1800f157e23946ef860b07562b5a769c0b102a63132768c6e717f61cb43508377000e0192749c22b043e162a73dcad70ebe2b021a2c3451c3308845614345868a296405a856515b2109c3428ac90152380613c8057157618660d38ca0868b003c55f8ccf159e107c64941e1883e18642e583450cfe07841348244850b01cc1268284937f26fc1ba4dc382862b4a5d1cc590d421aec65d40b987222b2a05ac0b501722e8a6d6c00f157d36961cb8acc98bb09ec62e4d7783c20922617c0b701662e8e55f800f14b11c2656b8ad90a8309c461743af816609bc6d683110496093456282f3174507b65608bb10d861c2460d8ad3073a0ebc1d48acd15a22b2c2a0833103da35da6cfcbb30d4e31626ccc21d158135f60a28a589aef18442018ed09ab3))) (q (ReplayFast.packedGroup 6 0x63c0d883b10b1506c60078abf158602d45688417159a159448381b1087228d20bac3ff02322b0c0708abd012a05d40d2819915aa2afc2138423001e2b645668aed14b105d61ff8119158601440708abd00e2025405086b7184e1ae43668bed184a1cdc0ba8ad905ee107456685651ae60c1e1ff837685ef038455e8071012a0ffc08c8ac300a2028436686b90e6e05d456c8c27184a034c0128acf060e09241798b7d05ed0c1e5678ad907fe01c404a80510d721cdc6138c35184a16e413b84db05ef2b542118acd0aca0d4213bc3ff07920cd41998acd15960e4c1c78a59047f3bec62c417587fe034c0128425084e10845668ad5159e136c5be833504ed05ce08c8ac300a2038455e807101c602540698025061e068c0b9832109461b340ba83ff084a109c21086b9159a2b54567873709b62df419a82f709f20f220bac1730642038455e81a3061e0464561807101ca038c04a802514ae05d42ad857f159a08fc5628307088a16e42e58ad5159e103c26d8be8847f068c04a802703a20bdc6e08c1f08121b7c5678c2d07b616e411f4445860e17242be4175803e02a40b9832101c22af408c8ac301ca038c01384450d2a05d4567865d175905d601381730d2a0c840708abd0346046456180e301ca007c054844509461b3418780d3004a17e41838ac505ee13640ba45f980a2295c2dc867f0c8217242fc469582e60c840708abd00e202540d181191586014401380e301ca007c05484450d721cdc25186cd061e034c0128a5715aa1a5456784db16fa0bdc56283070b9216e432083c9066a2b3424d8af08d2b2af41ed865d80a216e42e585f993f22b12222ca57088a2b54207840b159a2b3c5788f0b1d3d111652b8695159a100c568844508122b3a222c65d088a17e47584695892e2bc2251c1730642038455e81a302322b0c028807101ca038c04a801f14ae1a9c05083ff0152128c56a8695080610045668acf092e15fc67a469581c603940b986a701c22af40d18071012a046456180510642028400f83ff0152128c56a86f90dc60c3c0128a5715a2325456382870c123be45668409159e19742ad8c1f158a172c183465d8c0e171e2e3857d8cfe1902251c405081e3be45664321803e02ac05a865c82e7038455e81a3061e046456180e3012a034c00f802515b20c8405580b501522b4420b8419082a2b3456a8acf0aca136c251847715a605cc3b9873519521e2c27cc5b9060e2b120b9c0b515a2106456a8415159e136c04986cd0e8e05cc27c817f0a0e06c45828abe8947354c678878886432b640708abd03460464561805100e202542be868f0d6e02846138bed0e8e3094190847509462b342b2837d00261ad2251c47501c22af40d1801f092e123456a8ad30f122e1426d8ad1159e31cc251432181c22af403880950346046456180510d1e1ae439b86b70e921a5456a83210aca157c5668ad719ea0e5c567839115a2136c5b58aca8643025465485b906411a5608c8ac300a2038455e8071012a068c3478c27184a1adc5f6802719be2b342b282c9041f330c107468f81c603842098411081a2b545668acf13fe33d22bec65f0af90c860708abd061e046456180e3004a0c1c56282c9064115f62ad8ad901c22af40d1830f02322b0c02880e501c602540128a570c8214d41838ac503a20bdc2be823f0b762b3c6e085ff804e007c1ff840707aa31cc568457d80e2025461686b1082210343528acc860f0c1c12443219aea1b8c38c8bfe825f1adc38d8bfe8233046416b82db003e04bc05580b501522b4420d84190d1d04be0978acd00a6038455e811905ae2b240d180e301ca295c16d8641058a01c404a832115b215f456884030d6e1c6c0d18095004a2ffc1888ac505e61724124457d81c22af408c82c505ae2b240978acd06422b6400f8c3f083602a40678da08643014c0d18071012a104435b871b0346025418b427588220c2c52c8ea904421a5c2ae8ad6825f046416b80e301ca295c16d8641025e009c2be8af1071a108c347411981ca038c0128a57042e046456681ed8afa1614320411994ae03940718025042e0c3456c855b01c22af404a8371023202dc52c832103da069456a841f08322b3c56882751d510c8620880d3004a02d40598ad1158e105420c8221159e2b5456b833509b60ddc3998725158a1b243988b7d04ef0f2417986c083db295c18680b714b22b64208855b00e21a5a05bcad90822014c1b88071001e3a4c1118abf158e2b5c0cc80b70d6e07ae37d85408233295c07280e3004a085c1868ad9003e02a408c8a59061603245684119803e02a40558a5701ca038c0128217061a2b64208855b01c22af403880950d2e007c0548199157e34dc63a8ea8812b07ac08c8ad9004a02540f685ff042d09065688d3701922afc52c813f18b107b615682c502322b640f58095013602440698a5704822b1c135826f158a2b242e482d705b2190455d80e9157a09dc52c800f0446086c55f8ad7028207b213bc1451b3d090610c821f04422b0452c8ad71c322724568411982322b3404a809f012200942f6827d04e22b245638241159e0cd413a82d71576087c1108a5915ae05142ae8ec284eb2b3410b82190ab63a4c5608ddd14b109061388ac7023207ac04a80250482085c1108e56848307ac13b8ac50b9a09c4563827d1592) (q (ReplayFast.packedGroup 6 0x2b6456a82c504422b3c56b855d170102860908ad900e202cc55d81a1012a013c05b80e501422ecc0708acd01a6009410b82c504ea2ff43e68ad108ea11ec56a8ad30832144a090c07101662aec0d08095009e05bc05b80e501422ecc6bd80e1159a034c0128217058a0ab43e68ad50d0a0b82072c0e1159a02cc55d801f004a0ffc208840315b22b4461f8217015203246068a58816f05bc09780b31576068403880e1159a013c04a812115b2039405b8411043a29643b78ac10d4205146284121831e2b440b78121025e02cc55d81a100e20384566804f012a007c20d80a904821a843b7840f1905063e0c78ac702de04bc0598abb034201c40708acd009e025420182750d6e2b6437d857315ae1844143418f82de04bc0598abb034201c40708acd012a063c568821904ea087c5608ad91c3229620c7c16f024204bc03880e1159a02cc55d8095003e033c64a8c3d01522b5407283ff03ea0ec4191814a825f03840598c2f06422b1c11080e48243048456b812f185e168a097c0b31576156c564812115ae15cc56c80c5009e038456684110342025403886b70e9204bc562818f05e6300c2dc85f4831f02cc55d8071034202540278cf8825f02cc55d807103420254027812e82432b240b780e1159a02cc55d801f0b260394190812107fe100c0548ad11a6e090406780c9157e1a845638a590d76316c09f82c5163d048605980e102de164c07283210ab62aec0d08071159a013c04a86b70d721c6c39680c506ee0cd45678bff06322b1417985cb180503966bd86ef0b0e18ec07540e181662aec02780e514ae063c0708ac302422af40d0809500e215dc56b858315b216142ad801f19120a4217bc41715a10a4634385f308461c7405480ab0d71048607380e903d9046605982cd157503860598abb059a0382072c0e514b20ffc14840e581662aec0a280e501263162072c0e101662aec0908ad108022b3c08c80e482430ffc069809d01662aec35086bb024211d41ca8ad308f22b5417b84490a090bde1ff801f01510a6630781de835b00d405a8c07085e3b6c567418f81c20b140598abb004a085c072c2cd158503860598abb009e025406980e107fe108c20e8417084a2b545678ad115b206a403a80b50d722ff43a1847915a60e3c1cd8acb15ae182c62b40e1816603945d986a7035a29640c78ac301c22b1c14b8147071e33fc5654297985e316212dc39115ad046652b840715b2096c4fe40e194ae046461b87831dd60384568418f835a29640728bb30d4e1b0c5f6809502e6063c5638093023106b607286c50e86003c1cc8393073a2afc5688acb15a614441f181ad158e046476c8a66831f0254091c12300c505ce67e8123800a081a072c0b3157605cc04e81a90336068456a8abf157a003c07380e914b203945618123031e34dc63f412381662aec0698475090e051c091418f82322b1c04a802714ae0e342ad857f041a2b64373860f0e3a17ca072c08f01c905ce0598abb01a6047c0b98d7c82eb1abc5fc4173801e0e746e18abe823302cc55d809501a6007c0548c930156032c52c8abf027e066c08f8c0b1766000441740e5803e02a40598abb01a6009c52b81a90336068456a8abf157a003c5ca80e714b207b41c68475090e051c4c38c5881c3100456c8acf0b06096c14b40c5818a02ce0708abd01ca038c013801f14ae046456180b3015202ac0ba8ad9031e2b3c14c8acd060e2afc0668763158e05cc0d28ad5092e0e343a0857515ad05ce00f80b301520c1c55f8d3702ea2b643b18ac70c1e101c05581731592046456180e1157a01c417b8300860f0a64566818f159e05d456c8119060e101c34785ff15a214d41cb8588860f038455e819905ee063c567817515b2007c05980a901560464561805100e2025401386b70e9217d42dc83da85ef0a64566818f159e05d456c81191586038455e807101c602542ad855f19ea2b5c24689ff07220e5c1cf8ad315aa2b2c568873914b10a660ba8ad9003e02cc05480ab02322b0c0708abd012a15942088298831f05d456c801f016602a405581191586038455e8095081a063c566856505330a6455f8199196d0a660558277801e389452c418f82ea2b64206801f016602a4055817315920464561805101c22af407280e3012a009c52b818f071a156c32f86410a6a15b456b8c89184617cc0cc8771157e30e43b182090be22b1a0c7c17515b2103400f80b3015202ac08c8ac300a2038455e807101c6025423a89ff15aa069426d80a10e8e13f20bac01f016602a4055817315920464561805101c22af403880e501c602540698027004a295c34086850c822b540d28f09159e102c6a684db01421ae437986cd0e8e1cdc5be84fd05e611d40ba8249158a37042ad86070c120a641438ac682eb16e429a83c915e20cd456640b382322b0c0598175158a0ffc02880e1157a01c404a818f159a108c20e842515aa2b3c56c81a509b634342dd86b90d421cdc13b418f82322b0c0598175158a0ffc02880e1157a01c404a80d3031e2b64213842115aa2b3c0d284db066a028435c86cd0e6e0f0a0c7c1d107fe038455e80951b0215943738dc10e5a06941838ad5066a107c56740b382e62b2408c80e10642063c52c80b301622b1c0d8c323157d063e55e80b515a21054567841915aa136c20b8ad9001e) (ReplayFast.packedGroup 6 0x2ac61e8783192a038456c8acd15aa1cac2ae8bed011e0fc4002803304122b0410c8ac2811f025423a8477026605745694011985e2b1c05a8ad10f062b340498091157633b4008848115aa325402c8ac30ac20b34768820c802333b455d8c2f158e02d45688783159a024c047809101ce2b5464a8059158615840088ecd06ed039e6768abb185e2b1c05a8ad10f062b3404980e701c232cc02c85611585039e394872d17661aac6e4800300c9034e0698ac3016a2b440558057187a2b642af8e310dce1cb4070c0ab016a2b446178ac7187a2b643c180a9159a10546948335159d034e6178ac7016a2b4404880ab00b230dc61e8c950f06105456c8ad5159a2b3c2ae83351a521cac3a48ca90b7216ec56281db05160912062c6e901a6031456240d3881a168c0ed807504fe30bc069821d17220b5c7428abb0ede068455e83031a4a09242ee826881a71c8c2ad857706a22b32062c5bb0b4608f46cc40b7872e1e0c11940b3819e30f2050ca590126027404f80b3192a0282059c0591ded028655f8a59158e0ffc05480a115861a146068a59027e2c7a050c093013a027c650409594ae009c0708acd01422af407380e9012a0ffc208840f08122b6456a8acf0b8e0f6a04ac0b715aa046456c812f018a046c0598abb012a034c0908abf03360a42090c0e1159a046456c80b715aa003c52c80b315760254027811b018a04bc0908c78823302dc56a80e1159a04645618565018a046c0598abb012a03940cd8277157d046e05b8ad5018a038456680b31576046456180b715aa025408d819b034e2afc564800f0d0a29647128ad8823702cc55d811915860b341078ac9016e2b5408d81de841f038456680b3157611ec56981191586013c04a82cf02362b640978c27186a30e4107856115ae09d60918274841f02cc55d8095009e309c61c8c2502322b0c070820f159909d61d98a588237046456180e1159a02cc55d804f012a159408d8c27184a30e4107411b81c22b3408c8ac30aca17b405b8ad5004e01cc03a806f158a2b3c20f83db0b9a164208cc0b715aa028455e80e901ce02cc55d809501a6009452b80c50236046456c830d025e085c1628bfd0243069c3428ac88233046c08c80b715aa03140708acd01662aec1708a590f02048455f418f828a3162090c2e114b20384566801f1d5208641108e7b18e9046e08c80b715aa03140708acd01662aec04a847508f62b4c0c7811b02422b641708a59027e2afc28a8301159e01d413a4121816602dc56a80a1157a03a4073802514ae0c3410b86850241063e08c80b715aa03140508abd01d2039c0598abb012a034c0128a57031e29640078abf03360b8456c830d025e085c1628c0a85c303841858acc831f038456680b3157611d408c80b715aa031404a80d3004a0b840c7819b034e2afc564868515b20c8c7544301883e1412170c0b715aa009c03a8001159e313420f83d30d5614141ee874318f9063e0278c0b0d723234162872d000e085c2ad8776823302dc56a80c501c22b340598abb003e2b446828419157e02a40cd80c914b204fc08c847508f6144c569411981c22b3404a8060818b007c05580b50152106456840b781422af427980b7058a009408c8ac3042e295c07480e7061a35a205bc119158603140598abb03520384566848101422af407480e7012a034c0128a570f9a1b1439680b717fa01cc03a800d158a2b3c1be83030ab6300c10b85cd05b2190205bc0e1159a30bc19080b7158e0b8456c40c582322b0c0708acd003e2b24062818f015602d46178ad1158e30f456c80b705c31574156c22115ad063e56480e1159a034c0598abb018a1f34362872d02322b0c0d4848101422af40738095004a2ff4006837d0ab6085c090c66305c1046608c80e1159a048456c856501662aec0d48481012a034c05b8aaf17f904860908ac701662aec0d480e1159a120404a80d3064204bc5fe818f059e090676b8abe825f009c0398075158a04bc567418f864202cc55d81a901c22b34240809501a60a42090c0b3157606a40708acd090202540698c2f024229640078abf04822b640c7829182821aca0c7c02500e601d45628acf031e172c1244241985e02cc55d81a901c22b34240809503eb1594072418f81422af40708acd01662aec06982f306062b2416787cd0e2e3402090cc2f024104be21085cb07b504860598abb012a06a465040e59a1e32d41be40a18242039456c80a1158602cc55d81a1012a0c840978c9319422962097c0e515b202cc55d81a100e20384566804f012a0ffc21084270d722b3c56a872d066a12041ba412181662aec0508ac3059a2b1c0508ac301c22b340598abb003e04841ff84030f3202a469b8a590ef22afa090cac702422b2461780e515b202cc55d81a100e20384566809501a636f45fe4121985e028456180b315760684038804f012a048467986b68243038456680b31576007c1ff840301522b440648d3714b2371455f40e581c22b340508ac30aca02cc55d80e5059a02da072c0b31576028456182cd01c22b3420880b31576068404a8071009e1ae439686b717da02845618565041d02de0708acd01662aec069801f015602d40548ad10832105456a8b81159d02860708acd01662aec069801f004a02dc05080ab016a30bc5688ac7186e30f464a8217082a))))) (q (q (q (ReplayFast.packedGroup 6 0x2ddc1448541158a2b241258ad903b62e6c6928ca51579050e0078abf0a22196a04bc00f157e01a455d8141033630bc0068ad700aa3abc56c80970a1a2b540358baa812f100c0da84551da901a60078abf00a62b0c0068ad70c220254111806d0262167416b8ac904de2ddc0aa86fd159a1d0c2018ed480a7003456b8611001e2afc04a826d00a62aec1118097159a050c37e87431daa1e5456a849700d204ca0a1cc2f050d025e13684030ac23b5439e8c2518723312029c26d185e003456b800f157e066c0298acd080638a2029c053012e003c55f819b04da01440068ad70c2230bc02a8c5f15aa01ac0a1840717562b620a1c26d00a229aa04bc00f157e066c1368051185e003456b8075012e002c567833f083a0e7456981431daa1cf464c8c3908ea32c41044053801e2afc0cd800d15ae141c286851115aa2b4c0298075012e2b3c20f850508ea121c6c58acc80a7003c55f851115a6066c1368051001a2b5c3088c2f073a0a1c5668c970de5003611e8297158e3a740298abb07622b440078abf016a178c201819b028611ec107800d15e9083e0a1820e852f0a6414b8ad885330ec4568800f157e3b6413a8acd199e2b3a14bc3ab15960ec4568800f157e0e7c566861f199e2b542b58ace850b30bc0da42758842324a029c00f07622b440cc80531dc9066655f81991be1014e029823d873e2b320aacabf016a10a404a8133091a125c5698ad50a3a055420287b70f662fd2111c00f157e025428685111dd22b52029c3b3001e2afc6678acf0806014c74e80b515a614440aa8223036a2b0c36986d70da23b2c37d876f196e0a1c56c80730ab61824778423b82f22af2107c19b08f626fa091cacd158609b402980b507fe02545df8ad90842109c5678ad500ea0cd40918cb70d6e1dbc613856117da1a846128ad706ea304c23b82c504ea2b4a091c095033e06a455f8abb001e023c52c87e10e561cb45f686ab18b2048c09d820e83b309fc56c8421159e109c56a833500ea072c02980b507fe025410281d303b62b04562826b049a076414286b7184e08ec30886ed184a08f41ba83770b7a304c23f847d090218b455d82f507cd07660d6881c824b2b1c3088c2f084a107456c8acf024a074c0ed8ac10dea2b12092c41d159e01d42118ad5084a2b646178095042e06b40928a59001e2afc6408b5f157506b60d481ab09050496026807504e20ffc36d8af71a8200b419b81d8823302e456a8405016a08645608033060e109420e8ad9159e088456b860b00c6301c3558acb0e8610c42848bf08173108c183830b15a6108c02c8a57158e04641c68475092e123c55d8147052e1a8435586bb0e86085c1628125013a069c0548ac9025e0a6456b81ad0171046619b8acb006a0cfc5678423016a018c603861102322b5a185c423071e121c5658cf5073600d45678ad7060e2b1c3088c06860f017461b40b182a2167405882c5009a02541838ac717ee3bac1858ad915a2019c2018401080a2b4c5668acf15aa160c2438cf48617033c1ff8c36860f09fc6a8429185e63402146cac702a216741628c2f012a354456482d705b20b4455d8eef0d420c6c35d8d2f023d077665186f6815f087456b405d81962afc0a88219158200cc0658abf019e2b4402e80ab012a02bc5c88e19158a313456c81dd0d561c1455d87430f2a09de03d8ad4815f033c56880cb157e1674162821915820134055809518b21a8461a8713015e2aec16b8ac91dfa1c9c70c8ad8815f02ac10c8ac118b21a8435d80cb157e0b1401981dd17622b1455e80af03b62b241468d2483c33c0c562412f825e1a9c383859300ba055c75082c5183504be055812e802b2b5c10e8ac1060e1a843918ad7043a2b0418386a90df61a8438986e90092017405580a503c209dc1488ac9158e09bc635801483c32b5c10e8ac1060e1aac3a186a10dd2012456884030fc20dd4567832f04422b040528ac703c2181c6f28ee683c32b1c56080ab014a295c3048431085e14241ee8ad507aa0784773430780660b8605580628523129c02c809508ea11ec23b8abb15aa04cc2138c7502d909de04a847508f62aec16b813884b709b46178095186a30e462c81730276051c107c2c50261083676a825a82431aac3a184a704da30bc67a8391159610cc56a849715760484564829916fe02740d641219576069c63b41198d561d0c350871f08020e445658d41006a301c1998afb078a18243be8ad880bf2b146a38abc809304645638c2f15ae106c1d88397075a0e8c52c8acd15a62b2c0ab8c590d421c8c02480cd186e2b0c61f8c8f02422aec04e887280932b5c1d88a590232187420d80491586083461b404995ae0eb41d8816d157e04645638a59185e2b4c0ab8c590d422fec39183a315960e5c5668331012a083c55d8057026204cc162847517ce0dd4562809d02a230bc0248acb006a374c02f86a70daa377a024c26d02a230bc1628ce3158207540268095009233540158acf066e01d4566840917ca1adc125871b062a090a107c2cd0ef108365638abf02a230bc2b9821d0c0e2b042dc8c510d221a845c88713058a167460683af090504be0ab8c588243015402b811b9d92296208ccad7075a02cc02a805700b2296455d8169028e0fb456140e785ae0c5c564409180ae02c455f8c2f158e02d456880930122) (q (ReplayFast.packedGroup 6 0x23e0ae813280cb1594032406380a6015c047840900c62b3a047c00515a200440078ac304da30bc07281f500cb15840248ad880c7001460a8ad080a700440078ac3001a046a002c3710022003c561826d001a29646178cbf0246100c56c86990ab6158456b8053158a02a402b8abb00c6001403a8acf0b6a3792002c04d0ede309c57b8c790d4230e40028c59023a081a031c1a700ca2b22029c00f1586003452c8011197e2b641b8812300a62b240318a3100cb06a46414063801e2b0c0e880730806003452c801104da30bc02680950ede309c63c86a1187211d462c8207027604740314053801e2b0c0e880730806003452c801104da30bc026809500a61dbc6138c790d4230e423a8c59040e04ec167806382662aea029c403001a2964008800f158609b46178095034e2aec02982070dce2fec3508cfd18b2001c09d813308ea339a029c00f05922b0a028c00d14b2314c76f400f80b2003c5688c15159e014c0288acc80a7003c5688059185501460078ad100b201446108ad480a3102403a800f15a201640088c2f001a29640288ad700922b64138805315ee00cc6cc4053801a296404a81ad035606a45648abb018a04c43508c4e80a30044617800d14b202a420d8ad903d631ea007c059002230bc13f800d14b201340078ad70c2202a41ff8051024a2b347578ad903b2109c210821715aa2b3c16281ad00ea014c55d82d70f222b22029c481024e1f84001809080a32b5c0288387159901462ad800d14b200443088c2f1d5e2b642108601159e307439586fb1c9e0a24562824b1ba9003e008827f001a29640288acd001e15cc7548ad8801f0144566801104fe0874560800d14b200cc76f86a90df63aa456c8c2f0eba18240078ac500a62e42007c26b001d014e02c801104fe003452c80a9051a13dc55f4051802230bc0068a590aee087405c8ac115aa00cc202805115b2183c034839b15a50146008800d14b2087456085b50e5d00460088ad1158e01940284011958e0144008839715ad01460088ad7159a014c0248ad900a22b0c1d18acb06621fe41138ac080a7014c566806315a2023c56780a9186e2b0c02b8abb001a296460e872d0d5602d4049869d04f22b241918d9b18b1024e0cd81a70481023e5688053186e2b0c56680b500c6003452c808f15b202a40108093158a172c124831d1c022b22049c403001a296405a82730d31023e13d800d14b202d471240538022018c56680a715ae003452c822704422b04561803300a62b646c186e717f61cb43508dd3157e3b7c5688c95082a2b5456787871aa6023c55d4053801a296401980950092109c5688ad5016a2e0c60982c500a5018e04980631599024e028800d00ca02dc568406580222b5c0328c7e80c700440288ac300c62b440068a5915ae089c5608033068a3b7c56a86a10d4e2fec36a89ab0e7e0902037cf07157d01a62848cdb1dbd01962118ad507222b2c1cd8ad3001a1e5a031cad700922b642b28da480a30ab4008c00d14b200442ad80511586016418382191582018c566855d15b202cc0344063801a296408c82f680a300442af856115b23b04566401180a2015c02c8abb158600446f18051001a2964008805900ae2aec16e81450f861eea008c05100b6016402b85931bd6383400840539ce600cc62a401180a2004402c800d14b22b0c02b8abb028a0b343e187a68023003452c80591586015c0088abb159209e430c405180a22b6403180531585018e031805115b2003452c8095186e0ffc1c38acd01262b4420a841913922b3c56a83351a521cb435580c704322b04019806f00ca004409d8130818f003452c83351a521ca438c8075058a06b434b80e70021024e05a806f1425024639686ab1dbd018e0068a5900c62b0c1838219158202440378acd0f0604645684091801a296400880910276289c16b80d3159101be0068a590066342c567841500d31d7c568406380a22b64029c0a904f6003452c83ff00a61a645668783084610745688ad5159e182c2bc8ba7034a06ac0e88abd15922b141818d45039a2b02029c00d14b2025400880e101221cac09d8bed198204c2028c00d14b202cc56880a908422b3c2128acd183a1cb4355872b17da309403a842715aa0ffc05a80511586018c0068b4d14b101460068a59012a2ee44038c5915920b1478381b0801f0934141400d801e02d4568839900a62b1c6498acd00a62b1c1128ac1043e2b0c0068ad700aa003c05a8ad101662b642af8d830dce1cb404984150a1d003e0298ac7044a2b0410f8ac3039a031c0068ad7001e2afc02a809519260ffc028809b181e09ec5688ad91db209d4213815b159a2b3c56a83350a1a0ddc394872b0e8e2fb410582c5182613ea028c00d15ae014c5638c9307fe087c561800f157e014456c8ed9084e2b3456a8561033e32da028c00d15ae014c5638c9307fe087c5618051044a2b040078abf0abe360c61c8069184e067c56a841902be108c56888e515a501a656b8ac30abe17b403a806f159e10742c5405380a62b441cc8068812f0a440bc406980a62b44064805500d22b340298ad1001a2b5c3068097074a167a04bc05315a2086c6d58ac280d330f456c4053801e2afc0298ac300d22aec0cd81410286025c5664143801a2b5c3088c2f001e2afc0a181b50da61b5c60886fb1b1e) (ReplayFast.packedGroup 6 0x25a009c2c5000e2aec0068a5900261aec0a2811e8027003452c86a1012500460038abb034e003452c82c5001e1afc563400f800a003452c821300b9002e003820505b9001e002800d14b2001c0658abf02a2004c561800f17f600441628be7158a002c3348005000e032c55f80cf15a2003452c8a57051e00541218dbb039612141038ad30136019a00ac01315860044162800f0e26001400380cb157e0bcc18d8ac9033a205a009c00b00220b140078713000a001c0658abf019e003452c8a5700ba0b5c16a859d1592004c179831104fa2b642c1830d0ae612141de4013801a2964002800701962afc00882d7159202c4562805d042a0262008c01100262b0a008c0950262001400380cb00160034008800f0e46001400380cb157e033c568800b08ea02ac0068a59012a100c5bd87e106f62b64567855b0ac22b5c7248ac504e601840cf8276802702540988007001a296410c8ac1006600140068a59000e01742ad80cf15a2032c0058475170600460b6848d1599003e3508005000e032c55f80ab001a29640a88c58800f002c0038acd092e2b542468ad3001a2964563800f15860014055825b0da61cf40088ad1080a14242168431041a3b546a0860f15962b5c5678ad9012615c409040118016001c566849715aa12345698ac7001a296400280cd157e054c0cf850b0509001e563800f158609b40058475000e1a843918bfb00220194104801306f100460058475000e1a843918ac7001e2b0c136800d000a2fec04a8ad101a2100c1ba8013040e0b1475c4007801a296400280ab012a001c6278130800f003452c8ac7001e2b0c0058475000a02ac162800715aa122411f400784da003452c8005081e00440cf8abf1a6e3b7c0b9800719ce1b9a008c0050156003452c804d01ca01940288ad0801f2b1c0058475000a02ac0068a59009a025400781310cd20b5c16a8ac904de004456680150d423bbc776815115aa2afc20781ad1a6e014663c80011dbd00560088acd001a29645638095001e04c416b8ac904de002c23a800501560134391801515ae01440978ad318962b5420781ad01a9014604a82130261005604a813105aa002c334847514ae00542ad856f00a619042488ad4802b164c389809502620b5c564826f058a0874560801515a6312c56a81ad062d00560068a5900660b140028157002a0ebc56c859d00a234dc55f4011801a29645638095001e04c416b8ac905aa002c33482c5000a02ac52b848d0926125c56981ed15aa055c0d68eef0d4204bc3898ad7075e3662007cac70016001405580a3001a296404a8a57025a003c566848d0926126c24b8ad317b62b5410b8d33071615dc56c802b15ae104c016860d00d20042007c13b000a02ac0068a5919961c8c005812d027611d40078ad5001a296456380050156014c2ad8ea1043a2e440f08ac080a7103c391837a801f002c23a8005001a025452b8491093201ec5ed8d37042e100c77f400b800a02ac051800d14b2025452b813902660b1409d8bef001e2b340298ac700162b0c16b82db05aa2b241378eef0d421a9c35487130e0e1bec1788281050e023c56081d306762b2c67b8599015d023e125826f058a093456281db04860bcc189400b80a62b1c0078acd012a04e40998bef02760b1400280ab001a2964026820504da02442b2806515b2034404781b718b2096c3508bfb0252081c00586850cc6309c56482df034608ea048c053158e09b40068a59001e2b3404a813902662fbc00280ab0d31014e0078acd012a04e40998bef02760b1400280ab001a29640298ac905ae2b0c62c86a117f604a4684856503bd014e002800f159a025409c813317de04ec16280ab001a29640298ac304f2338c56080b50ac2024205ac0050156003452c827901962afc0ce81748123089c56b4053800a032c55f819d001a29640678ad1012a04e4099813b058a02ac026805d0ab6321c5678cb91a561a8461a8ad90e263bf4393400f812a04e40998bef02760b1400280ab001a2964026800f011e0e3c55f8acb00a62b440688c171dea1a8461a8acf0e262fec67a81990ab602445648e2d1dfa2b0c3938d2b15b1024604a8133001e003452c813917de04ec002838f011e014c0688ef5159e0e6c56b8cf50ab6066456580ab182e1a845fd82c505ae0b4c5618be71ce631745628ac115b235142e583031bc1014e1ca800f812a04cc002800d001e004669b816c801f02540998005001a00440078ac68023003421480950266001413f81c301a1003e065816c800b003452c809500220014566809115a202d40298423084a2b5456c819f03522afc55d80c5001e023c56985091649003e05a8005159a014c2118ad50352003c55d40c5816a0014566805308462b540d48abb001a296404a813b02ae04cc2468ad280a7001463f8acc801f02445688053000a2b340078ac3002230bc0068a59091a125c5698ad502ae1424779825b159e1cf4216820d1a8102d60298005159a016c008800f158609b40068a59185e013405a8c2700ea2b3c20e80a8816b003452c8011001e2b0c0488ad1186a024c5658005159a0e3c12d4093806a3b7a048c005159a016c615406383362afa029c005159a016c6004005812a001404e805300c611d40998bef027100160078ac3000a2b44032801104da003452c8c2f0d31))) (q (ReplayFast.packedGroup 6 0x33a2067c5b11bad03360fc80cb8b6238d2064c0c9019613444c840cb8196358c4a640cb81920bac269887a81931fac6ed851f0a3607146b1887b129a30f470382eb1321031e2688674818b0acc1a040bf853a0ae205cc217045902de01d816280c30c7c030409981321a2a05ac507178902c607d87e8815f0c7404c8e74815703ec0b640a1853e1e1204fc1e90e9e1bfc3158544813b197c280809b8c0a1a1a04cc329064e2554344409795560f84554409595c22d42049c01b004a043a048cedf080636a2047c193007e0642043c2391d2901f62e0870f05f101ee05f803f010d01d62638c9a80e709642a24071898e341a037cdf91c8e114c6af8eaa80d32f842d88e7c80cf155431e82c080cb14b42d28eb280c70e246c940618542310c67040538962014c25c84bb140d017e20f80a880a712c40298a2e80bb10f41fe4053896212dc504405180a22bf40a68a7a80a304f40a28a68809b013445c88a7095222b2026c04d0caa2282026c4b51139012653e8a9080670d74239402d8c6e347a00ac5dd0b9d004e276895c802325d40b1400f8bb617a40b3400d9c5e38f2005c2531052036c72d40098bd20fe2003c5ef0a5619da002c5e703f235fa001c6930292055c0a74001800e2aec0078c6d000a0a4c00782c500162b0c0038abb001a29640048abf027e000404f800501562b1c068827104d6000c56c8ac5159a01245c884950b26156c2c08acf19ee363449b400f80162b0c0038abb001a29640048abf027e000400280ab012a0044563826b04de2b1456481db18b2003c3508ca7157900460058ac30002001c55d800500222b144088a1280230044564800b1586001c55d800d14b2002455f813f000a02ac04a81db001e2af45a68c62802300140678ad100162b0c0038abb001a29640048abf027e000404f809b015609f45a68ad9189a1a847708db2801f351c03e8d2480170024000809504f209cc5648ac500162af40cb8d468017001c55d8005001a29640048abf027e02ac5d14009800200140658ac704de2b241358ac504e22b641368ac3013e026c0038abb001a29640018acd00121a846de8f00801300140068a59000e2aec055818e800700041378ac904d62b141388ad904da2b0c04f809b000e2aec00280ab014a003452c809514ae160c5cd82d105b2346c0a284751dde3c043504001800e2aec00280ab001a2964000809d0006002c69b400380020034008800501a22afc0018acd016e001c55d800d14b204fc0088ac7001e00040018acd000a02ac0098ac103a608746998ad715b207740044013800e2aec0068a59027e00445638005015631440f086a90df60044563800f0002000c566800501562e445cd85770e110046000809d000e2aec00280ab001a29640678ad10017002c77b400f800202740038abb000a02ac0068a59058a003c561801101962afc09f86e480230004162800f158600442028ad50852000c566809d000e2aec00280ab0146003452c80d107d61b9424381468023001c55d8005001a29645688d37019e2afc3bc8ac6801f00140068a5900162b4469b80cf051a2afa005c003159a003452c8405080e2b5456c85830171002600280ab0a81000e0038abb000a00342018411081e2b4469b8ad901422b52000c0071576003452c8145000e2aec0018063000a34dc001800b0d521bec0038abb03422af4000800f158600440048ac70156003452c809500262b147818ac1043a393c56b4013837a351a001c001001e2b0c0088009158e001c55d80050156003452c804d180a00b400180350066302c5658ac1058a004a008ca5700e601c45628abd03b60c0c69289e91805003e0068a59000e2aec0a28001000e2aec00280ab001a296400586a10d4e003c36a8abf0336377c619400f97f61aec0038abb000a02540de8ae31976017a005cec7000900260038abb000a032c55f819b0156003452c804d17c500060038abb000a02ac0068a591592069c0008ac701962afc09f80090b1e2b0a004c0071576003452c800500022b1c0658abf027e2b240558219158200cc3cd8c4d00123242000c0050156003452c804d000e2aec56481a70002309c61c876f0d42002c56182cf02e5002e005800715762b240d3800d14b2013400280ab00021dbc350800f1596004401680331582004e0e980050146003452c8095042e156c0158cd5066e2b3c5f98acc8023001c55d8ac9034e003452c804d000a02ac0008c18801f003452c8035002100060058ac9000e2aec00280a3001a296404a807300ea00040048ac5159e003c56081d5166e2b2c00886a10d7605145bc4011800a02ac0068a59012a024c6268d3700dd003e564800d14b2001c55d8145001a296400480071576069c00280ab059615ea005c00715762b240d380050156028c0068a59012a0b140058ac3002201cc03a8009158a2b3c0ed801315962cdc560800f1a6e2afc09f857a801f02540398ac503b601d4567800501462cdc560800900020b140038abb034e02ac0068a590852003c068857b028e005435086bb1ae211d41c78acd0f9a2b5428a8300802b003452c82e10009004e008800900020b140038abb034e0014055800d14b2004c56380cb157e04fc1e34013802201c455e8009058a001c55d81a7000a003452c8095002634dc55f813f023e3124361817f0e36) (q (ReplayFast.packedGroup 6 0x16c15f8deb19de079c3ff8bcd052a039c06a80730646056c0d287a710061fec3fe898902c101ce05f828b01ce09fc6cd8da30f461ee43dd852700e606040c28b0282b701540ad8aa7161605343d3402f9b22039c01781578f42039c27287b080ef039c05f82950f7e016402a85930b3608c40fe87b8805f00bc073801f002e043c17587c500ee015c02a804909d613240184077805e0bac3fa84b3017e0a2c3ec87c501ce007c00b810f0146021402d8055039201dc0a284c9155a298c2408079156e1fc428b883c80ef016c02b805509922ba403c87f106ba209a017c0e7017e0a2c3e087dd0fae20b4402811d01ce007c00b810f08c2028c05f828b010a015c02a81ad02a2055c0d781cd00922b6c2348079005e072c351872100ee06820e6c0e7017e028c02c8057064607242648b4b05922cd20d7c0a300b6015c5ab81af1641072e051805703522d540d7c4c9039106b602c805700aa29c416481ad0646012453684c9035e00c20d0c331069d05a619182dc82cb016c02a83bd07760fbc4de40e782d2059206ac1fd052a039c06a80e703b105a60e881cb03be0862073c5970b36212a06ac29503fa210a05fc169017e015c02a80d518520cb40e2851901ce081c00187ad09de1e82073c0bf01aa0cb428c85171a7619247418623038a30a42c9805500b208b40f381fd00ae10f40e683a30b5a11ac073820d02c21e343a781db042905861758e090fe9035674180bf006203541d181b70f6903560e680311d06164c02a8059045a079c0fe81610b5a082c0d0866f0f1a1d3c27380d4834300c425d84b50f5a072c3e340d59032207c5b1881a817f3a0c06a8169017e164c02d805900ae01542d885b50b5a08b40ef8c2904160cb40f381e1040e0afc31f86390916070c337878d0e9e085410e81a103b6088e2ed879e843b13bc40c41e1864e30a402d805509921c441db868506960d740f0880d09e21f3a0f0c5490ea61e4c33781e1043a083610687aa843b015c02a8157029229cc540860f14f5083627187b081ab05a405f805b00b20154018820d076e0ef41a585930b6208b40f3820b043a0d7406a8223097612bc6d887ae844719bc3c6874f0a9213a4406421d8b62164c018821d09ce1eb440c84bb1c8a1522105c64b1646082a10ec1cb04331f1c018420d841a0e9c741420d806205a405f805b00b201541dc820d0396131c0348aa50b5a08b410c84eb0f9108660f381cb0b26129c327866f0f1a1d3c27582158faa1f3c5b187d0841b08340b480a3036e083e0e4832c841b05a405f84d706e620ec3f982eb0f59082e328864d0b5a1ff20b4c0bf02d2016402b8055003e005c119822d02c2164c2d885ad03ce1fb43f287e716c619343a987930cde129c0b287a5000612ec0868c29006105a605f87151a2e1e3c0b2c1df02c902fe0e687ef00b20154119822d0b2616c42d681e7108a213c68985270e9a1d543818d91100a02fc7328808817f015c02a80bf1c2a0b9c07684650f8205a441041cd80b2015411985b10b5a21140e68d911009073642781cd061e0c9a0e6c1cd0fba082c018805900aa08cc2c9822d03ce344c3a6870b1cca202414f82f9047213a4429879f0bb6204a105c05900aa08cc2c9822d03ce344c3a6870b18520c9c3eb830f1b223994402880905f605c4419420985d60ba43d24207803e005c6148d5d021d07d602d80570f3907ae740817c83b7076c272880a83bf134c0ef41cb80ae01540dc81ca83c31efc6c882eb1005073602c8055051607320efc05700aa07140b541c383861ebc25587ac83bb0a8c0af41db89e2138c3e541d98b3220fa0eac59b0b2a213a0e9c0830bd209a20e8c4cf02063a8a0e6c1f70459072e07d8162838712e42598814836f04245a08470836b051459041b180b6016402b8569168906b602c805700aa2a6c1668a74835706940ad41a980ae01545868a7702822a2a0d3c05900aa1e343c9874f0d3e151434d8612834b016402b82cb03470b2459c415b80b2015c0ad8b70834319bc3c6874f0e02344c423419f883e05e62108686822f133c06ac1031d46045c31f819f01a905a62678168816f349c05b40d581aa03cc1aa8178833f0a9408b419d8bca0da46e340e981d206520cdc6f104a9066620f8c3a831f13242394053972611c2026c053009905fe1c186ee82f32e4c5e5407580ea116c6fb40eb8c7603aa04acae1012a2b941f28b5a80bb17a402e41758806101c2008b8c82e7289455c40c383ee0b0a01bc0c30d5a00da0afc31d060905761668b6682b70b345a7415580aa00f4733415385d221ba0a7c4ed11e5051e0a3814f112a12ac443414f895a12e44db4147910a268425989ae82872e3c3068b88827f24d449582e710d504f634489550d1504e612b832c825f18fc22b84591c561ef2096c06d076d04a622c810c824f394431d87d2824b133c01940eb81d626c2091c5031a710486071813881af18e431f8d7680eb199403a406983fa01a206ac4cf01a9030e2018ccc815b160c2d0402f805e02b203dc18d00f5010e0618042809f013c06b411f8996212208dc0db143d046600c8caa820301145e440e78c6e37a2072c0fd099e203a070c29316d10356080836508dd0326064898081a708540f2406f8b6201ba064c9770192139446940c9819214043f581c1065a0a4c05440d18bd2) (ReplayFast.packedGroup 6 0x140407340539cde02445e0400b863a379c0ee82a31d02344400540038006014a075c00301d502be00180ae80eb000c03a410180060402097c003025d04f6001813c82d3000c68e40998006026202fc00300bd059600189b082c3000c60a415d80060cea059c0030165056e0018b2a82af000c229414d8006095a0a4c003191503ce00180f28273000c6db406f800601ba07ac00301e904ce0018a4c823f000c52240e7800606fa06ac00318e502fe0018e2a8153000c6af40a78006047a051c00318cd02860018bbc812f000c68240918006325203bc003015101860018b968057000c015405b80062e4a02cc53b1d75015e2f4879e80ab17a46ca404980921daa028c50117d5012e33180608093066c3aa40378006262a01ac6371876066466b4031800602a41498138805f000c2d9402386b211aa010c003020a294a00fc7610265005e04b8a5c80072f6400b804900060084073801f006a2acc051867d04c207ac0c94017817e012411381e70006008400b802f004600dc1b780e7006a2acc1a5829504fe029c02d80590646070433e81650062176c26b85430cc217b4303858d0a4a190c2a3874f0ef628346f7800c8093008400b802f004600dc1b780e7003e00d40898ab3017e016402b8055057a08c405086390b5a0e9c024832302b619f201bc01701ce00bc00f80350226016402a81fd0b6208c201ac0371b36014401b8035004200bc0018023002e1ffc1b7819707e619f201bc035004200bc00180e7017e016c02c8023002e0c8c0e080370ffe0b0c15f836f044e37ac3cf81651aae150c26b403781ce188201ac0e70c921882010c037004202fc02c805700aa00d40258227152a0514593404b80ae016405f8037006a05a419182dd0006070401780e700b601541dd84d708ea01dc175804a80ef000c0e084bf006100de06a8069017e0a54073827f00b601543e087bf00ee02840488651044e0ee41dd8429094e185c69f866e806b00dc01080d500d200bc05f805b00ae01540a482eb059221144108157044e0ee401a815d14ed00d602a805b017e00840a48157044e0ee406a806905d6211414a88550c92000c0738057029a058419181c1169e06c45a18af90cfa3a242ca803519d60fa456f8835168d058601780d500d2208442281a902bb0d34409843d1075055e02c805700aa055c537832302a22c6a0a4cd91005e1fcc27087f6806f0b3401b809181ce0b9201bc2cd0042035403480bf052a09fc02d80550292051401b83b9077610a46c888050ff6200c025859b1c22185a025c02f0fe61fd4260883a806f02fc14a805b00aa164c11385ad19c22a5c3fe88050ff6200c2938df30aca069a010c0d500d219240178003017e0a2c073805900aa00840f3823105862e746708243014205741d681750062135c23a8161064619c40c3803700960b343f1404b80b6015c0c0804b01222d1459f86e11629012e02b8b4900961b8458b418180ae2d0c59e86e116250246201805700aa00e41988ccd01221cac53a8bed135500de02d805900ae06040a28b3316622b745968037165d060602d805900aa2a8452d8a9d153e2a6401bc251006d058606a81e7057a00bc0ae80e702ea135c0fa847500b2015411883ad00d2028401080bf05162e7412181a9151e060402d805702d2060c0b08151036905a602c805702d205440a28b1c8303016402a818500720684198818101222a8a0d0c05b00ae01545ac81451561060601c833108063334048872b17da06020c2c6850651060602b805513560604540868514e90606166814117ce2a220bac05900aa079c118815d075a035403480a1004202fc1458b9d04860af431e8003014e028c02d80570046141c0e0874517d606a45478685007234b469e8d611bf60f740ba8cdd02c205a40c18a9302822a020b4c05900ae01545388141150d058602d805700aa2a3453c415d81aa079c15e863900d2028402c8055046216b40018649005e02fc02b80490646070433e8dcb02b7355c34440a1857a18e431f805900aa08c42d6859319c22e7401780bf052a039c02d80570f821efc3d687b90f761ea43d3820b0142129c25081c28143149c6f9878d0e9e02842318db481ab014406a85b1017e089c00b80e7005e007c089828b00b2015c6cd832305ba056c6d782090fbe1fec0f487d882b7015c02c80bf002e039c017801f0226366c19182dd02ae201417687de82af05746b38b2881ab005c073802f003e044c00180bf05160a5402c8055004208c410180511b36070441b405181ce056c3e0402f8006039c01781b70c4100be1ae80e70c4202fc1458017014602240018295014e015c02a8109179a0b0c0cb8d23044e0c8c0188d55005e01443ab82eb0ac500be07387c100ee06ac3d3400381ce055c06a802f01ce02fc051805b00ae015400f80170006043c25e84511a76012431c81c90a2e0af411383bc81ab005c00f80e7021a058406a40038146015c02a80031b3613040e4416181ce056c00b801f01ce043417680e7017e016402b82091b3605a43ef402f81ce00bc310415b9b221e3c3d240d58fde039c3e080bf00b2015c6cd832305ba208a039c6450cf900be05f829501ce016c02c8057005e2f343ff82c3057e089c6f580730f8221544168805108a366c08e81d5064606945a74073817e00bc161822700b2)))) (q (q (ReplayFast.packedGroup 6 0x23401b8019017a166474840bd800204e401b8e8e8033000409c808d00f225cc11d80190b2613141b380bc811b01e4046800116a608ec10c40bd89a601b4067408d800201e400c8037017a166c4a4808d1c6d02f6000813900f2006401b894f011a0a6a056c2d50b3202f2046c4d3107100b612c84f104ad0006016808d0b3616640008079006e08ec5d0402d811a166c2c9800100f2132400c803d006e02b472984c90c8e2b9c296802d1b9902361748037011a02b600080790992006441c4001806e0004056859904f613bc47140ad827200dc6fa8139006e13bc681408d827209b2000c0ad000a2d4c066808d006e0364726811105da03bc174829100010366036807909a602b406680cf838a081c06c8114819b07fc03240ad806e02b42cd82af00f204e40458296815b01e409c80ad039213bc0df40ad829e022e0e2817680f301e400c819b0116033471f408b819e166c01b82f480f3066c0678599003200dc2c9808b00f20d8c17b82f881170a3c03cc0370336033c2cd80190b2601e41ae82f7055d01e633680370336033c2cd80191a920bb4056828b0526022c17489c51266267444680790856133c57940ad8b3604e401b82e9138a164c4ce888d0856133c0f5806d028602b411942d785ae12d425d888485b70c0416d89a4860312d425789a0819b0d8c2c98cd116a6179450283fd19ea0ee406686dc819f04e401b80ce85f7292c2cb8a4e85ef133c39d428f806e2d4c174828e85ab247c2cb891a850b13944f0419b8272381417b82d516a6066a053c43902d605b2021c03713a2165c4ea4019808604e42c980a7050a179421e844116a60d7c6b2853105ee006404283fa85f30ba413e42f785aa166417b84e709de244217bca1909d623f2142c0a7050a0bdc17c88ed0476137c47742f989c613a411d890285ef13c427284eb047627aa10cc219119613b4464421989de38720a7c14f043104ae25a84ab12e1029e01b80a70b3604ac21e82f585e22344275897c85e30ba413ac9c509d62382095c0a70b36257c01b82e9133a13c447040a7814e04e401b843d019f033c0958e96819f04ac4e540a7827209d2021c043019e0bc401b80a705e6033c17880370272029c13942f1819e10f417842f38b360aba178c139052d033e1788043819e010c6df42f185e6034417842f385e6166c4fa42f382720bcc4c184df12f10bce09c803705d2272c26f89c080e3199403842f185e2066e2cd819a85e304e416a42e58832106c343412b89d6239c17488d480e30e242c980710a720d4c1b0802b025601d216ac2d511fe13ac50e42d589ce13bc48a416d8c0e31820b5c449071213fc63084c1198e127a06cc16d01b205aa14bc29705aa166c10cc21913cd0a5e0a7859b052d0b8601b89ad0b36269a16fc36314150b761ae83fc85b712ac4d94289877a0efc1c1836e83c310ec2fe862682730a2401b8593059201ac09c81e085b3194470942838c9a0a0a16bc88b0972269216ac9e511f50b4614782e91c7d0b3e1748278859701b4164c29516e608d2163c109036e0afc162c36506aa04ca160c2e9002725640098966855b0ab44cd84ed13490ae614c81fb03e20082156c4e909ce265a055c06d01550a8631f82a713190a6615e82c3020a04ca010c13300420afa147c28f09d613c44cd429789de13b4478429190ca220a147c8d909d2237a143c3870a090a1601b8285050e387c01b828d85d20a12144c5fb03c10a1e27784ed05d22322142c285132e13c446d428589de13b446c40638cca018a0cdca370336285a141c64f0ca226d2140c4e309d228d213ec2ed111d09ee17489a884f30bac43c427789ca28fa13ac27511e6138c485427589e213944f8427384de09c6174829a84df253c136c2ed112502de5e380fd0372065c05b819084c313c4272899884b703e415f4259920a138c478425789ca27b20a7c4ef029d095601b82ae84a707040b34251816a24ec49c424d95e2337c3434241858e32f430183d2847f03740874045808201140cb423d86d2359211dc363099208ea033c1fd00cd08ee2c9820308d6115c10ec4590411086e2648168833b164c037c5e5033a03dc03740cf8bce033a10cc4f111fd08561458c28841b25fc273896a841725b42738982836b06d445b420983fe07cc0154207838a05b2101c5550c7611aa033c5930aaa019c298853301f107760ee8554820335545e1844c803300641b682030b26356c32285510c7618d408042038b2615642a9836d02ad07d626f868c8113006404441eb899e389a0f0c593052a076c31341df80b6190201ec365077e00f423941dd84360ee20edc43b089601da07cc10b01f1076603f807683ab138427389de83a313c427188f68203040423841cd839a21bc2598962839b12ac25c88708397139445841c985da21820e1cd63084e18520dfc2ed114906d627388a4836313042c9806100ee0e1471340f981f200aa0d7c91909ca28f20d6c293064906ae27288ae8353134c0b441a780da03f42678e6c834b181403b41a1830a08ca0cdca3709de243a0ccc1c717a5061e2fb8624825f0424097846c82d307040b48e6e830b0a4c03b41839bfa1a220c0c74d0eca195a0bacbd500ed04f623380f902ca1902073c50300ed0256191813c802f02540a2801714c20f7c1f28a5e81371984281809a8123) (q (ReplayFast.packedGroup 6 0x280401383d881ff24742728a4081f706e407d80fe83cb30c462041df8266096a0eec3d100ed03fe07f832882c70af415280b8817b2d745ba82cd017903fe15f80ff02c5075610b823282e72ad40b98a8309b628b20e8c77f17a6021208eca09023a26ba0e4c28113de137c4fb416b83a20a1447540d782d613c406b41bf837e233427088ca837f13bc27289648377139427188ee836f1dd471c41b591be13944dc41ab8b86398a05ac0b51261067670b8940833706d4321844e82f728cc272890e82ef2494273892682d7232427188cc825704ac4b184af12cd055e13b891a8293139444c413d90ba138c42c410790de12d443a40ef836e0d6c07740f7820e03dc0ab4005800a07e42f38265172216c41174139925a138449741358a7a37fa097c63905420e04099412384c2236427188dc824316c40bb40758b6201d208bc5af05bd018e2d28062822b198409140ff85a6048207cc4570ed103d6261814881df03d414c40d789ca256a03dcc9d1bb204d203cc5a71d59000e03c81f7173a01e40fb864901860af4145800301ae339403d832c81b3197c06c407980f2169c0bb407980f2025e2d482950c3617ec6b580970c4d0046036801081d3140c0ba40d982ca077a067c4df09d62412066c0cd09de138446e40cd9346139446d40bd970e0bbc5ba40798b5a01e415c85370706197c04c85870d0a181403b81bd0199024e12880931c6608e40ea4093812608e44ec84df13b5029e71d84e71d4d024e5088a1a80f301e404e88f8804b04cc0124079858e01e41518b9d105205ec501407983960d7403c402f8c7e116422b802e80f316b432f80d500f2024c31f863d054a11c407c83830692161c1dc806b1155024e32482bd057e07ec09e40798b5a2f7401e863b0c7e116422b802b017e01e2046c36506aa03e402d883080f3084412381e480e311ac239845701f101a632080dd01d1019e03480928087134c05e40038bd203fa000c59300f2000c02184d302ee05a4000404380ce010c2cc8071006e02344d484e7138d023601b806700e2029c03c4067800601e407280d90001000e021859900e200dc033808d00ce000400180790b2608ec0b5400380861664038803700ce000c04640cd8cbe1a1c1968605030902ae1768882800701e401b800300e2029e5a982ac80cf06fc03c400380e2010c2cc803700ce000c046c27d1295000e03c806706c6164c7568001019a07cc00180f704120e0c296805b069206742968eb507ae0774210858a80cf019c03cc071008616642cd8037139e023403c84d3014e05a4067407980e2010c01b859b0272271403c80a7811a010c01b80710b36029c08181251376138c4ce408d808600dc2cd82af006e010c2cd80710b32273c09c8593011a02ac17084ef025e2382055c0370086166c038808d01de238427289ba811b00dc021859b00e204e44e280790b3600dc4e284e9133a0d740db859b006e09d203cc4e705c101c60388079011a029e0d38000811b01c408b807980e201e4021859b006e0abc17582c70356217a038c07100f2010c2cd808d014e25a2008c1b90021029e27386d8811b01c408a807100f2010c2cd825480e3029c04680ab033604e401b80708157029c03c80430b3602ac0dac643142d02ae2cd84e70561029e04680ab09a6029c06740ab80f204e42c980ab025f07ac0e082b90e8a30a421e852107060d4c3428e1a815701e4021859b05d6228c277885e811b01e402185990b36288404684e7149102360218079027213bc04680ac814f06ec055408d827216642cd82eb1176022c0f54079814e01e40468b5301e70ba4745408d811a01e60218599014e06fc03c80f301ca0b3a079c0430b32029c0df82e9041903662678103101d029e09c81bf00020364053800516a600dc07984d3037601b445a84491d4a3582079c593037e000411d816b01b306fc00081a9037e010c2cc82ce808704e402180d9025e03cc03c81a7006e06c60d889ca81e704e401b812f01b2272c07982c70363139c4d6412f81e6010c0d3813901b204bc0d880f301b2010c09c8037036a01c642882a701f601b40dc80710242058a0dac2c705f6139c51141b1808603cc0df80e501b204e4097c2e9041503ce06c80430002045c0cd402581e6009401741158352000206cc0d900862f540d840d9806e010c26981c500da3322021c139006e0364021826e81b304e4138804381b20b1c02140ef899204ba021c139039203bc0218037027206d417584e71395010e09c81c90086027408a404382720724175809d008507ae614828b039717ac3cf41c9837e04e401b81c91b3a224a0e4c139006e0bac176894e837f164c0bbc1fd00ea0af2053c0a7068501d631e82a5054e02a475b40698ffe2f84034810500e905ae5a981c1185205ac6dc806504be065c0c980db022505ae575804501830974060414f9732117a0a1cbeb074239ba033c36300cd024e3ff8be100d2024c15380a881b304e401b80d9027200dc0a184e51381050e09c82eb0395045646088bc81ff19240fb828b0b8a344406b8264813b027401840ef9d7a0b8206cc86105d6239a067c0370336134c03680bd0b2605ac41540bd838a3322046c52d0b26033475b8be100eb0d5c09940718b2620ac0388665071214e400c807502ca374420d8100803307ec07f40018002) (ReplayFast.packedGroup 6 0x9c07f80bd000e16540824007833201dc21c85010a3614846e781e70052081c00e817f071e07941d383a904fe0c8c0b98801132a001c49a401d840e1d343b283c11156007427085bf09de2422014c76b16c6295200eca29145617bc00e40278006068c00b4025800606640358021002e07f401740218006005c0f8808d17b2088a00ec90113ba285408e81711631006603b823f0a02335c29e4017802a000c0cc809d0c920b0c15e86390c7a0a9403b815501720b9428080950a410056001819900d600a4013801d011a043c03380c3057e18fc31c863d00ee0054280837f0d0e22ac0ee4003800601b400b81b9016203ea00bc003012e0064012812117aa01b400b802103ee0214026835300e218e402c82be80e301dc17283cb07ed01360368bd5024200640128021005f07dc0e540218c920af40b1863f0c7a0a2c03b837f02163afa001c07503e207ec00181df004223e2001c0030cc2197c03a8bd9005e0b1c07084d700d60764026406b8b6a0a540f08076805f009c0018639057e197c325807503ee005c0f881fb03fa2f64324810f06aa01c4013810f06aa01ac11d81d10cfa17ac01781d50526016603b83cb046900be25381e70b260eb41fb83c1122e00bc4898d190e0206ba017c9130e02055a001c075002e07c40fd81fd17b21924001802f0056077c010813309ae01ac15f823f01be14f42d6805901aa0ef41c381ed0341016664f82890776076c20b8100805f000c04c807503ee07c45ec8649004e00bc16380e109ae01dc1bf82e504520d4c0ae8c090576065c191804d0b6a0782026c07503ee005c0fe81ca805f000c03a8bd900d600bc26b804d06a603541db83bf067e0dfc11383f701460cb2026ce05005f01d400b806b000600bc1aa804d057e03e431e807b00b207cc28286870476181a02cc293044e01dc1bf805880f716b41c1805987723ad41a4404d804e07ec0fe81f703e2192415d80d9068e08ec11a8ebe800701d400b81f103f607f4324804d005604cc22e8dff000614f2026c0270702116c098898d041212f407088f8802f19244268059002e00640058bd5004a14ec00a86391a220af415f807b064e01346a2822c80f700a4097404d97aa005432f8e5d064e3514113807703d6180c10f40158a7600a403b804d0c060f4400a401780b22f64324807503e207dc0fe8017058e0ae407084d7016601360578077048605d200bc04d0b2601d40fd81fd00b22f6432480e90c72197c15f801709ae043c013806b195e32b41b7406b80d60894107401780ea07dc0fd80e90c720afc0e8800b009a07f40f8805900f619244268bd903be0d5426e865f0b26005c3408243043e33d41e8807702022f4200bc9fb0b260ca41938dcf176e2ebc112810107720cfc00b8d6d05c602b445988ad09ea22e2026c07503fa07dc0f8805917b219240ca804d058e0ae426b80b38016038442680b3025f1a04121812f00ed02ce0708327044a351411380b2809b01345ec8916809b01d40fb81fb032a18e415f800b0cbe18d40f8805900f616e45ec81c9009a135c08780db03fe1a041218d311c0907fe19382431b9e089c0ff41c980ea07ec0ca81fd03e2077c1aa84dd0cbe192c31b81e708d6129c337878d0e9e00b468981c8832b01d40fb81f1015e090c07482b901c201dc0bac603025f0f4410f40e991f201d40f881fb0c92077c01783550a76190415d847080b3016433080e919ae05d202cc07500b207c40fd812f11f101660fb8661015e07c412181fb0c920ae4013853b00b20aec0ca412f8c9212f40ef812f00b108ee2da82c8846b0d4c0bf40ad89e202b204bc06d0b6a025c164423189ca27ca0d1c1f1011a08c20b9c2e302e605140d18b4e811b023401787da82c7338459d81628467216c27784e110b9088e111836b113e08c617580cc832b08b40be8194845f137c45941d986a603541148cf506fe07641fb4229876a08a41db422d879e336210fc53b0ba9085e51a84e1143107961d483a7046505fe06a81e507ed05861c383b4816719f403b837f02fe0eec1de81610bd60cf405985d4840f290c2708a2882ff0d4c06a83b8820b24842728a42817b248c2728a4680eb192467082c3057a18e431e82a5020a055403a82950b6a08bc10b85fb02fd01d632482c3057a18e431e82a5020a055403580750c7e2e7405e8077065a0dfc0f9818d0f3e081c12182310bd6042e1a983cb069102f616182bd0c720a94670810500d62f5c31f8b9d056a08ac10f828b0486042c1638077012a18a4118820909ae013405e8001001902f65ae80bd02822d92108c4df148507fe5ba8b8716ba2d843758b8a83d733d419c83d1089a0ed2082c105052a16d411a4105857a33841528105046a08b42d68216820b0a4c0858299020a0dfc03b410582160b1c15e863917ae041426b8b9d054a0a2c1218299052601d431e863f00ee08c40b081dd86920d4c0e54161867205841db410599c20b0c15e810b0532041410881ff052618e431e863f070204bc1d3834903ba01dc1e581ea84230a4c2d68383034a1bba085c2c30422042c47c42318c7a18e43018687083e1752108c293057a18f431c863f0586334c09982c500ee0dfc0cf8348841301dc1c285030949081e13182690bba35da0acc159094907fe15e8231054a085a0acc159093907ce5db832c83d7))) (q (ReplayFast.packedGroup 6 0x82c2cd82e90361002604185db1a96002457540258052033a003c089000e0854015808901ca001e044804f02d213240038039009602ac2718024809f00e40588007016613a443682eb127d012e0ce82eb00d213b44364039811206a40448007016e001c00982e90559001e0448091000e00ae05884df004b02b41748e9a800f001c7628088800f030c21f8089000e0094014c1bd0bb62eec03040258112001c0dc80bd019a06f403b8025069628ec3288079013602fa012c089000e06f40dc802500ee059c12380bd0a52033429f803900961984073809b00b20454172805f005217b410083f5010219ec07184a508ba00ac03c866f0e0201443c6879303ce0adc3b3804e80f31944326827d05b10146294866f0e021e343c981e70ece027c027c75b1b12195c10285671251012e0038089037206f40b3824700ee014433584d70096197c17280a0809719ac26b80bd019a0a0c380804f0112059c0498b06807301441ff80bd0112033429f863505ca017c0148081031201e409b803900960a0c51d40798c6a18c431d80e701c631a201cc0bd019a19ac09b84d700960a0c3808039009f0adc2d58e98807300e45888b09160e2c3c57f8b01017609ac0e78333009d014605e8089019a19ac076818d0052192c32f86610cde1c0426b80eb0f1a079c127809f02ed00a6172805f07ed009604481b904fe025432f866100f1001e04480cf000d00462d588a8800f186c044802506960ca41968011017a0334003818501c228ec06b865107e602fc06d867c80230224194832d02ce0094069807f07e619f45dd82fd174a004403b80d500a20e1401440d581da01dc13f80d5034a1a14212815901d5035613f868700b2108c075862f04421642069c197032603c40be402581120094067c5db06522eec06740258c360092008c7e90021014616d82e90255009604480d5004a0bf41fa8bcf033e01da012c089065219ec01280510102035a012c67b0112059c06a832d04fe19ac29f8197032201fc03b80d9004a135c050807980f203a41768e6109ce01a2028c08901aa0cb413f866b0a7e03b40288113019a06146c380d309ae03ac050c5ad02c10146076808902ce03540788051098e05f4050811502590146196827f17aa01b466484a700a203ae14180eb1af101462d68165034a0142075c09f01d30324141866f0f261a7c074409f85d2027c09c40e98416184c2f7820c80bf017c0bc40e585160212071c13101c6034a06dc0e7022a18ca023c0db008d03660c58011004b026c0be8d2d0049035e18e8c44800f18a400340d381360092067c31d188a01fc030c06100ed00260de8077079a10d400440cd85ae0ba408384b90976259a061c089012307040488501030a01dc195807f006102465f58443086e01da029c053038239bc1958090818338840af40618bb6018473c40bf8c9e250c17688868113000c04480a381460ba446740a38112028a056c8891289022605f8089018202b405c40c18112137405fc003019a0ba40df40bd91220322056c35d015902e621e835d0e2213243ed818f0a463b3c3bf83f6815b2e7c3ed40a3836a13ac26f88dc80c7028c4a5806304f102a600182ae812f0ba444040658152025c056806509d623b2056c4e90153025c0548037012e392c04b80ac816713a405540b19cc23a62055c2e9015502b62788e0a8153000c71f4099806e0004001808d0132028e2eb85a9030d026633582e905da35b204bc089063e025c0e18076812f071c0d6408d85e609ca044c0890006035a03dc00300f50226174812280f701ec09e84f1029101ee17582ed118e13c449f40798cd60734174814680d3054c442406589be06ea011c4570045018e2da82ca80b319842818686803f0acc1a34005800a174400f80630a5a01e42d280650cce395403d8167048e01641ab8645023e01a4054408583720cb203dc07906ae0d8c032852d0c8a07040a1815b09fe053a021c4c9008501d631d80f708e1018e002831f00c501c603d807480c700142e88e0f00e1007e002831f003e0d8c03c81170ba201c4002401f9c0a001418f8005010a2dbc29686670c8a018c00f8b6c810b1744002807100d70a5403540638426018a03dc17d011200c203ac1c11ac101c6331818280b30aac069403183823112002c03105160012018c031035601d42e88031000601c4174807b010a059c17480c90ca219bc3c6870d1d0e0ba4175887500b203840dc816f1ac101ee00182c1006301d410d8071000601d403d81b70ca205a42538c2904fe023433787930d3e185c2148beb0a0200c2046c2e905d6005c43e4059924e01644a94085904a0394746407b8bbe01ca03ac07b00ea0a3203dc0750006086203ac07500060b4203ac5b106c6132410140718b26369c000406b8bbe16bc223406783021daa030c60300ed016614f82fe8083010406040518cbe35a470182870b0d0136026890d09c623d2026c4f10461012e31e80ea80870184291402f819e05ea014c0e702b1009e6a185d2804b117409a402194ca05aa00ec1f5042d00665068a3909c22872003cd150321000e025800303320054003801780da03d4021401580ee002e0308050800f000c00b81f1011a08cc001809d033201ac01080250c92002c00b81fd03f6005405f81f1011a04cc15f80190cc2036c0fb811917b2) (q (ReplayFast.packedGroup 6 0x1a000c0010099001e0008e40800b000400240039cd6000c004802b000d0026009800900ed001e2f28009000e0d742358033002218ec2ab4009802a00dc004801300fe001c00782f0802b04940818009000e233a009c0070012245a007c4cf00450026007808b0011003e2f485db0171002603a8069007e132400380030051001e163800700120062003c05502120d7473480630029001600980068003000403080010366005c00086450006001400e8037001e17642978027006a007c0eb82430481003e00e80370036000400280170c8a008403281c10cfa011400781d70049008600d801d005a02940388020805b007401b8001003601ac00280170c8a000c0a6802d02da008433e8031008a15342a7803b10820ee4062824c805b027400dc0370036000c051401b80360004002801d037202140208c448037000433580030b62006a012c645000633a402d854f0a9611c406e8a0e803b02bc00bc01d005e00943318016803b0074000802d000a0094322867d046e0114622884104be2fac3418c46805f00b4331807a803b00040168005004a0714017854d003900be0398000805b06cc00040258cc6000400181b301e606aa000c003000200bc0018063000200b401c802502ce311401e8191005a00e4000802502ce05f4036811a807b0004016807701fa0032012c001004a00e403b802d006e000405b800c8073000400181e3005f06e4031402d8002085400080390e8a0c740708070800300bc01b8001005a00e6001808b00c500be01b8001005d006e004801a80570024027401b8072014400340158012001e0038046801f070431f800f0036023c122815f15dd003e22c81c1007a119c691819102fa097c1954007927a141c00a88c5000600ac021800710d606cc45f82a900de019c007404380ae218a00ac0151136176c674804a8033013c019401589c622ca009c0030013005417382eb0012004c33a85070105004e00a82e705d600240638012802b005409d85b70071005609d80390b62010c176801500be017200ac13b00860bb401c8037009200640b481c1185208541d984c1026e089c00a8058809300dc02182ed0091010e09d80390b6e04ec01c80090b62018a01ec053007a010a037c06f00f2013c006406f8cea01ba03cc0c700df225c001802b006e025a008c01108e5019e2c980808027004c4c280830ce9004e467803700fe251c4be82eb002621d4734800c80bb019c00440558b6201ba00ac0151269013e26784cd0992013c023405180060ba4015404f89921334267805d099e39fc26780030366018a021cbc1108200c201ec21b02cd00ae01e8877036600ac43b803d807a2f6443f402b8b620074015403d8a7e018a00ac07913a500260018015001208540cc801900aa13bc02840098006390c0018985027600541458e6500110056044813b002a000c0648037027e164c4a885ad0b6a02344c9808700fa3a044ab401580060224049803d0122318400a8c290086013a00ac13b000600dc1158293002a04dc0218111029502463018185065900f600189850122009401e4091800600dc04889508127024c001801909ca25ea027c04f00a1024e00181c1004a00f44c24087806e04fc4a880c900fa255c057830904a618e4060407d84720a7c329852b0bde021c3ac807c811304ec0444009801200f6274803c80130a2c00180d103a6099c00481ef0491024617582e71c850226001803905d60b9c6f6808180720074044805d05ce0bac001898480bb00dc45c8e61000621d201cc01d006e00e402e808101122732040c03705da0202044c01d1752020e266800c8103000c4a340778006018e01b8001055d017600e800d09d6137c02e805f099a2ea202fc4df006e270a02ec039006e19ac1768019000202a401b80ef128900e601b8673112a0004446801d111600e41b184e909d6220c02f88568073003400ec039003a002c02e867910c5017633c801d0072015e27288b280ab01dc28084390e210146040896e807b00dc4cf8960803b000c02880390cf20b9c0058019003a002c02a84c9087a00f401440558cf200e402882e700161d4400c40518072002c33c8019006e012627289c28073002c01b8088803b13bc4b7401980320b9c175800311ad006601b88e905da000c463400b9852002c0c240118222043406f846a800f015c0e080830bd2022c034800700b9003e14e81e90ed608e4024874d04fe1c2c72c8326801b00e412588f913c6000c00880630bb617842f2800f1cbe024c00c819b03d201540068659003a16540284063800600446ca800d00ab0ba401b80a6807300dc47c89e304a2018c01c800d0002066a01cc055000605dc6cb84d5016a0b9c01c405580aa278a046c105012a024401b89d70352023204ac003131d02461088a50811b0b9c4614081806e0b9c4d7407f806e000203cc1e90006254203ac4c9006501a621e82dc80cf00dc7384063851607e40e9406183f2032c002401386be0d8c009405f80ea08f2011c023024e0874728405980b22a140a28b1a80b305040a88a6e80a317bc033404f89de235a025c8a709c222ca023c22f117100e643384e710d100ae43a84e910d900a65ee81290065001e0418d21008e064a000c003011214fc0038597000200a4711809900c500a604480070b3614fc04681a9034e) (ReplayFast.packedGroup 0 0x5ec80050006069c00040038002002c006400180020014045800d0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24709 : (runProg 6 (evenMask 217) (s24709,get4 s24709 0) p24709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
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
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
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
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h46 h54 h64 h69 h79 h84 h87 h94 h96 h100 h109 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u96 Z3294 96) 126) 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24709 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4354,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z910,Z5744,Z910,Z910⟩,(R u7 Z1981 7),Z2863⟩,⟨⟨Z291,Z4799,Z291,Z291⟩,⟨(R (R Z1203 u20 20) u32 32),Z6763,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2207,(R u127 Z3255 127)⟩,⟨⟨Z481,Z5019,Z481,Z481⟩,⟨Z1484,Z7064,Z1484,Z1484⟩,(R u127 Z2435 127),Z3566⟩,⟨⟨Z657,Z5399,Z657,Z657⟩,⟨(R u100 Z1793 100),Z7679,(R u100 Z1793 100),(R u100 Z1793 100)⟩,Z2657,Z3830⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1003 84),Z5774,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R u71 Z2019 71),Z2914⟩,⟨⟨(R u7 Z317 7),Z4861,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1265 121),Z6813,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2239,Z3351⟩,⟨⟨Z515,Z5049,Z515,Z515⟩,⟨(R u127 Z1592 127),Z7195,(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R (R Z2504 u110 110) u128 128),Z3633⟩,⟨⟨(R u7 Z716 7),Z5464,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u100 Z1855 100),(R (R Z2691 u20 20) u36 36),Z3974⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1058,(R Z5826 u109 109),Z1058,Z1058⟩,(R u100 Z2069 100),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u71 Z363 71),Z4895,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1339 u94 94),Z6887,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u100 Z2273 100),Z3427⟩,⟨⟨(R u28 Z552 28),Z5317,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u65 Z1700 65),Z7233,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2576,Z3694⟩,⟨⟨(R u96 Z800 96),(R Z5485 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,Z1871,(R (R Z2741 u54 54) u61 61),Z4042⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4748,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1121,Z6726,Z1121,Z1121⟩,Z2136,(R u127 (R u121 Z3056 121) 127)⟩,⟨⟨(R u65 Z424 65),Z4960,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1390 u92 92),Z6909,(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R u62 (R u46 Z2354 46) 62),Z3501⟩,⟨⟨Z585,Z5371,Z585,Z585⟩,⟨(R u100 Z1751 100),Z7393,(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2623,Z3799⟩,⟨⟨(R u65 Z854 65),(R Z5709 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1928,(R u126 Z2812 126),Z4274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4414,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z5759,(R Z940 u20 20),(R Z940 u20 20)⟩,(R u7 Z1990 7),Z2878⟩,⟨⟨(R Z296 u69 69),(R Z4805 u109 109),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1208 u20 20) u32 32),Z6781,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2222,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩,⟨⟨Z485,(R Z5032 u109 109),Z485,Z485⟩,⟨(R (R Z1497 u94 94) u125 125),Z7124,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2459,Z3586⟩,⟨⟨Z680,Z5405,Z680,Z680⟩,⟨(R u100 Z1799 100),Z7723,(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2661,Z3839⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4603,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1012 84),Z5781,(R u84 Z1012 84),(R u84 Z1012 84)⟩,Z2030,(R Z2930 u128 128)⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R Z4868 u109 109),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u121 Z1274 121),Z6857,(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2243,Z3357⟩,⟨⟨Z522,Z5203,Z522,Z522⟩,⟨(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),Z7206,(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u92 92) u94 94) 96) u128 128)⟩,(R u57 Z2512 57),Z3647⟩,⟨⟨(R u7 Z723 7),Z5468,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u100 Z1859 100),(R u84 Z2699 84),Z3994⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4695,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5838,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R u100 Z2074 100),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z367 71),Z4941,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1346 28),Z6892,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u100 Z2279 100),Z3443⟩,⟨⟨(R u28 Z556 28),Z5321,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1706,Z7260,Z1706,Z1706⟩,(R (R Z2586 u54 54) u58 58),Z3756⟩,⟨⟨(R Z806 u79 79),Z5490,(R Z806 u79 79),(R Z806 u79 79)⟩,Z1897,Z2758,Z4086⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4777,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z1128 u94 94),Z6743,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2177,(R u121 Z3060 121)⟩,⟨⟨(R u65 Z431 65),Z4964,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1398 28),Z6913,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u62 (R u46 Z2362 46) 62),Z3517⟩,⟨⟨(R Z596 u92 92),Z5376,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1755,Z7508,Z1755,Z1755⟩,Z2637,Z3805⟩,⟨⟨Z882,Z5715,Z882,Z882⟩,Z1953,(R u126 Z2818 126),Z4295⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4541,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z947 84),(R Z5764 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u7 Z1996 7),Z2897⟩,⟨⟨(R u7 Z305 7),Z4809,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,Z6789,Z1224,Z1224⟩,Z2228,Z3318⟩,⟨⟨Z489,Z5037,Z489,Z489⟩,⟨(R Z1574 u32 32),Z7163,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2472,Z3596⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5413,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,(R u100 Z1847 100),Z2665,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4631 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5809,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,(R Z2055 u36 36),(R u121 Z2951 121)⟩,⟨⟨(R u7 Z339 7),(R Z4880 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z6868,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2249,Z3384⟩,⟨⟨(R Z540 u79 79),Z5215,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u1 Z1663 1),Z7220,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2541 121),Z3663⟩,⟨⟨Z773,(R Z5473 u109 109),Z773,Z773⟩,(R u100 Z1863 100),(R u100 (R u84 Z2708 84) 100),(R Z4018 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4703,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5845,Z1082,Z1082⟩,(R u57 Z2086 57),(R u57 Z3022 57)⟩,⟨⟨Z386,Z4946,Z386,Z386⟩,⟨Z1378,Z6896,Z1378,Z1378⟩,(R u100 Z2285 100),Z3469⟩,⟨⟨(R u28 Z563 28),Z5325,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1735 u36 36),Z7266,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2607,Z3778⟩,⟨⟨(R u1 Z823 1),Z5496,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1909,(R Z2767 u125 125),Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4790,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),Z6751,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2187 u110 110),(R Z3118 u128 128)⟩,⟨⟨Z467,Z5006,Z467,Z467⟩,⟨(R (R u28 (R Z1419 u20 20) 28) u32 32),Z6987,(R (R u28 (R Z1419 u20 20) 28) u32 32),(R (R u28 (R Z1419 u20 20) 28) u32 32)⟩,(R u62 (R u46 Z2368 46) 62),Z3534⟩,⟨⟨Z609,Z5383,Z609,Z609⟩,⟨Z1765,Z7603,Z1765,Z1765⟩,Z2645,Z3821⟩,⟨⟨(R u84 Z892 84),(R Z5729 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1963,Z2848,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z997 84),Z5769,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2012 71),Z2905⟩,⟨⟨(R u7 Z312 7),(R Z4851 u109 109),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u96 Z1228 96),Z6806,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2234,Z3326⟩,⟨⟨Z493,Z5042,Z493,Z493⟩,⟨(R Z1579 u63 63),Z7187,(R Z1579 u63 63),(R Z1579 u63 63)⟩,Z2498,Z3610⟩,⟨⟨(R u7 Z707 7),(R Z5456 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1851 100),Z2671,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4655,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R Z5820 u109 109),Z1032,Z1032⟩,(R u100 Z2061 100),(R u121 Z2957 121)⟩,⟨⟨(R u7 Z343 7),Z4887,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z6881,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,Z2258,Z3390⟩,⟨⟨(R Z545 u79 79),Z5270,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1692 65),Z7225,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2548 121),Z3689⟩,⟨⟨(R u96 Z796 96),(R Z5481 u109 109),(R u96 Z796 96),(R u96 Z796 96)⟩,(R u100 Z1867 100),Z2719,Z4026⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4740,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6713,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u121 Z2119 121),(R u121 Z3046 121)⟩,⟨⟨(R u65 Z415 65),Z4955,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1385,Z6900,Z1385,Z1385⟩,(R u46 Z2304 46),Z3475⟩,⟨⟨Z576,Z5363,Z576,Z576⟩,⟨Z1743,Z7277,Z1743,Z1743⟩,Z2612,Z3787⟩,⟨⟨(R u65 Z847 65),(R Z5543 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1922 u69 69) u109 109),(R u126 Z2803 126),Z4194⟩⟩,⟨⟨⟨Z267,Z4794,Z267,Z267⟩,⟨(R u7 Z1146 7),Z6757,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2196,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z476,Z5014,Z476,Z476⟩,⟨(R (R Z1469 u30 30) u61 61),Z7044,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R Z2425 u63 63),Z3548⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5394 u109 109),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1789 u36 36),Z7655,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2651,Z3825⟩,⟨⟨(R u84 Z903 84),Z5736,(R u84 Z903 84),(R u84 Z903 84)⟩,(R Z1974 u110 110),(R u127 Z2853 127),Z4342⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4358,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z915,Z5745,Z915,Z915⟩,(R u7 Z1984 7),(R u127 Z2865 127)⟩,⟨⟨Z293,Z4802,Z293,Z293⟩,⟨(R Z1205 u20 20),Z6777,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2217,(R u127 Z3256 127)⟩,⟨⟨Z482,(R Z5029 u109 109),Z482,Z482⟩,⟨Z1487,Z7080,Z1487,Z1487⟩,(R u127 Z2444 127),Z3570⟩,⟨⟨Z663,Z5400,Z663,Z663⟩,⟨(R u100 Z1794 100),Z7680,(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2658,Z3833⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4594,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1006 84),Z5776,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u71 Z2021 71),Z2916⟩,⟨⟨(R u71 Z319 71),Z4862,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),Z6817,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2240,Z3352⟩,⟨⟨Z517,Z5054,Z517,Z517⟩,⟨(R u96 Z1640 96),Z7197,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R (R Z2506 u110 110) u128 128),Z3642⟩,⟨⟨(R u7 Z719 7),(R Z5465 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u100 Z1856 100),(R (R Z2692 u20 20) u36 36),Z3982⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4682,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5830 u109 109),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2071,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z364 71),Z4896,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6888,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2275,Z3428⟩,⟨⟨Z553,Z5318,Z553,Z553⟩,⟨(R u65 Z1701 65),Z7257,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2581 u54 54) u58 58),Z3696⟩,⟨⟨(R u96 Z801 96),(R Z5486 u109 109),(R u96 Z801 96),(R u96 Z801 96)⟩,Z1893,(R (R Z2743 u54 54) u61 61),Z4058⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4749,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1123 u94 94),Z6727,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u46 Z2141 46),(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R u65 Z427 65),Z4961,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1391 u92 92),Z6910,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u62 (R u46 Z2356 46) 62),Z3503⟩,⟨⟨(R Z593 u92 92),Z5373,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u100 Z1752 100),Z7429,(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2629,Z3800⟩,⟨⟨(R u65 Z856 65),Z5710,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1931,(R u126 Z2813 126),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4522 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z941 u20 20),(R Z5761 u109 109),(R Z941 u20 20),(R Z941 u20 20)⟩,(R u7 Z1992 7),Z2884⟩,⟨⟨(R Z297 u69 69),Z4806,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 (R u84 Z1219 84) 96),Z6785,(R u96 (R u84 Z1219 84) 96),(R u96 (R u84 Z1219 84) 96)⟩,Z2223,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨Z486,(R Z5033 u109 109),Z486,Z486⟩,⟨(R (R Z1498 u94 94) u125 125),Z7143,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2461,Z3589⟩,⟨⟨Z683,Z5408,Z683,Z683⟩,⟨Z1805,Z7792,Z1805,Z1805⟩,Z2662,Z3854⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4610,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1015 84),Z5784,(R u84 Z1015 84),(R u84 Z1015 84)⟩,Z2044,(R u57 Z2946 57)⟩,⟨⟨Z334,Z4869,Z334,Z334⟩,⟨(R u121 Z1276 121),Z6858,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2245,Z3359⟩,⟨⟨Z523,Z5206,Z523,Z523⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z7208,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,(R u57 Z2518 57),Z3649⟩,⟨⟨(R u7 Z725 7),Z5469,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u100 Z1860 100),(R u100 Z2700 100),Z4006⟩⟩,⟨⟨⟨Z88,Z4698,Z88,Z88⟩,⟨Z1076,Z5840,Z1076,Z1076⟩,(R u100 Z2075 100),Z3018⟩,⟨⟨(R u71 Z368 71),Z4942,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1347 28),Z6893,(R u28 Z1347 28),(R u28 Z1347 28)⟩,Z2281,Z3445⟩,⟨⟨(R u28 Z558 28),Z5322,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1712,Z7261,Z1712,Z1712⟩,Z2593,Z3757⟩,⟨⟨Z811,Z5491,Z811,Z811⟩,Z1898,Z2761,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z4782,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u7 Z1132 7),Z6744,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2183 u110 110),Z3071⟩,⟨⟨Z436,Z5002,Z436,Z436⟩,⟨(R u28 Z1404 28),Z6955,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u62 (R u46 Z2364 46) 62),Z3519⟩,⟨⟨(R Z597 u92 92),Z5377,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1756,Z7573,Z1756,Z1756⟩,Z2640,Z3806⟩,⟨⟨(R Z887 u20 20),(R Z5725 u109 109),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1956,Z2821,Z4298⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4546,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z952 84),(R Z5765 u109 109),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1997 7),(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u7 Z306 7),Z4810,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),Z6792,(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,Z2230,Z3319⟩,⟨⟨Z490,Z5038,Z490,Z490⟩,⟨(R (R Z1575 u32 32) u63 63),Z7180,(R (R Z1575 u32 32) u63 63),(R (R Z1575 u32 32) u63 63)⟩,Z2485,Z3606⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5415,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,(R u100 Z1848 100),Z2666,Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4642 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5817 u109 109),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,(R Z2056 u36 36),(R u121 Z2952 121)⟩,⟨⟨(R u7 Z340 7),(R Z4881 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1282,Z6869,Z1282,Z1282⟩,Z2252,Z3385⟩,⟨⟨(R Z541 u79 79),Z5216,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u1 Z1666 1),Z7222,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 Z2542 121),Z3665⟩,⟨⟨(R Z779 u32 32),Z5474,(R Z779 u32 32),(R Z779 u32 32)⟩,(R u100 Z1864 100),(R u100 Z2709 100),Z4021⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4714,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5848,Z1088,Z1088⟩,(R u57 Z2095 57),(R u57 Z3033 57)⟩,⟨⟨Z387,Z4948,Z387,Z387⟩,⟨Z1379,Z6897,Z1379,Z1379⟩,(R u100 Z2286 100),Z3471⟩,⟨⟨Z564,Z5333,Z564,Z564⟩,⟨(R u100 Z1739 100),Z7267,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2608,Z3780⟩,⟨⟨(R u65 Z840 65),Z5497,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1919 u69 69) u109 109),(R Z2770 u125 125),Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4791 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),Z6753,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2188 u110 110),(R (R Z3119 u92 92) u128 128)⟩,⟨⟨Z469,Z5009,Z469,Z469⟩,⟨Z1447,Z7027,Z1447,Z1447⟩,Z2401,Z3545⟩,⟨⟨Z621,(R Z5390 u109 109),Z621,Z621⟩,⟨Z1782,Z7616,Z1782,Z1782⟩,Z2646,Z3822⟩,⟨⟨(R u84 Z894 84),(R Z5730 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1969,(R Z2850 u63 63),Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z5770,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u71 Z2013 71),Z2907⟩,⟨⟨(R u7 Z314 7),Z4857,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1239 57),Z6809,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2235,Z3327⟩,⟨⟨Z500,Z5044,Z500,Z500⟩,⟨(R u96 Z1580 96),Z7188,(R u96 Z1580 96),(R u96 Z1580 96)⟩,(R (R Z2501 u110 110) u128 128),Z3611⟩,⟨⟨(R u7 Z710 7),Z5457,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1852 100),Z2677,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4662,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1044,(R Z5821 u109 109),Z1044,Z1044⟩,(R u100 Z2062 100),(R u121 Z2961 121)⟩,⟨⟨(R u7 Z344 7),Z4889,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,Z6884,Z1322,Z1322⟩,Z2261,Z3422⟩,⟨⟨Z546,(R Z5285 u109 109),Z546,Z546⟩,⟨(R u65 Z1694 65),Z7226,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2550 121),Z3690⟩,⟨⟨Z797,(R Z5482 u109 109),Z797,Z797⟩,(R u100 Z1868 100),Z2735,Z4030⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4741,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,Z6718,Z1103,Z1103⟩,(R u121 Z2123 121),(R u121 Z3047 121)⟩,⟨⟨(R u65 Z418 65),Z4956,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1387,Z6902,Z1387,Z1387⟩,Z2310,Z3489⟩,⟨⟨Z577,(R Z5365 u109 109),Z577,Z577⟩,⟨Z1746,Z7278,Z1746,Z1746⟩,Z2613,Z3789⟩,⟨⟨(R u65 Z849 65),Z5544,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1923 u69 69) u109 109),(R u126 Z2806 126),Z4235⟩⟩,⟨⟨⟨Z270,Z4795,Z270,Z270⟩,⟨(R u7 Z1148 7),Z6759,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2198,(R u126 Z3204 126)⟩,⟨⟨Z478,Z5015,Z478,Z478⟩,⟨(R (R Z1470 u30 30) u61 61),Z7046,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R Z2426 u63 63),Z3550⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5395 u109 109),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R Z1790 u36 36),Z7662,(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2652,Z3827⟩,⟨⟨(R u84 Z904 84),Z5738,(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1975 u110 110),(R u127 Z2856 127),Z4346⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4362,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z917,Z5750,Z917,Z917⟩,(R u7 Z1986 7),(R u127 Z2868 127)⟩,⟨⟨(R Z294 u69 69),Z4803,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1206 u32 32),Z6779,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2219,(R u127 Z3257 127)⟩,⟨⟨Z483,(R Z5030 u109 109),Z483,Z483⟩,⟨(R (R Z1495 u94 94) u125 125),Z7113,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R (R Z2449 u79 79) u109 109),Z3581⟩,⟨⟨(R u46 Z667 46),Z5401,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u100 Z1796 100),Z7681,(R u100 Z1796 100),(R u100 Z1796 100)⟩,Z2659,Z3835⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),Z5777,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2022 71),(R Z2926 u128 128)⟩,⟨⟨(R u71 Z322 71),Z4865,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1270 121),Z6824,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2241,Z3353⟩,⟨⟨Z518,Z5198,Z518,Z518⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),Z7198,(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,Z2507,Z3644⟩,⟨⟨(R u7 Z720 7),Z5466,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u100 Z1857 100),(R u100 Z2695 100),Z3986⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4686,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R Z5833 u109 109),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2072,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z365 71),Z4899,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z6889,Z1341,Z1341⟩,(R u100 Z2276 100),Z3430⟩,⟨⟨(R u28 Z554 28),(R Z5319 u109 109),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u65 Z1703 65),Z7258,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2582 u54 54) u58 58),Z3738⟩,⟨⟨(R u96 Z803 96),Z5488,(R u96 Z803 96),(R u96 Z803 96)⟩,Z1894,(R (R Z2744 u54 54) u61 61),Z4062⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4769,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1124 u94 94),Z6731,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u46 Z2143 46),(R u121 Z3058 121)⟩,⟨⟨(R u65 Z428 65),Z4962,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1392 u92 92),Z6911,(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u62 (R u46 Z2358 46) 62),Z3505⟩,⟨⟨Z594,(R Z5374 u109 109),Z594,Z594⟩,⟨(R u100 Z1753 100),Z7484,(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2632,Z3801⟩,⟨⟨Z859,Z5711,Z859,Z859⟩,Z1937,(R u126 Z2815 126),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4530,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z5762 u109 109),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u7 Z1993 7),Z2885⟩,⟨⟨(R Z298 u69 69),Z4807,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1220 84),Z6786,(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2224,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨Z487,(R Z5034 u109 109),Z487,Z487⟩,⟨(R Z1499 u125 125),Z7158,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2463,Z3591⟩,⟨⟨Z689,Z5409,Z689,Z689⟩,⟨Z1817,Z7822,Z1817,Z1817⟩,Z2663,Z3859⟩⟩,⟨⟨⟨Z35,Z4614,Z35,Z35⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5794 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R Z2052 u36 36),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z335 7),Z4874,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1277 121),Z6865,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2246,Z3373⟩,⟨⟨Z529,Z5212,Z529,Z529⟩,⟨(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),Z7215,(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u92 92) u94 94) 96) u128 128)⟩,(R u121 Z2535 121),Z3651⟩,⟨⟨Z758,Z5470,Z758,Z758⟩,(R u100 Z1861 100),(R u100 (R u84 Z2702 84) 100),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4699,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5841,Z1077,Z1077⟩,Z2080,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z369 71),(R Z4944 u109 109),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u28 Z1349 28),Z6894,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u100 Z2282 100),Z3446⟩,⟨⟨(R u28 Z560 28),Z5323,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1729,Z7262,Z1729,Z1729⟩,Z2599,Z3775⟩,⟨⟨(R u1 Z814 1),Z5492,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1900,Z2764,Z4094⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4788,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u7 Z1135 7),Z6749,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2185 u110 110),(R u28 Z3091 28)⟩,⟨⟨Z440,(R Z5004 u109 109),Z440,Z440⟩,⟨(R u28 Z1410 28),Z6977,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u62 (R u46 Z2365 46) 62),Z3524⟩,⟨⟨(R Z598 u92 92),Z5379,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1758,Z7598,Z1758,Z1758⟩,Z2642,Z3809⟩,⟨⟨(R Z888 u20 20),(R Z5726 u109 109),(R Z888 u20 20),(R Z888 u20 20)⟩,Z1957,Z2825,Z4302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4554,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z958,(R Z5766 u109 109),Z958,Z958⟩,(R u71 Z2007 71),(R Z2903 u64 64)⟩,⟨⟨(R u7 Z309 7),Z4811,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z6793,(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,Z2232,Z3321⟩,⟨⟨Z491,Z5039,Z491,Z491⟩,⟨(R (R Z1576 u32 32) u63 63),Z7181,(R (R Z1576 u32 32) u63 63),(R (R Z1576 u32 32) u63 63)⟩,Z2487,Z3608⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5429,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,(R u100 Z1849 100),Z2667,Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4650,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5818 u109 109),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,(R u100 Z2057 100),(R u121 Z2955 121)⟩,⟨⟨(R u7 Z341 7),Z4883,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z6872,Z1288,Z1288⟩,Z2254,Z3386⟩,⟨⟨Z543,Z5220,Z543,Z543⟩,⟨(R u1 Z1672 1),Z7223,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2544 121),Z3666⟩,⟨⟨(R Z783 u32 32),Z5476,(R Z783 u32 32),(R Z783 u32 32)⟩,(R u100 Z1865 100),(R u100 (R u84 Z2711 84) 100),Z4022⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4722,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5864,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u121 Z2112 121),(R u57 Z3034 57)⟩,⟨⟨(R u1 Z389 1),Z4949,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,Z6898,Z1381,Z1381⟩,(R u100 Z2288 100),Z3472⟩,⟨⟨(R u28 Z565 28),Z5335,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u100 Z1740 100),Z7268,(R u100 Z1740 100),(R u100 Z1740 100)⟩,Z2610,Z3783⟩,⟨⟨(R u65 Z843 65),Z5500,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1920 u69 69),(R Z2771 u125 125),Z4110⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4792,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z6755,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2189,(R (R Z3120 u92 92) u128 128)⟩,⟨⟨Z472,Z5010,Z472,Z472⟩,⟨Z1458,Z7038,Z1458,Z1458⟩,Z2402,Z3546⟩,⟨⟨Z625,(R Z5391 u109 109),Z625,Z625⟩,⟨(R Z1787 u36 36),Z7628,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2647,Z3823⟩,⟨⟨Z899,Z5732,Z899,Z899⟩,(R Z1971 u110 110),(R Z2851 u63 63),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4571,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1000 84),Z5771,(R u84 Z1000 84),(R u84 Z1000 84)⟩,(R u71 Z2016 71),Z2910⟩,⟨⟨(R u7 Z315 7),Z4859,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z6810,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2236,Z3328⟩,⟨⟨Z503,Z5045,Z503,Z503⟩,⟨(R u127 (R u96 Z1583 96) 127),Z7189,(R u127 (R u96 Z1583 96) 127),(R u127 (R u96 Z1583 96) 127)⟩,(R Z2502 u110 110),Z3613⟩,⟨⟨(R u7 Z713 7),Z5458,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1853 100),(R (R Z2689 u20 20) u36 36),Z3939⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4666,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1046,(R Z5823 u109 109),Z1046,Z1046⟩,(R u100 Z2067 100),(R u121 Z2962 121)⟩,⟨⟨(R u71 Z361 71),Z4891,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z6885,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R u100 Z2270 100),Z3424⟩,⟨⟨(R u28 Z549 28),(R Z5290 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1695 65),Z7230,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2556,Z3691⟩,⟨⟨(R u96 Z798 96),(R Z5483 u109 109),(R u96 Z798 96),(R u96 Z798 96)⟩,(R u100 Z1869 100),Z2738,Z4031⟩⟩,⟨⟨⟨Z141,(R Z4743 u109 109),Z141,Z141⟩,⟨Z1114,Z6723,Z1114,Z1114⟩,(R u121 Z2125 121),(R u121 Z3048 121)⟩,⟨⟨(R u65 Z421 65),(R Z4958 u109 109),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z6904,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R Z2321 u61 61),Z3498⟩,⟨⟨Z579,Z5366,Z579,Z579⟩,⟨(R u100 Z1749 100),Z7288,(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2619,Z3793⟩,⟨⟨(R u65 Z851 65),Z5549,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1924,(R u126 Z2807 126),Z4246⟩⟩,⟨⟨⟨Z287,Z4796,Z287,Z287⟩,⟨(R u7 Z1149 7),Z6760,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2200,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨Z479,Z5016,Z479,Z479⟩,⟨(R (R Z1471 u30 30) u61 61),Z7048,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,(R Z2427 u63 63),Z3551⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),Z5397,(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨Z1791,Z7668,Z1791,Z1791⟩,Z2655,Z3828⟩,⟨⟨(R u84 Z905 84),Z5740,(R u84 Z905 84),(R u84 Z905 84)⟩,(R Z1976 u110 110),(R u127 Z2859 127),Z4350⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4403,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z938 u20 20),Z5754,(R Z938 u20 20),(R Z938 u20 20)⟩,(R u7 Z1987 7),(R Z2874 u87 87)⟩,⟨⟨(R Z295 u69 69),Z4804,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1207 u20 20) u32 32),Z6780,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2220,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩,⟨⟨Z484,(R Z5031 u109 109),Z484,Z484⟩,⟨(R (R Z1496 u94 94) u125 125),Z7114,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2454,Z3585⟩,⟨⟨Z679,Z5403,Z679,Z679⟩,⟨(R u100 Z1797 100),Z7683,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2660,Z3837⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4602,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1009 84),Z5780,(R u84 Z1009 84),(R u84 Z1009 84)⟩,(R u71 Z2023 71),(R Z2929 u128 128)⟩,⟨⟨(R u71 Z329 71),Z4866,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1271 121),Z6854,(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2242,Z3355⟩,⟨⟨Z519,Z5201,Z519,Z519⟩,⟨(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),Z7202,(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u92 92) u94 94) 96) u128 128)⟩,(R u57 Z2509 57),Z3645⟩,⟨⟨(R u7 Z722 7),Z5467,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u100 Z1858 100),(R u84 Z2696 84),Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4694,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1073 u69 69) u87 87),(R Z5835 u109 109),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,(R u100 Z2073 100),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z366 71),Z4937,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1343 28),Z6890,(R u28 Z1343 28),(R u28 Z1343 28)⟩,(R u100 Z2277 100),Z3441⟩,⟨⟨Z555,Z5320,Z555,Z555⟩,⟨(R u65 Z1704 65),Z7259,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2585 u54 54) u58 58),Z3754⟩,⟨⟨(R u96 Z804 96),Z5489,(R u96 Z804 96),(R u96 Z804 96)⟩,Z1895,Z2757,Z4082⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4774,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1126 u94 94),Z6733,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2166,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z430 65),Z4963,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1397 28),Z6912,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u62 (R u46 Z2360 46) 62),Z3506⟩,⟨⟨(R Z595 u92 92),Z5375,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u100 Z1754 100),Z7492,(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2635,Z3803⟩,⟨⟨Z864,Z5714,Z864,Z864⟩,Z1951,(R u126 Z2816 126),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4535,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5763 u109 109),Z943,Z943⟩,(R u7 Z1995 7),Z2888⟩,⟨⟨(R u7 Z304 7),Z4808,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u96 Z1222 96),Z6788,(R u96 Z1222 96),(R u96 Z1222 96)⟩,Z2226,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨Z488,Z5036,Z488,Z488⟩,⟨Z1553,Z7159,Z1553,Z1553⟩,(R u46 Z2469 46),Z3594⟩,⟨⟨(R Z699 u94 94),Z5410,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1846 100),Z7845,(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2664,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4622 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u92 92),Z5800,(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,(R Z2053 u36 36),(R u121 Z2949 121)⟩,⟨⟨(R u7 Z338 7),(R Z4877 u109 109),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z6867,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2248,Z3382⟩,⟨⟨Z535,(R Z5214 u109 109),Z535,Z535⟩,⟨Z1659,Z7219,Z1659,Z1659⟩,(R u121 Z2538 121),Z3661⟩,⟨⟨Z771,Z5471,Z771,Z771⟩,(R u100 Z1862 100),(R u100 Z2704 100),Z4014⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4702,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,Z5844,Z1079,Z1079⟩,Z2083,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z370 71),Z4945,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1358,Z6895,Z1358,Z1358⟩,(R u100 Z2283 100),Z3449⟩,⟨⟨(R u28 Z562 28),Z5324,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1734 u36 36),Z7263,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2605,Z3776⟩,⟨⟨(R u1 Z817 1),Z5494,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1903,(R Z2766 u125 125),Z4098⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z6750,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2186,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨Z459,Z5005,Z459,Z459⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),Z6978,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,(R u62 (R u46 Z2367 46) 62),Z3527⟩,⟨⟨Z599,Z5380,Z599,Z599⟩,⟨Z1763,Z7602,Z1763,Z1763⟩,Z2643,Z3818⟩,⟨⟨(R u84 Z891 84),(R Z5727 u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1962,Z2826,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4562,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z969 u87 87),Z5768,(R Z969 u87 87),(R Z969 u87 87)⟩,(R u71 Z2010 71),(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u7 Z310 7),Z4824,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1227 84),Z6799,(R u84 Z1227 84),(R u84 Z1227 84)⟩,Z2233,Z3322⟩,⟨⟨Z492,Z5040,Z492,Z492⟩,⟨(R (R Z1578 u32 32) u63 63),Z7183,(R (R Z1578 u32 32) u63 63),(R (R Z1578 u32 32) u63 63)⟩,Z2489,Z3609⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5454,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,(R u100 Z1850 100),Z2668,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4654,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5819 u109 109),Z1023,Z1023⟩,Z2058,(R u121 Z2956 121)⟩,⟨⟨(R u7 Z342 7),Z4886,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1302 28),Z6878,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2255,Z3388⟩,⟨⟨(R Z544 u79 79),(R Z5269 u109 109),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u65 Z1689 65),Z7224,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2547 121),Z3670⟩,⟨⟨Z795,Z5479,Z795,Z795⟩,(R u100 Z1866 100),(R u100 (R u84 Z2712 84) 100),Z4023⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4736,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6030,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u121 Z2117 121),(R u127 (R u121 Z3045 121) 127)⟩,⟨⟨(R u1 Z398 1),Z4950,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1384,Z6899,Z1384,Z1384⟩,Z2291,Z3473⟩,⟨⟨(R u28 Z566 28),Z5338,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u100 Z1741 100),Z7274,(R u100 Z1741 100),(R u100 Z1741 100)⟩,Z2611,Z3784⟩,⟨⟨(R u65 Z845 65),Z5501,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1921 u69 69) u109 109),(R u126 Z2800 126),Z4114⟩⟩,⟨⟨⟨Z264,Z4793,Z264,Z264⟩,⟨(R u7 Z1145 7),Z6756,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2194,(R Z3121 u92 92)⟩,⟨⟨Z473,(R Z5013 u109 109),Z473,Z473⟩,⟨Z1461,Z7040,Z1461,Z1461⟩,Z2408,Z3547⟩,⟨⟨Z631,(R Z5393 u109 109),Z631,Z631⟩,⟨(R Z1788 u36 36),Z7638,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2649,Z3824⟩,⟨⟨(R u84 Z901 84),Z5733,(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1972 u110 110),Z2852,(R Z4338 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),Z5772,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2018 71),Z2911⟩,⟨⟨(R u7 Z316 7),(R Z4860 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1248 57),Z6811,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2237,Z3335⟩,⟨⟨Z514,Z5048,Z514,Z514⟩,⟨(R u127 (R u96 Z1586 96) 127),Z7194,(R u127 (R u96 Z1586 96) 127),(R u127 (R u96 Z1586 96) 127)⟩,(R (R Z2503 u110 110) u128 128),Z3620⟩,⟨⟨(R u7 Z714 7),Z5462,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 Z1854 100),(R (R Z2690 u20 20) u36 36),Z3955⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4674,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R Z5825 u109 109),Z1049,Z1049⟩,(R u100 Z2068 100),(R u121 Z2963 121)⟩,⟨⟨(R u71 Z362 71),Z4892,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1337 u92 92) u94 94),Z6886,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,Z2272,Z3425⟩,⟨⟨Z551,Z5316,Z551,Z551⟩,⟨(R u65 Z1698 65),Z7231,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2560,Z3692⟩,⟨⟨Z799,(R Z5484 u109 109),Z799,Z799⟩,(R u100 Z1870 100),(R (R Z2740 u54 54) u61 61),Z4038⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4745,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1118,Z6725,Z1118,Z1118⟩,(R Z2131 u109 109),(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R u65 Z422 65),Z4959,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z6908,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u62 (R u46 Z2351 46) 62),Z3500⟩,⟨⟨Z581,Z5367,Z581,Z581⟩,⟨(R u100 Z1750 100),Z7305,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2620,Z3795⟩,⟨⟨(R u65 Z853 65),(R Z5559 u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,Z1925,(R u126 Z2809 126),Z4254⟩⟩,⟨⟨⟨Z288,Z4797,Z288,Z288⟩,⟨Z1182,Z6762,Z1182,Z1182⟩,Z2206,(R u127 Z3254 127)⟩,⟨⟨Z480,Z5018,Z480,Z480⟩,⟨(R (R Z1472 u30 30) u61 61),Z7049,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u127 Z2433 127),Z3564⟩,⟨⟨Z652,Z5398,Z652,Z652⟩,⟨(R u100 Z1792 100),Z7678,(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2656,Z3829⟩,⟨⟨(R u84 Z906 84),Z5741,(R u84 Z906 84),(R u84 Z906 84)⟩,Z1977,(R u127 Z2862 127),Z4351⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24709 ok24709)
