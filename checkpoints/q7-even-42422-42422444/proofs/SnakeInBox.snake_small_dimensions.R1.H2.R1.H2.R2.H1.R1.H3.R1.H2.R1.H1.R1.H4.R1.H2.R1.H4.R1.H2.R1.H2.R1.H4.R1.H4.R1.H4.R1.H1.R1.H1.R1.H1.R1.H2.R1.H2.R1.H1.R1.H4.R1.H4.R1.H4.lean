import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s45075 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227943) (lf 57349) (lf 57349)) (node (lf 10805829783) (lf 1035937874786959432) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 8486457146985404858440) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101305045) (lf 7305649325995941199894) (lf 15101305045) (lf 15101305045))) (node (node (lf 13490069641) (lf 3473749) (lf 13490069641) (lf 13490069641)) (node (lf 88858040197222780681601030) (lf 8043645193033766928412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933703852041) (lf 6493929528659879837704) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407277777095) (lf 8781397864592202580000) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10805715085) (lf 109960223064075) (lf 10805715085) (lf 10805715085)) (node (lf 846773498580074636) (lf 1008926169741606952) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 7453376393276635529224) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 855785095410728998) (lf 958563) (lf 958563))) (node (node (lf 12416458901) (lf 1035922479140667403) (lf 12416458901) (lf 12416458901)) (node (lf 11437512780695877238806) (lf 1008916274136809524) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14967054487) (lf 7453376395475658784780) (lf 14967054487) (lf 14967054487)) (node (lf 3252619) (lf 1071961177267748926) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335429) (lf 3506477) (lf 1335429) (lf 1335429)) (node (lf 10625756967207516225564) (lf 1117009264881107028) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1597507) (lf 9150621005030519259220) (lf 1597507) (lf 1597507)) (node (lf 15101321423) (lf 7305766419586253045782) (lf 15101321423) (lf 15101321423))) (node (node (lf 95117487743109) (lf 3277151) (lf 95117487743109) (lf 95117487743109)) (node (lf 57727649128487) (lf 9150620974244193681436) (lf 57727649128487) (lf 57727649128487)) (node (lf 15638143177) (lf 828750301493461000) (lf 15638143177) (lf 15638143177)) (node (lf 7047274569) (lf 7969849211738563002400) (lf 7047274569) (lf 7047274569))) (node (node (lf 12013707411) (lf 1008892087498440732) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 7527091331768779194412) (lf 11745452199) (lf 11745452199)) (node (lf 6510223437) (lf 5903624713299868942348) (lf 6510223437) (lf 6510223437)) (node (lf 991351) (lf 7969930279830390702118) (lf 991351) (lf 991351))) (node (node (lf 10404098780955983101962) (lf 126452897726516) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136902151184567) (lf 7379562420672666271798) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568218308758) (lf 7674539170375017906196) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293449) (lf 1044957171689521246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 2483101701) (lf 2483101701)) (node (lf 15100813457) (lf 85765396955164) (lf 15100813457) (lf 15100813457)) (node (lf 1679561) (lf 5460866824533992112136) (lf 1679561) (lf 1679561)) (node (lf 123710025212113) (lf 7674566195271317061658) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (node (lf 11745468587) (lf 119852807651368) (lf 11745468587) (lf 11745468587)) (node (lf 14698537163) (lf 6272640657369000624136) (lf 14698537163) (lf 14698537163)) (node (lf 1949866) (lf 7674593222366639472676) (lf 1949866) (lf 1949866))) (node (node (lf 10537312403) (lf 105557411561483) (lf 10537312403) (lf 10537312403)) (node (lf 3288702993) (lf 8265042159511796252716) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229187940496) (lf 7969669056758351577100) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264583256) (lf 7674737340853250474026) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10477894764999764770828) (lf 981884780365135883) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 104465551409306) (lf 8043735279319965663286) (lf 104465551409306) (lf 104465551409306)) (node (lf 2040025) (lf 7305676346494193844244) (lf 2040025) (lf 2040025)) (node (lf 3195157) (lf 7969930297422576746566) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 29140078338083) (lf 8264916049926136627228) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106405347334) (lf 6124985639985762959368) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8302034753247350751392) (lf 1044936278955327514) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 1695903) (lf 3391869) (lf 1695903) (lf 1695903)) (node (lf 11068532859376786292772) (lf 1008911876090232872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14832771277) (lf 7305703361494888349704) (lf 14832771277) (lf 14832771277)) (node (lf 131407076245678) (lf 7674701308757696561188) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12282224791) (lf 136348502523944) (lf 12282224791) (lf 12282224791)) (node (lf 1499315) (lf 9150620983040286703660) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 7305658327697637818380) (lf 1744981) (lf 1744981)) (node (lf 1810621) (lf 7969885249331675054128) (lf 1810621) (lf 1810621))) (node (node (lf 8117414157133615939732) (lf 1008911876090232839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12953575583) (lf 8486421113790339317824) (lf 12953575583) (lf 12953575583)) (node (lf 122610379350219) (lf 7969930269934786052116) (lf 122610379350219) (lf 122610379350219)) (lf 3391773)))) (node (node (node (node (lf 548869) (lf 3408169) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 981896874993221643) (lf 12819095707) (lf 12819095707)) (node (lf 106115557171361) (lf 8486511190180933402696) (lf 106115557171361) (lf 106115557171361)) (node (lf 14832803997) (lf 828753600967917590) (lf 14832803997) (lf 14832803997))) (node (node (lf 221195) (lf 3227993) (lf 221195) (lf 221195)) (node (lf 100617059360931) (lf 8486403079600620503068) (lf 100617059360931) (lf 100617059360931)) (node (lf 14564270279) (lf 7674521149379438624776) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 7305703374689027883040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879456905) (lf 85764591550471) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1117019159478976552) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 8560181037701221892104) (lf 14966972619) (lf 14966972619)) (node (lf 811091) (lf 972878685722574886) (lf 811091) (lf 811091))) (node (node (lf 14564139157) (lf 100059182432267) (lf 14564139157) (lf 14564139157)) (node (lf 101717107859607) (lf 1008918473160097844) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967005383) (lf 8560181039900245147660) (lf 14967005383) (lf 14967005383)) (node (lf 3326211) (lf 1044943977549987910) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335431) (lf 3309873) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 1008926172627337306) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630403) (lf 9150621011627589025888) (lf 1630403) (lf 1630403)) (node (lf 1008928926708908190) (lf 7969885235038023893014) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 112710479093893) (lf 3408225) (lf 112710479093893) (lf 112710479093893)) (node (lf 57727112224777) (lf 900814488306286632) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311039013001) (lf 7969714090555602108424) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121032777) (lf 8560181050895361425440) (lf 8121032777) (lf 8121032777))) (node (node (lf 14161207443) (lf 1116978478555529244) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 8486322023603420708908) (lf 16040452263) (lf 16040452263)) (node (lf 5436416017) (lf 6493920523659648335884) (lf 5436416017) (lf 5436416017)) (node (lf 974903) (lf 8560262118987189125158) (lf 974903) (lf 974903))) (node (node (lf 120407194837147) (lf 136348770959412) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819341483) (lf 8486367065097252634678) (lf 12819341483) (lf 12819341483)) (node (lf 66526426865737) (lf 7674566191972782178324) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 7969885257028256448574) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 918820090991149084) (lf 2617548835) (lf 2617548835)) (node (lf 1646725) (lf 6051162634893771505672) (lf 1646725) (lf 1646725)) (node (lf 123710025179297) (lf 8560027925209495666714) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1187979) (lf 3359091) (lf 1187979) (lf 1187979)) (node (lf 1417387) (lf 864791188308672552) (lf 1417387) (lf 1417387)) (node (lf 44535388921869) (lf 7305658325498614562824) (lf 44535388921869) (lf 44535388921869)) (node (lf 893005) (lf 828755800930730020) (lf 893005) (lf 893005))) (node (node (lf 14295474325) (lf 112159246352424) (lf 14295474325) (lf 14295474325)) (node (lf 91880723694654925561987088) (lf 8043699245025388494892) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 5704933395) (lf 7453178237092054122508) (lf 5704933395) (lf 5704933395)) (node (lf 141303956185305) (lf 855785096081817648) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 88521223397525) (lf 1116992772206690358) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559213) (lf 8265123229802647207990) (lf 12953559213) (lf 12953559213)) (node (lf 16711885013) (lf 8560081965106489327636) (lf 16711885013) (lf 16711885013)) (node (lf 3162391) (lf 8560262136579375169606) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1237127) (lf 3440973) (lf 1237127) (lf 1237127)) (node (lf 10773096719422698307588) (lf 954848888547082268) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503794375) (lf 7305577260705321746440) (lf 15503794375) (lf 15503794375)) (node (lf 9445746396616225063072) (lf 7969930273233320935450) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 1140957193) (lf 3506557) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 954873077803057192) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8781442887394336833544) (lf 1695823) (lf 1695823)) (node (lf 7449944145) (lf 7969930278730879074340) (lf 7449944145) (lf 7449944145))) (node (node (lf 12282159251) (lf 819749699241558060) (lf 12282159251) (lf 12282159251)) (node (lf 1466515) (lf 981884780365135924) (lf 1466515) (lf 1466515)) (node (lf 1531287650886656020) (lf 8560036924712169029644) (lf 1531287650886656020) (lf 1531287650886656020)) (node (lf 210014640652382) (lf 7969930285327948841008) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1302559) (lf 1035933474257109003) (lf 1302559) (lf 1302559)) (node (lf 864796144030826654) (lf 8486457142587358347328) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245066907) (lf 8191327227616722354196) (lf 122610245066907) (lf 122610245066907)) (lf 3522845)))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 1035940071326973963) (lf 14966841503) (lf 14966841503)) (node (lf 141300197695649) (lf 9150539935839179931724) (lf 141300197695649) (lf 141300197695649)) (node (lf 6510338139) (lf 7305703369191469744150) (lf 6510338139) (lf 6510338139))) (node (node (lf 1269899) (lf 3391835) (lf 1269899) (lf 1269899)) (node (lf 1035923583015338118) (lf 8486421093999130017820) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035271) (lf 6125012661583527231496) (lf 128107132035271) (lf 128107132035271)) (node (lf 135805189808295) (lf 909828290536620064) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 85765396856843) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 918828887084269612) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (node (lf 2023635) (lf 7305766428382346068006) (lf 2023635) (lf 2023635))) (node (node (lf 14564139145) (lf 109955995041803) (lf 14564139145) (lf 14564139145)) (node (lf 135802505322663) (lf 1008922871206674484) (lf 135802505322663) (lf 135802505322663)) (node (lf 14966907031) (lf 8560226075896518934540) (lf 14966907031) (lf 14966907031)) (node (lf 3482023) (lf 1044946176573243466) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3473717) (lf 1597579) (lf 1597579)) (node (lf 123708011454623) (lf 1035951068658057312) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161600707) (lf 666609718516678668) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 7969930271034297679894) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 7526974222789667537028) (lf 3539297) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10920940892388331929608) (lf 1008900880973791272) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 99739700883462732043010058) (lf 6125057697579801018376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196222757367775272) (lf 8191291205416773091360) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1220629) (lf 94567060045864) (lf 1220629) (lf 1220629)) (node (lf 35737416622125) (lf 7822284272944942678060) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709085556937) (lf 7453151215494289850380) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130743) (lf 7969786166841337839658) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698143899) (lf 900819990092513334) (lf 14698143899) (lf 14698143899)) (node (lf 12819259563) (lf 8265042165009354391606) (lf 12819259563) (lf 12819259563)) (node (lf 15101272277) (lf 7305649324896429572116) (lf 15101272277) (lf 15101272277)) (node (lf 3162383) (lf 8191291221909447508030) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 10000375941) (lf 10000375941)) (node (lf 11476967587) (lf 1116978477548240924) (lf 11476967587) (lf 11476967587)) (node (lf 1745029) (lf 7305541231908302716936) (lf 1745029) (lf 1745029)) (node (lf 123709890961617) (lf 7969741122048971030554) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695889) (lf 3424633) (lf 1695889) (lf 1695889)) (node (lf 1400995) (lf 981884780365135912) (lf 1400995) (lf 1400995)) (node (lf 12249124497688531386380) (lf 8191102041038283653128) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 909415) (lf 7674638258362913259556) (lf 909415) (lf 909415))) (node (node (lf 1237015) (lf 116553870016523) (lf 1237015) (lf 1237015)) (node (lf 105564995961004) (lf 8043735273822407524396) (lf 105564995961004) (lf 105564995961004)) (node (lf 14698586323) (lf 7305631306099873546252) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315186392) (lf 972878686393663536) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 86322065875085) (lf 900825487919087680) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356211759) (lf 9150593966940080570422) (lf 35738356211759) (lf 35738356211759)) (node (lf 16711885001) (lf 7305766418486741418004) (lf 16711885001) (lf 16711885001)) (node (lf 3293463) (lf 8191291228506517274698) (lf 3293463) (lf 3293463)))) (node (node (node (lf 40134926016521) (lf 3178833) (lf 40134926016521) (lf 40134926016521)) (node (lf 1368103) (lf 1116978477548339228) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 8191020976244990836744) (lf 1646665) (lf 1646665)) (node (lf 61029942616135) (lf 7305649331493499338784) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 2214731785) (lf 3408255) (lf 2214731785) (lf 2214731785)) (node (lf 103915460059277) (lf 1117002666804314152) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449747535) (lf 936849886690279432) (lf 7449747535) (lf 7449747535)) (node (lf 7315529777) (lf 828755801064947750) (lf 7315529777) (lf 7315529777))) (node (node (lf 14563860629) (lf 918828887084204043) (lf 14563860629) (lf 14563860629)) (node (lf 11363716796102272647188) (lf 900825483422728244) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368533) (lf 7674638245168773726220) (lf 14564368533) (lf 14564368533)) (node (lf 17249018081) (lf 8560262124484747264048) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375612447) (lf 954873081225707592) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 9150566950839874437184) (lf 175926223028256) (lf 175926223028256)) (node (lf 999920078253867162) (lf 7305604289999667413014) (lf 999920078253867162) (lf 999920078253867162)) (lf 3277089)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375405) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1008922873824018516) (lf 53330676293661) (lf 53330676293661)) (node (lf 9445602264933595545760) (lf 9150621000632472748108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 12913153249393756454942) (lf 891813891356016662) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 42334217805837) (lf 3539291) (lf 42334217805837) (lf 42334217805837)) (node (lf 26940786663461) (lf 8265123215508996046876) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147913) (lf 7969687068957837836296) (lf 128106595147913) (lf 128106595147913)) (node (lf 1108013067185733798) (lf 1044936279357980704) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 1812111379) (lf 900805696441352220) (lf 1812111379) (lf 1812111379)) (node (lf 11879702699) (lf 1035922479140732972) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 8560262102494514708488) (lf 6510223439) (lf 6510223439)) (node (lf 991349) (lf 7674737338654227218470) (lf 991349) (lf 991349))) (node (node (lf 972878684649324680) (lf 119852807651339) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076626847213796245654) (lf 1117012562409111604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917878626533526) (lf 7305586274501646270484) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3178761) (lf 1071971072872398928) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3408183) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 1117019160485757030) (lf 106113677893777) (lf 106113677893777)) (node (lf 14295867587) (lf 101165808132128) (lf 14295867587) (lf 14295867587)) (node (lf 1585320401457250336) (lf 8191327228716233981974) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 253969) (lf 3342697) (lf 253969) (lf 253969)) (node (lf 10994466657705893576714) (lf 105557411659816) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893214411) (lf 7674584199774221926408) (lf 13893214411) (lf 13893214411)) (node (lf 16712016073) (lf 8560262115688654241824) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801187861) (lf 9328558120) (lf 46732801187861) (lf 46732801187861)) (node (lf 35737416605737) (lf 9150449846254446313516) (lf 35737416605737) (lf 35737416605737)) (node (lf 8265082710607389065360) (lf 8559955859918876213260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2039929) (lf 972878685991010346) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 918834384642424843) (lf 18143888236565) (lf 18143888236565)) (node (lf 104466222563498) (lf 8043699250522946633782) (lf 104466222563498) (lf 104466222563498)) (node (lf 16711950553) (lf 7305658332095684329492) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 8560262132181328658494) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1220741) (lf 3260743) (lf 1220741) (lf 1220741)) (node (lf 12013887651) (lf 7379472334386467536924) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 5534689829625983565832) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709622460577) (lf 891813891624452122) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1302663) (lf 3539321) (lf 1302663) (lf 1302663)) (node (lf 59926672416811) (lf 900825483422728232) (lf 59926672416811) (lf 59926672416811)) (node (lf 121510062301387) (lf 828755799051681800) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449927759) (lf 936849888569327652) (lf 7449927759) (lf 7449927759))) (node (node (lf 1252030385236402182) (lf 123154631229480) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 105564995944592) (lf 8265123224305089069100) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728707) (lf 7674584201973245181964) (lf 1728707) (lf 1728707)) (node (lf 1153058409375531192) (lf 7674701315354766327856) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 88521223348365) (lf 954868679756480523) (lf 88521223348365) (lf 88521223348365)) (node (lf 4228309023) (lf 8265042170506912530496) (lf 4228309023) (lf 4228309023)) (node (lf 1558297154224275482) (lf 7969885233938512265236) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244315) (lf 8781623070961850581072) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205152082650513412) (lf 3342673) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 56628003282983) (lf 8264961085922410414108) (lf 56628003282983) (lf 56628003282983)) (node (lf 57730333745223) (lf 5903633718300100444168) (lf 57730333745223) (lf 57730333745223)) (node (lf 108203214782563847118798918) (lf 7305658338692754096160) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5436088337) (lf 3539327) (lf 5436088337) (lf 5436088337)) (node (lf 846773498580123812) (lf 1117004865827602472) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 1071957875511640072) (lf 6375989319) (lf 6375989319)) (node (lf 1657385143260282928) (lf 7674638259462424887334) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 12416376969) (lf 981879282806915079) (lf 12416376969) (lf 12416376969)) (node (lf 34638307581975) (lf 1035933474257109044) (lf 34638307581975) (lf 34638307581975)) (node (lf 14564352199) (lf 936849886958714892) (lf 14564352199) (lf 14564352199)) (node (lf 3162371) (lf 909831590682116158) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 1008916274136809483) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421873) (lf 8265060189303468556360) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101305051) (lf 7674566193072293806102) (lf 15101305051) (lf 15101305051)) (lf 3227941))))) (node (node (node (node (node (lf 90117) (lf 3260711) (lf 90117) (lf 90117)) (node (lf 12819112095) (lf 1117002667811340360) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744817) (lf 9150539933640156676168) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101305037) (lf 7674584207470803320854) (lf 15101305037) (lf 15101305037))) (node (node (lf 900799099506311300) (lf 3490133) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 88859811084653856798556166) (lf 8486367050803601473564) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874249) (lf 828744803935240200) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407277777063) (lf 828755800662294560) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11879456909) (lf 112159246352395) (lf 11879456909) (lf 11879456909)) (node (lf 1433647) (lf 1117012562409111592) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 7674737322161552801800) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 891813892429758502) (lf 958547) (lf 958547))) (node (node (lf 14563942549) (lf 1116987273641295883) (lf 14563942549) (lf 14563942549)) (node (lf 101717107957927) (lf 1035937872303685684) (lf 101717107957927) (lf 101717107957927)) (node (lf 16577667271) (lf 7674737324360576057356) (lf 16577667271) (lf 16577667271)) (node (lf 3260675) (lf 936857586492899398) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597573) (lf 3522861) (lf 1597573) (lf 1597573)) (node (lf 87046201075363972919820304) (lf 1117009263874179083) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5033746499) (lf 8486511200076538052698) (lf 5033746499) (lf 5033746499)) (node (lf 15101321375) (lf 7674701301061115166742) (lf 15101321375) (lf 15101321375))) (node (node (lf 95118293082253) (lf 3318163) (lf 95118293082253) (lf 95118293082253)) (node (lf 57727112241161) (lf 94561490010152) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564270217) (lf 7305631303900850290696) (lf 14564270217) (lf 14564270217)) (node (lf 7047274537) (lf 8191210140623480274976) (lf 7047274537) (lf 7047274537))) (node (node (lf 14161191059) (lf 1008892084880637963) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 7822239236948668891180) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 6051198665889813790732) (lf 5436448785) (lf 5436448785)) (node (lf 8121147495) (lf 8191291208715307974694) (lf 8121147495) (lf 8121147495))) (node (node (lf 85232590831888008332066826) (lf 126450682724363) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622839) (lf 7822284278442500816950) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 7969687075554907602964) (lf 1777753) (lf 1777753)) (node (lf 3326217) (lf 1071984267011932264) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3350935) (lf 1409392645) (lf 1409392645)) (node (lf 15101075617) (lf 819740897712603164) (lf 15101075617) (lf 15101075617)) (node (lf 13758963845) (lf 5534653800828964536328) (lf 13758963845) (lf 13758963845)) (node (lf 123710025212065) (lf 7969714100451206758426) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (node (lf 11745468587) (lf 123151745187880) (lf 11745468587) (lf 11745468587)) (node (lf 14698504387) (lf 6494001586253917896712) (lf 14698504387) (lf 14698504387)) (node (lf 15973564586) (lf 7969741127546529169444) (lf 15973564586) (lf 15973564586))) (node (node (lf 14295408787) (lf 109960223064104) (lf 14295408787) (lf 14295408787)) (node (lf 4362477609) (lf 8486403088396713525292) (lf 4362477609) (lf 4362477609)) (node (lf 1728595) (lf 6272586616372495335436) (lf 1728595) (lf 1728595)) (node (lf 1693419988130267224) (lf 7969930282029413957674) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1279039888305635340) (lf 1008906381149601846) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1581245) (lf 8265096208204882935862) (lf 1581245) (lf 1581245)) (node (lf 136904298930389) (lf 7305703368091958116372) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227925) (lf 8191291226307494019142) (lf 3227925) (lf 3227925)))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 29140078370853) (lf 9150359765465805717532) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 6493920521460625080328) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005191840) (lf 7674701303260138422298) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 1695919) (lf 3416479) (lf 1695919) (lf 1695919)) (node (lf 11068532859376786292748) (lf 1035933474257109032) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14027432077) (lf 7674638242969750470664) (lf 14027432077) (lf 14027432077)) (node (lf 7449976937) (lf 7674737337554715590692) (lf 7449976937) (lf 7449976937))) (node (node (lf 1302679) (lf 136347495235595) (lf 1302679) (lf 1302679)) (node (lf 12282388643) (lf 864791188308672564) (lf 12282388643) (lf 12282388643)) (node (lf 1531287650886656082) (lf 7453232280287582666764) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 17181671612) (lf 8191246178216592326704) (lf 17181671612) (lf 17181671612))) (node (node (lf 8117414157133615939724) (lf 1008911878707740736) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691372703) (lf 9150503900445091135552) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610379350171) (lf 8191291198819703324692) (lf 122610379350171) (lf 122610379350171)) (lf 3440925)))) (node (node (node (node (lf 155655) (lf 3424553) (lf 155655) (lf 155655)) (node (lf 14966579355) (lf 981896878281670732) (lf 14966579355) (lf 14966579355)) (node (lf 106115557105825) (lf 9150593976835685220424) (lf 106115557105825) (lf 106115557105825)) (node (lf 14832738461) (lf 7305658333195195957270) (lf 14832738461) (lf 14832738461))) (node (node (lf 352267) (lf 3277145) (lf 352267) (lf 352267)) (node (lf 127005875298467) (lf 9150485866255372320796) (lf 127005875298467) (lf 127005875298467)) (node (lf 15638012103) (lf 7969669054559328321544) (lf 15638012103) (lf 15638012103)) (node (lf 135805726941383) (lf 7674638256163890004000) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14026940553) (lf 85770966990876) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 819749693805723692) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 7674755336560062316552) (lf 16040714443) (lf 16040714443)) (node (lf 811059) (lf 999900283486847014) (lf 811059) (lf 811059))) (node (node (lf 12416458889) (lf 105557411659787) (lf 12416458889) (lf 12416458889)) (node (lf 135802102669479) (lf 1035940071326974004) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967005335) (lf 7969903243938975268876) (lf 14967005335) (lf 14967005335)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 1035947767908483083) (lf 123705863954589) (lf 123705863954589)) (node (lf 1663171) (lf 675614718748180488) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 8191246163922941165590) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3440993) (lf 112711552835717) (lf 112711552835717)) (node (lf 57727649128457) (lf 918828887084204072) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035209) (lf 8191075019440519381000) (lf 128107132035209) (lf 128107132035209)) (node (lf 8121032745) (lf 8781541979780278698016) (lf 8121032745) (lf 8121032745))) (node (node (lf 12013756563) (lf 1116978477548142603) (lf 12013756563) (lf 12013756563)) (node (lf 16040583343) (lf 9150404810258172526636) (lf 16040583343) (lf 16040583343)) (node (lf 101553310987325458780586000) (lf 828743704692031500) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 8560289140584953397286) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 864791193073483830) (lf 10537361555) (lf 10537361555)) (node (lf 12819341467) (lf 9150449851752004452406) (lf 12819341467) (lf 12819341467)) (node (lf 66526963769417) (lf 7969714097152671875092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 8560181067388035842110) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 954848888546983964) (lf 2885984291) (lf 2885984291)) (node (lf 1745101) (lf 6124949611188743929864) (lf 1745101) (lf 1745101)) (node (lf 141302345490641) (lf 828753601236353050) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1187975) (lf 3252619) (lf 1187975) (lf 1187975)) (node (lf 11745452195) (lf 900819985864507432) (lf 11745452195) (lf 11745452195)) (node (lf 59928551710733) (lf 7453232278088559411208) (lf 59928551710733) (lf 59928551710733)) (node (lf 892973) (lf 7305676355290286866468) (lf 892973) (lf 892973))) (node (node (lf 14295408773) (lf 112159514787880) (lf 14295408773) (lf 14295408773)) (node (lf 106114751783085) (lf 8265060173910305767468) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107586627) (lf 7674539165976971395084) (lf 6107586627) (lf 6107586627)) (node (lf 141303956185273) (lf 891813893100847152) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223397517) (lf 1116992771199516683) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559197) (lf 8486484158687564480566) (lf 12953559197) (lf 12953559197)) (node (lf 136904298930377) (lf 891813891221798932) (lf 136904298930377) (lf 136904298930377)) (node (lf 3211543) (lf 8781623065464292442182) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 11611185315) (lf 981870486713958428) (lf 11611185315) (lf 11611185315)) (node (lf 15503777987) (lf 7453151213295266594824) (lf 15503777987) (lf 15503777987)) (node (lf 1908901) (lf 8191291202118238208026) (lf 1908901) (lf 1908901))) (node (node (lf 2214731789) (lf 3539325) (lf 2214731789) (lf 2214731789)) (node (lf 103915728511147) (lf 981894675969933352) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 855785093397463048) (lf 5436465227) (lf 5436465227)) (node (lf 7449944113) (lf 8560226089090658467876) (lf 7449944113) (lf 7449944113))) (node (node (lf 10805764245) (lf 819749693805658123) (lf 10805764245) (lf 10805764245)) (node (lf 29140480991253) (lf 1008906378532012084) (lf 29140480991253) (lf 29140480991253)) (node (lf 14564368595) (lf 828755799320117260) (lf 14564368595) (lf 14564368595)) (node (lf 210014640652350) (lf 8191291214212866113584) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 122610245001371) (lf 8560262109091584475156) (lf 122610245001371) (lf 122610245001371)) (lf 3178785)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 1117004866834595916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 141300197630113) (lf 8265123241897275113548) (lf 141300197630113) (lf 141300197630113)) (node (lf 6510338127) (lf 7674638250666331865110) (lf 6510338127) (lf 6510338127))) (node (node (lf 1400971) (lf 3440987) (lf 1400971) (lf 1400971)) (node (lf 1035927981061849222) (lf 9150503880653881835548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 828747002958528520) (lf 114912455614601) (lf 114912455614601)) (node (lf 1108016365787996358) (lf 936849888300892192) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 7674638256168252833928) (lf 819740903148535836) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228243495) (lf 954857684640104492) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 8560226073697495678984) (lf 1712209) (lf 1712209)) (node (lf 2023603) (lf 7674701309857208188966) (lf 2023603) (lf 2023603))) (node (node (lf 828750302433935496) (lf 112155286732811) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 7010591510958326464662) (lf 1035944469373550644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716375) (lf 8191327223218675843084) (lf 16577716375) (lf 16577716375)) (node (lf 3514795) (lf 972891881070067792) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3506485) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 1035951066443415563) (lf 10805813393) (lf 10805813393)) (node (lf 14161633475) (lf 936825696159399948) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 8191291199919214952470) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 7527046280383705464964) (lf 3359079) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10920940892388331913224) (lf 1035922479140667432) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 12175202411205714526218) (lf 6493992579054663139336) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712016103) (lf 8560226086891635212320) (lf 16712016103) (lf 16712016103))) (node (node (lf 29139004465171) (lf 94560953106443) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416622121) (lf 8043645201829859950636) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (node (lf 2023655) (lf 891813892698193962) (lf 2023655) (lf 2023655))) (node (node (lf 14698111123) (lf 900819985864507403) (lf 14698111123) (lf 14698111123)) (node (lf 12819259547) (lf 8486403093894271664182) (lf 12819259547) (lf 12819259547)) (node (lf 16711885013) (lf 7674584206371291693076) (lf 16711885013) (lf 16711885013)) (node (lf 3211535) (lf 8560226103384309628990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 11074117765) (lf 11074117765)) (node (lf 12013838499) (lf 774704901304713244) (lf 12013838499) (lf 12013838499)) (node (lf 954875284611940484) (lf 7674476113383164837896) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 123709890961569) (lf 7453250302382673575962) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302667) (lf 3449251) (lf 1302667) (lf 1302667)) (node (lf 1417261) (lf 1008906378532012072) (lf 1417261) (lf 1417261)) (node (lf 1495254455082893324) (lf 8560036922513145774088) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7449927727) (lf 7969786163542802956324) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256632915856606773254) (lf 119852807553035) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 97318457409680) (lf 8265096202707324796972) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916739) (lf 7674566187574735667212) (lf 14295916739) (lf 14295916739)) (node (lf 1153058410315186360) (lf 1044936280431722544) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 103914386186389) (lf 918839882200645643) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362592311) (lf 9150620988537844842550) (lf 4362592311) (lf 4362592311)) (node (lf 1794139) (lf 7674701299961603538964) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 8560226109981379395658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9740061023700435124228) (lf 3211601) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 25841275035683) (lf 7379517370382741323804) (lf 25841275035683) (lf 25841275035683)) (node (lf 48933703852103) (lf 8559955857719852957704) (lf 48933703852103) (lf 48933703852103)) (node (lf 61029942616103) (lf 7674584212968361459744) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3288473609) (lf 3441023) (lf 3288473609) (lf 3288473609)) (node (lf 103915728511141) (lf 954875276826345512) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 972878683709308936) (lf 5302214727) (lf 5302214727)) (node (lf 7047094321) (lf 7305676356389798494246) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805764233) (lf 954857684640038919) (lf 10805764233) (lf 10805764233)) (node (lf 1387172460461588500) (lf 954868679756480564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14832803989) (lf 7969786150348663422988) (lf 14832803989) (lf 14832803989)) (node (lf 17249018049) (lf 8781623053369664536624) (lf 17249018049) (lf 17249018049))) (node (node (lf 2080595991) (lf 981894678989979720) (lf 2080595991) (lf 2080595991)) (node (lf 1441187619047604256) (lf 8486511185782886891584) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 999920078253801626) (lf 7674539171474529533974) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326241)))) (node (node (node (node (lf 1106053) (lf 3391789) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 1008922874092453972) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595480224) (lf 9150566961834990714964) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101321435) (lf 936849887629803542) (lf 15101321435) (lf 15101321435))) (node (node (lf 80999653353768227677749252) (lf 3162463) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 22542605918217) (lf 9150566931048665137180) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564335817) (lf 6051252706886319079432) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720617126) (lf 1071957877122252832) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1812127763) (lf 954848888546885643) (lf 1812127763) (lf 1812127763)) (node (lf 11879702695) (lf 1116987273641361452) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395977) (lf 8560289124092278980616) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 7969885243834116915238) (lf 958549) (lf 958549))) (node (node (lf 972878685320429704) (lf 119856096297012) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653869361651826838) (lf 1035951066443415604) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 7674521155976508391444) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211529) (lf 999917876880851032) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3424567) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 1117019159478976523) (lf 123705863938193) (lf 123705863938193)) (node (lf 1679555) (lf 101166210785318) (lf 1679555) (lf 1679555)) (node (lf 12986944728738332016672) (lf 8560262110191096102934) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 385041) (lf 3285391) (lf 385041) (lf 385041)) (node (lf 10994466657705893576714) (lf 109955995041832) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 120410282221763) (lf 7969732104954111623176) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 6494001601647080685604) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10182836931262867980292) (lf 100064618266664) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288703017) (lf 7527172396562072010796) (lf 3288703017) (lf 3288703017)) (node (lf 941365585509941392) (lf 8781316788803793485836) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528440295513) (lf 999900283755282474) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 18143888236557) (lf 954863185621057590) (lf 18143888236557) (lf 18143888236557)) (node (lf 104466222563482) (lf 8265060179407863906358) (lf 104466222563482) (lf 104466222563482)) (node (lf 1843417) (lf 7674593213570546450452) (lf 1843417) (lf 1843417)) (node (lf 3326223) (lf 8781623061066245931070) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1351813) (lf 3293511) (lf 1351813) (lf 1351813)) (node (lf 801734203301724323) (lf 7527046286976412385308) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 12027628456416746422278) (lf 5682263782215928414216) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 141302345441441) (lf 909828290133966874) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 1433735) (lf 3187075) (lf 1433735) (lf 1433735)) (node (lf 24741897609229) (lf 918839882200645672) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 7305676339897124077576) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 972878685588357156) (lf 7449927727) (lf 7449927727))) (node (node (lf 10256632915856606773254) (lf 126452897726504) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1466419) (lf 8486484153190006341676) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 7969732107153134878732) (lf 1728659) (lf 1728659)) (node (lf 25502318700) (lf 7969849220534656024624) (lf 25502318700) (lf 25502318700))) (node (node (lf 103914654638221) (lf 954868683447631936) (lf 103914654638221) (lf 103914654638221)) (node (lf 11732417495893667069982) (lf 8486403099391829803072) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1558297154224209946) (lf 8191246162823429537812) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3277083) (lf 8560289163674697580624) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205152083120300038) (lf 3375445) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 56628540153895) (lf 8486322014807327686684) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 6051207670890045292552) (lf 48933166964745) (lf 48933166964745)) (node (lf 108203214782563847118798886) (lf 7674593220167616217120) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5436219409) (lf 9060024331) (lf 5436219409) (lf 5436219409)) (node (lf 792728653582860428) (lf 1008922871206674472) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 7305766411889671651336) (lf 7449731143) (lf 7449731143)) (node (lf 1657385142991847472) (lf 7969786164642314584102) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 14563860617) (lf 981879282806915083) (lf 14563860617) (lf 14563860617)) (node (lf 65424633159703) (lf 1116998268757737524) (lf 65424633159703) (lf 65424633159703)) (node (lf 14564352151) (lf 972878683977744396) (lf 14564352151) (lf 14564352151)) (node (lf 3187075) (lf 936853188446388286) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 1035937872303685639) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8486421118188385828936) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853205) (lf 7969714098252183502870) (lf 14832853205) (lf 14832853205)) (lf 3309861))))) (node (node (node (node (node (lf 155653) (lf 3309863) (lf 155653) (lf 155653)) (node (lf 14966595743) (lf 1117002668079775816) (lf 14966595743) (lf 14966595743)) (node (lf 141300197744801) (lf 8486484168583169130568) (lf 141300197744801) (lf 141300197744801)) (node (lf 15101304989) (lf 7969732112650693017622) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3539285) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952419553286) (lf 9150449837458353291292) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57730333745161) (lf 7305586267904576503816) (lf 57730333745161) (lf 57730333745161)) (node (lf 135805324288199) (lf 7305676353091263610912) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14026940557) (lf 123154362793995) (lf 14026940557) (lf 14026940557)) (node (lf 3288719403) (lf 1035951066443415592) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 7969885227341442498568) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 909828290939273254) (lf 974931) (lf 974931))) (node (node (lf 12416360585) (lf 1116987274916986924) (lf 12416360585) (lf 12416360585)) (node (lf 105015777091751) (lf 1117002666804314164) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564253847) (lf 7969885229540465754124) (lf 14564253847) (lf 14564253847)) (node (lf 3293443) (lf 972886383511928902) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1138823) (lf 3178801) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516225552) (lf 1117009265149542484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5570617411) (lf 9150593986731289870426) (lf 5570617411) (lf 5570617411)) (node (lf 14967070927) (lf 7453376400973216923670) (lf 14967070927) (lf 14967070927))) (node (node (lf 112710479126669) (lf 3342687) (lf 112710479126669) (lf 112710479126669)) (node (lf 26940786647049) (lf 819749693805658152) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638012041) (lf 7453205256490795139080) (lf 15638012041) (lf 15638012041)) (node (lf 66527500755017) (lf 7674737335355692335136) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403111059) (lf 1035913685262712860) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 8043600165833586163756) (lf 16040452267) (lf 16040452267)) (node (lf 6510223433) (lf 6124985642184786214924) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 8560226090190170095654) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404368998033136959498) (lf 136348502523956) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711688377) (lf 8043645207327418089526) (lf 16711688377) (lf 16711688377)) (node (lf 53332287332425) (lf 828750302298767380) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 7453376422963449479230) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3375425) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 864776894657396764) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1745097) (lf 5682227753418909384712) (lf 1745097) (lf 1745097)) (node (lf 123710025179345) (lf 8191075029336124031002) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 126450682724392) (lf 11611234467) (lf 11611234467)) (node (lf 8043708269824413548682) (lf 828753600028393480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1654954) (lf 8191102056431446442020) (lf 1654954) (lf 1654954))) (node (node (lf 117108525670547) (lf 109955994943499) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288670225) (lf 9150485875051465343020) (lf 3288670225) (lf 3288670225)) (node (lf 6107603027) (lf 828747003226963980) (lf 6107603027) (lf 6107603027)) (node (lf 141303956299961) (lf 8191291210914331230250) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1279038238836817932) (lf 1008906378532012043) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1548461) (lf 8486457137089800208438) (lf 1548461) (lf 1548461)) (node (lf 15101272277) (lf 7674638249566820237332) (lf 15101272277) (lf 15101272277)) (node (lf 3293461) (lf 8560226107782356140102) (lf 3293461) (lf 3293461)))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 29139809902597) (lf 819740897712701468) (lf 29139809902597) (lf 29139809902597)) (node (lf 13490512067) (lf 828743704423596040) (lf 13490512067) (lf 13490512067)) (node (lf 9445746397716005126304) (lf 7453376403172240179226) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7600842271574581133446) (lf 3441021) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11068532857727317475340) (lf 1116998268757737512) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832738445) (lf 7969786148149640167432) (lf 14832738445) (lf 14832738445)) (node (lf 7449976913) (lf 7969885242734605287460) (lf 7449976913) (lf 7449976913))) (node (node (lf 1499287) (lf 136348770959400) (lf 1499287) (lf 1499287)) (node (lf 12282388627) (lf 900819985864507444) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623764) (lf 7674593209172499939340) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7986864191) (lf 8560181059691454447664) (lf 7986864191) (lf 7986864191))) (node (node (lf 8117414155484147122316) (lf 1008911876090232843) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12819292335) (lf 8043735284817523802176) (lf 12819292335) (lf 12819292335)) (node (lf 121510733373595) (lf 8560226080294565445652) (lf 121510733373595) (lf 121510733373595)) (lf 3473693)))) (node (node (node (node (lf 155659) (lf 3457321) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 1008918475777507404) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 9150620998433449492552) (lf 106115288670369) (lf 106115288670369)) (node (lf 8265136760400524181660) (lf 7674593214670058078230) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 614411) (lf 3342681) (lf 614411) (lf 614411)) (node (lf 127005875364007) (lf 7822338307344378200092) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512009) (lf 8559964864919107715080) (lf 13490512009) (lf 13490512009)) (node (lf 135805726941351) (lf 7969786161343779700768) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879587985) (lf 85771235426332) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 864785690750517292) (lf 3154468903) (lf 3154468903)) (node (lf 14966972615) (lf 7969903241739952013320) (lf 14966972615) (lf 14966972615)) (node (lf 679987) (lf 1044936279760633894) (lf 679987) (lf 679987))) (node (node (lf 14563942537) (lf 105562444922932) (lf 14563942537) (lf 14563942537)) (node (lf 105015642841239) (lf 1117004865827602484) (lf 105015642841239) (lf 105015642841239)) (node (lf 14161600663) (lf 7969930265536739541004) (lf 14161600663) (lf 14161600663)) (node (lf 3416479) (lf 936859785516154954) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 1117012562409111563) (lf 12953329823) (lf 12953329823)) (node (lf 1728707) (lf 101164197519368) (lf 1728707) (lf 1728707)) (node (lf 53332690018385) (lf 8560181045397803286550) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 112711552966797) (lf 3490145) (lf 112711552966797) (lf 112711552966797)) (node (lf 10920940892388331929636) (lf 954857684640038952) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 8560262142083443769480) (lf 8560009900915381501960) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047028777) (lf 7674755349754201849888) (lf 7047028777) (lf 7047028777))) (node (node (lf 14161240211) (lf 1116978478823964700) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 123709085573325) (lf 7010429357724455305228) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130791) (lf 8781695105466144456742) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 864791188308672523) (lf 120407060603027) (lf 120407060603027)) (node (lf 12685041819) (lf 7527172402059630149686) (lf 12685041819) (lf 12685041819)) (node (lf 1549291054346960968) (lf 6125057704176870785044) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3293453) (lf 7674755366246876266558) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 11074084997) (lf 11074084997)) (node (lf 2886000675) (lf 981870486713860124) (lf 2886000675) (lf 2886000675)) (node (lf 14295867525) (lf 6493884492663606050824) (lf 14295867525) (lf 14295867525)) (node (lf 123710025113761) (lf 7305658335394219212826) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1302673) (lf 3375481) (lf 1302673) (lf 1302673)) (node (lf 11745452195) (lf 918834384642424872) (lf 11745452195) (lf 11745452195)) (node (lf 1495254455284244554) (lf 7674593206973476683784) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 7315497005) (lf 828759099465662500) (lf 7315497005) (lf 7315497005))) (node (node (lf 117108525670533) (lf 116553870016519) (lf 117108525670533) (lf 117108525670533)) (node (lf 106114751766673) (lf 8486421102795223040044) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107586579) (lf 7969687071156861091852) (lf 6107586579) (lf 6107586579)) (node (lf 141303956054201) (lf 909828291610361904) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638235) (lf 900825483422728199) (lf 103914654638235) (lf 103914654638235)) (node (lf 12684992669) (lf 9150566945342316298294) (lf 12684992669) (lf 12684992669)) (node (lf 15101272265) (lf 936849887495585812) (lf 15101272265) (lf 15101272265)) (node (lf 3227927) (lf 8560289158177139441734) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1630343) (lf 3490125) (lf 1630343) (lf 1630343)) (node (lf 11611185285) (lf 1008892084880834588) (lf 11611185285) (lf 11611185285)) (node (lf 15503843527) (lf 7674512142180183867400) (lf 15503843527) (lf 15503843527)) (node (lf 1900708) (lf 8560226083593100328986) (lf 1900708) (lf 1900708))) (node (node (lf 3288473613) (lf 3359103) (lf 3288473613) (lf 3288473613)) (node (lf 97318390292621) (lf 1008916274136809512) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 891813890416492552) (lf 5436465223) (lf 5436465223)) (node (lf 7449747505) (lf 8191327236412815376420) (lf 7449747505) (lf 7449747505))) (node (node (lf 10134659209) (lf 864785690750451723) (lf 10134659209) (lf 10134659209)) (node (lf 1387172460461703204) (lf 1035927976698888244) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14295916693) (lf 828759097855049740) (lf 14295916693) (lf 14295916693)) (node (lf 210014640521278) (lf 8560226095687728234544) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 2214846487) (lf 1116998268757737483) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 8265123235300205346880) (lf 35738356162593) (lf 35738356162593)) (node (lf 120410684874907) (lf 8560289130689348747284) (lf 120410684874907) (lf 120410684874907)) (lf 3211553)))) (node (node (node (node (lf 548883) (lf 3260715) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1117004865827602443) (lf 1318945) (lf 1318945)) (node (lf 7121298999747529801888) (lf 9150566957436944203852) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6510338079) (lf 7969786155846221561878) (lf 6510338079) (lf 6510338079))) (node (node (lf 1663115) (lf 3473755) (lf 1663115) (lf 1663115)) (node (lf 1035927981531652230) (lf 8486457122796149047324) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128107668906183) (lf 7305604282303086018568) (lf 128107668906183) (lf 128107668906183)) (node (lf 1108016365787996326) (lf 972878685319921696) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 1204243) (lf 819740897712504843) (lf 1204243) (lf 1204243)) (node (lf 7449468967) (lf 981879282806980652) (lf 7449468967) (lf 7449468967)) (node (lf 5436465229) (lf 8781587002582412951560) (lf 5436465229) (lf 5436465229)) (node (lf 1728691) (lf 7969849215037097885734) (lf 1728691) (lf 1728691))) (node (node (lf 972865490509791368) (lf 116557292929076) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925158) (lf 1117009263874179124) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577519767) (lf 8560262104693537964044) (lf 16577519767) (lf 16577519767)) (node (lf 3547567) (lf 999913478834339920) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3522869) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 1117015861950873696) (lf 12953329821) (lf 12953329821)) (node (lf 13758963907) (lf 909811794976522266) (lf 13758963907) (lf 13758963907)) (node (lf 1585320401457315920) (lf 8560226081394077073430) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 7527046286980976582794) (lf 3424615) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1400875) (lf 1116987273641295912) (lf 1400875) (lf 1400875)) (node (lf 12175256455500754599946) (lf 828752500516749320) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257865) (lf 8781587015776552484896) (lf 15638257865) (lf 15638257865))) (node (node (lf 29139004465157) (lf 9060122664) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719401) (lf 8265006130714777223212) (lf 3288719401) (lf 3288719401)) (node (lf 123709085524113) (lf 7969660049559096819724) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 909828291207708714) (lf 16577781943) (lf 16577781943))) (node (node (lf 8043492070650799079562) (lf 900819990360948790) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819194011) (lf 9150485880549023481910) (lf 12819194011) (lf 12819194011)) (node (lf 1777877) (lf 6494001592850987663380) (lf 1777877) (lf 1777877)) (node (lf 3244303) (lf 8781587032269226901566) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3211591) (lf 1155205) (lf 1155205)) (node (lf 11476983971) (lf 6715389547731715719196) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 7969624018563054534664) (lf 1630279) (lf 1630279)) (node (lf 123709890896033) (lf 7305703371390492999706) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433739) (lf 3473785) (lf 1433739) (lf 1433739)) (node (lf 26941055131685) (lf 1035927976698888232) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495254455284244492) (lf 8781397851398063046664) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 909391) (lf 8560081973902582349860) (lf 909391) (lf 909391))) (node (node (lf 1252017190627065862) (lf 123154362794024) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 864788446912544912) (lf 8486457131592242069548) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14295916691) (lf 7969714092754625363980) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315055288) (lf 1071957878195994672) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 103914386186381) (lf 954868679756480519) (lf 103914386186381) (lf 103914386186381)) (node (lf 4362592303) (lf 7527172407557188288576) (lf 4362592303) (lf 4362592303)) (node (lf 52232909840411) (lf 7453376399873705295892) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162395) (lf 8191327260602071187536) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9740205138888510980100) (lf 3244369) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 30239321546787) (lf 7822239228152575868956) (lf 30239321546787) (lf 30239321546787)) (node (lf 57729796874311) (lf 8781316786604770230280) (lf 57729796874311) (lf 57729796874311)) (node (lf 57731273252903) (lf 8560027928508030550048) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5435957257) (lf 3473791) (lf 5435957257) (lf 5435957257)) (node (lf 97318390243469) (lf 981896874993221672) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 999900281473581064) (lf 6375989323) (lf 6375989323)) (node (lf 1657385143260479568) (lf 828759099599880230) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 12416458903) (lf 954857688062918700) (lf 12416458903) (lf 12416458903)) (node (lf 1499191) (lf 981890277923356724) (lf 1499191) (lf 1499191)) (node (lf 990910679573217428) (lf 891813890684928012) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 17248821441) (lf 8781695110963702595632) (lf 17248821441) (lf 17248821441))) (node (node (lf 4228112411) (lf 1008916274136809479) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9150593972437638709312) (lf 175926222913568) (lf 175926222913568)) (node (lf 990912328639266970) (lf 828750302432985110) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178789)))) (node (node (node (node (lf 1138821) (lf 3440941) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796176) (lf 1035944471588290644) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 9445602264933327044768) (lf 8486511196778003169364) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 123710025195727) (lf 999900282413105174) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 81000833945388945089052676) (lf 3211615) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 57727112241189) (lf 8486511165991677591580) (lf 57727112241189) (lf 57727112241189)) (node (lf 15638077641) (lf 6125039683181291503624) (lf 15638077641) (lf 15638077641)) (node (lf 1908841) (lf 7305766425083811184672) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 981870486713761803) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 7084369473998944649260) (lf 12819243183) (lf 12819243183)) (node (lf 5436448841) (lf 5534689831825006821388) (lf 5436448841) (lf 5436448841)) (node (lf 958517) (lf 8191246172719034187814) (lf 958517) (lf 958517))) (node (node (lf 972878685320413320) (lf 123154362794036) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 9076653868811560468630) (lf 1117015860944044084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 828747003763834900) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3227913) (lf 1044953873154637912) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3522871) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 1117019160754192486) (lf 123708011454621) (lf 123708011454621)) (node (lf 1745091) (lf 101166881873968) (lf 1745091) (lf 1745091)) (node (lf 1585320401054597152) (lf 828750302701420570) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (node (lf 1342097980676988938) (lf 112155286732840) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 13758980291) (lf 8191093033839028895752) (lf 13758980291) (lf 13758980291)) (node (lf 16040681643) (lf 828753601907441700) (lf 16040681643) (lf 16040681643))) (node (node (lf 10182981046450943836164) (lf 100059182333963) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416605713) (lf 7822320301741961707564) (lf 35737416605713) (lf 35737416605713)) (node (lf 1008921229322190992) (lf 7305586270103599759372) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13872496543863466164312) (lf 1044936280029069354) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15944730714125) (lf 954863182198259723) (lf 15944730714125) (lf 15944730714125)) (node (lf 104466222497946) (lf 8486421108292781178934) (lf 104466222497946) (lf 104466222497946)) (node (lf 16711885001) (lf 7969741118750436147220) (lf 16711885001) (lf 16711885001)) (node (lf 3457297) (lf 7969903275824812474438) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1105927) (lf 3342663) (lf 1105927) (lf 1105927)) (node (lf 1351717) (lf 7822194192156302082076) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 5903624711100845686792) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 141302345375905) (lf 936849887898239002) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 1695879) (lf 3219847) (lf 1695879) (lf 1695879)) (node (lf 26941055082509) (lf 954868679756480552) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738507) (lf 828759097586614280) (lf 14832738507) (lf 14832738507)) (node (lf 16040911055) (lf 1044936279626416164) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 126450682626059) (lf 12282159251) (lf 12282159251)) (node (lf 3691421747) (lf 9150566939844758159404) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8560027917512914272268) (lf 14698569923) (lf 14698569923)) (node (lf 2105565) (lf 7453376415266868084784) (lf 2105565) (lf 2105565))) (node (node (lf 121506840682637) (lf 981890277923356683) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953575607) (lf 9150485886046581620800) (lf 12953575607) (lf 12953575607)) (node (lf 1558295504352788506) (lf 8560181044298291658772) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326235) (lf 8560289168072744091736) (lf 3326235) (lf 3326235)))) (node (node (node (lf 9731907717) (lf 3391829) (lf 9731907717) (lf 9731907717)) (node (lf 30239724199971) (lf 9150404801462079504412) (lf 30239724199971) (lf 30239724199971)) (node (lf 57729259986953) (lf 6124994647185017716744) (lf 57729259986953) (lf 57729259986953)) (node (lf 108203214782563847118569510) (lf 7969741125347505913888) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 82209907429036952849055752) (lf 100064618266635) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 846773498580123788) (lf 1035944469373550632) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 7674701293364533772296) (lf 7449862223) (lf 7449862223)) (node (lf 1657384043480219696) (lf 8560081975002093977638) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 14564139159) (lf 1008900883591462956) (lf 14564139159) (lf 14564139159)) (node (lf 11437512784544503578662) (lf 918844280247222324) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14967054535) (lf 999900281742016524) (lf 14967054535) (lf 14967054535)) (node (lf 3195139) (lf 972881985465417790) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 1035937874518523976) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 9150503904843137646664) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 8191075027137100775446) (lf 14832853197) (lf 14832853197)) (lf 3162407))))) (node (node (node (node (node (lf 286725) (lf 3326247) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 954875276826345483) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171377) (lf 9150566955237920948296) (lf 106115557171377) (lf 106115557171377)) (node (lf 14832804045) (lf 6494001593950499291158) (lf 14832804045) (lf 14832804045))) (node (node (lf 106507) (lf 3178841) (lf 106507) (lf 106507)) (node (lf 88859811120685952352403462) (lf 8265042150715703230492) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027399367) (lf 7453160220494521352200) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288167) (lf 828759099197227040) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 10805715081) (lf 136348502523915) (lf 10805715081) (lf 10805715081)) (node (lf 3288719399) (lf 1117015860944044072) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 936849888703545382) (lf 974899) (lf 974899))) (node (node (lf 14563844233) (lf 100064618266676) (lf 14563844233) (lf 14563844233)) (node (lf 105015777091735) (lf 981896874993221684) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667223) (lf 8191246158425383026700) (lf 16577667223) (lf 16577667223)) (node (lf 3318163) (lf 999907981276201030) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 3244337) (lf 1204359) (lf 1204359)) (node (lf 10625756967207516209168) (lf 1008926169741606923) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 6644359235) (lf 9150621008329054142554) (lf 6644359235) (lf 6644359235)) (node (lf 14967070879) (lf 7674737329858134196246) (lf 14967070879) (lf 14967070879))) (node (node (lf 112711552868493) (lf 3375457) (lf 112711552868493) (lf 112711552868493)) (node (lf 57727649128485) (lf 864785690750451752) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668971721) (lf 7674566185375712411656) (lf 128107668971721) (lf 128107668971721)) (node (lf 66527500754985) (lf 7969885240535582031904) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12013723795) (lf 1035913683047514123) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 8264961094718503436332) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 6272559594774731063308) (lf 53331750363153) (lf 53331750363153)) (node (lf 974951) (lf 8191327237512327004198) (lf 974951) (lf 974951))) (node (node (lf 10671595675) (lf 136347495333899) (lf 10671595675) (lf 10671595675)) (node (lf 136352328261814) (lf 8265006136212335362102) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 7305631310497920057364) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7674737351848366751806) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3408193) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 900805692213231644) (lf 1335331) (lf 1335331)) (node (lf 14295834757) (lf 5903588682303826657288) (lf 14295834757) (lf 14295834757)) (node (lf 141302345490649) (lf 7305649328194964455450) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81605370723245044590002182) (lf 3506545) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11611234467) (lf 136347495333928) (lf 11611234467) (lf 11611234467)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (node (lf 15973564586) (lf 8560036937906308562980) (lf 15973564586) (lf 15973564586))) (node (node (lf 10537312389) (lf 109960491499560) (lf 10537312389) (lf 10537312389)) (node (lf 4362477585) (lf 7822338316140471222316) (lf 4362477585) (lf 4362477585)) (node (lf 5704933443) (lf 7305604284502109274124) (lf 5704933443) (lf 5704933443)) (node (lf 136905775456441) (lf 8560262121186212380714) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1279039888305586188) (lf 1035927978913873974) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1548445) (lf 9150539923744552026166) (lf 1548445) (lf 1548445)) (node (lf 14564368585) (lf 7969786154746709934100) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 8191327255104513048646) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1122439) (lf 3391821) (lf 1122439) (lf 1122439)) (node (lf 88253503491431971867082756) (lf 864776894657495068) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13893181639) (lf 7010429355525432049672) (lf 13893181639) (lf 13893181639)) (node (lf 9445746397715736690848) (lf 7674737332057157451802) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 1187857) (lf 3473789) (lf 1187857) (lf 1187857)) (node (lf 11068532859376786243596) (lf 918844280247222312) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 990906280989769868) (lf 8560081958509419560968) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7449976881) (lf 8560181053094384680996) (lf 7449976881) (lf 7449976881))) (node (node (lf 100615985488019) (lf 94561490010123) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466531) (lf 954863182198259764) (lf 1466531) (lf 1466531)) (node (lf 1531287650685304852) (lf 7969741114352389636108) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7449862207) (lf 8781541988576371720240) (lf 7449862207) (lf 7449862207))) (node (node (lf 8117414157133615890572) (lf 1035933476472012864) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292319) (lf 8265096213702441074752) (lf 12819292319) (lf 12819292319)) (node (lf 122610245066955) (lf 8781587009179482718228) (lf 122610245066955) (lf 122610245066955)) (lf 3490077)))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 1008918473160097803) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695665) (lf 8265096220299510841420) (lf 141300197695665) (lf 141300197695665)) (node (lf 1826911) (lf 7969741119849947774998) (lf 1826911) (lf 1826911))) (node (node (lf 1155211) (lf 3359067) (lf 1155211) (lf 1155211)) (node (lf 819750800901554310) (lf 8043699236229295472668) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311039013063) (lf 5903651732698609958920) (lf 119311039013063) (lf 119311039013063)) (node (lf 131407143297191) (lf 891813892027105312) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 774704900767711243) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 900814488306352172) (lf 4228243499) (lf 4228243499)) (node (lf 16040714439) (lf 7969930263337716285448) (lf 16040714439) (lf 16040714439)) (node (lf 13651122103079349665842) (lf 1071957877524906022) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139169) (lf 109960223064116) (lf 14564139169) (lf 14564139169)) (node (lf 100617327796375) (lf 981901273039798324) (lf 100617327796375) (lf 100617327796375)) (node (lf 16577716423) (lf 8191291194421656813580) (lf 16577716423) (lf 16577716423)) (node (lf 3449251) (lf 999910180299456586) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3424565) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 1117012563684425818) (lf 15100813471) (lf 15100813471)) (node (lf 13624729795) (lf 891787500862357512) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 7674755344256643710998) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 6346382602072256233604) (lf 3514795) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10920940888539839889416) (lf 981879282806915112) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1663051) (lf 8781370829800298774536) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7969930276531855818784) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7748434236364146507923) (lf 94560953106439) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 7527136367765052981292) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085573321) (lf 7305577262904345001996) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040055) (lf 7305703380186586021930) (lf 2040055) (lf 2040055))) (node (node (lf 14698127515) (lf 900819985864507399) (lf 14698127515) (lf 14698127515)) (node (lf 12684976283) (lf 7822320307239519846454) (lf 12684976283) (lf 12684976283)) (node (lf 1549304248956297288) (lf 6493992585651732906004) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 3326221) (lf 7969930293024530235454) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122437) (lf 3522881) (lf 1122437) (lf 1122437)) (node (lf 11208532131) (lf 1008892084880736284) (lf 11208532131) (lf 11208532131)) (node (lf 1679493) (lf 828739306377019400) (lf 1679493) (lf 1679493)) (node (lf 141302345490593) (lf 7674593216869081333786) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1433745) (lf 3408249) (lf 1433745) (lf 1433745)) (node (lf 1433771) (lf 954863182198259752) (lf 1433771) (lf 1433771)) (node (lf 1495239061920104460) (lf 7969741112153366380552) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1957999) (lf 7305703376888051138596) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 116557292929064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864788446912544912) (lf 9150503889449974857772) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 828750301761896460) (lf 1745107) (lf 1745107)) (node (lf 136904835801273) (lf 936849889374634032) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 121506840682651) (lf 900825487650652224) (lf 121506840682651) (lf 121506840682651)) (node (lf 1564735) (lf 8486511180285328752694) (lf 1564735) (lf 1564735)) (node (lf 16711950553) (lf 1044936278552674324) (lf 16711950553) (lf 16711950553)) (node (lf 3277079) (lf 7969930299621600002122) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1122313) (lf 3539277) (lf 1122313) (lf 1122313)) (node (lf 94569074278532) (lf 1035913683047710748) (lf 94569074278532) (lf 94569074278532)) (node (lf 8486430125394151096454) (lf 7969660047360073564168) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892455) (lf 6125057710773940551712) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3383707) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 1035937872303685672) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 909828288926007304) (lf 6376005711) (lf 6376005711)) (node (lf 7315726385) (lf 8560289139485441769508) (lf 7315726385) (lf 7315726385))) (node (node (lf 12416376981) (lf 900814492534374444) (lf 12416376981) (lf 12416376981)) (node (lf 1387172460461703188) (lf 1116992771199516724) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832836821) (lf 7305703363693911605260) (lf 14832836821) (lf 14832836821)) (node (lf 210014103650366) (lf 8191327243009885143088) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 4228128799) (lf 918844284206678088) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 8486484164185122619456) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 828747003898052630) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244321)))) (node (node (node (node (lf 548899) (lf 3309867) (lf 548899) (lf 548899)) (node (lf 35736342749213) (lf 981901276328181844) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933595545776) (lf 9150593979034708475980) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6376087631) (lf 8781442895090918227990) (lf 6376087631) (lf 6376087631))) (node (node (lf 1155085) (lf 3490139) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 9150539909450900865052) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 7674539163777948139528) (lf 119310502125705) (lf 119310502125705)) (node (lf 1071984270166769830) (lf 999900283084193824) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1543675923) (lf 864776894657298443) (lf 1543675923) (lf 1543675923)) (node (lf 7449600047) (lf 1008900880973856812) (lf 7449600047) (lf 7449600047)) (node (lf 5436465225) (lf 8191327221019652587528) (lf 5436465225) (lf 5436465225)) (node (lf 16510501042) (lf 7453376409769309945894) (lf 16510501042) (lf 16510501042))) (node (node (lf 972878685320429716) (lf 116553870114827) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076653869361651925142) (lf 1035947767908483124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621060294) (lf 8781695091172493295628) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3383707) (lf 1044949475108126800) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597603) (lf 3359031) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 1117015860944044043) (lf 15100813469) (lf 15100813469)) (node (lf 1646787) (lf 936833392740794394) (lf 1646787) (lf 1646787)) (node (lf 1585320401457315872) (lf 8781587010278994346006) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 7527046286980775231620) (lf 3457383) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 25841543503907) (lf 100059182432296) (lf 25841543503907) (lf 25841543503907)) (node (lf 120410416455883) (lf 7305649318299359805448) (lf 120410416455883) (lf 120410416455883)) (node (lf 136904835915977) (lf 8191327234213792120864) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 46731190509573) (lf 3489988619) (lf 46731190509573) (lf 46731190509573)) (node (lf 4362477615) (lf 8486367059599694495788) (lf 4362477615) (lf 4362477615)) (node (lf 1008921229322191048) (lf 8191020978444014092300) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2023607) (lf 936849888971980842) (lf 2023607) (lf 2023607))) (node (node (lf 1286173) (lf 918834388602028086) (lf 1286173) (lf 1286173)) (node (lf 12013887643) (lf 7822338321638029361206) (lf 12013887643) (lf 12013887643)) (node (lf 15101272265) (lf 828753600833699860) (lf 15101272265) (lf 15101272265)) (node (lf 3260687) (lf 8191327250706466537534) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3227975) (lf 11074183301) (lf 11074183301)) (node (lf 12013854883) (lf 7084324429206577840156) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 8559919828922833928200) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345441489) (lf 7969786158045244817434) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 1695883) (lf 3506553) (lf 1695883) (lf 1695883)) (node (lf 26941055131661) (lf 1116992771199516712) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027432139) (lf 6494019600652427411464) (lf 14027432139) (lf 14027432139)) (node (lf 909359) (lf 891813892295540772) (lf 909359) (lf 909359))) (node (node (lf 1252030384766599174) (lf 123151745089547) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105564995960976) (lf 9150539918246993887276) (lf 105564995960976) (lf 105564995960976)) (node (lf 1794259) (lf 8191075021639542636556) (lf 1794259) (lf 1794259)) (node (lf 1121531562716496056) (lf 7305766433879904206896) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 121506572230797) (lf 954868683179196480) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228309039) (lf 7822320312737077985344) (lf 4228309039) (lf 4228309039)) (node (lf 1558297154224275530) (lf 7674737328758622568468) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3195163) (lf 8560262142076933308496) (lf 3195163) (lf 3195163)))) (node (node (node (lf 79791760605864921497911300) (lf 3260753) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 30239724216359) (lf 8043600157037493141532) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120453641) (lf 5682272789415183171592) (lf 44535120453641) (lf 44535120453641)) (node (lf 61029808136231) (lf 828753601639006240) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288604689) (lf 3506559) (lf 3288604689) (lf 3288604689)) (node (lf 103915728511117) (lf 1008918473160097832) (lf 103915728511117) (lf 103915728511117)) (node (lf 7449731147) (lf 1044936277747367944) (lf 7449731147) (lf 7449731147)) (node (lf 1657385143260479536) (lf 7305703377987562766374) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 14563942551) (lf 954857684640038923) (lf 14563942551) (lf 14563942551)) (node (lf 30239992635415) (lf 1008911876090232884) (lf 30239992635415) (lf 30239992635415)) (node (lf 14967054547) (lf 909828289194442764) (lf 14967054547) (lf 14967054547)) (node (lf 141303889002688) (lf 891817192172601406) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 6375596059) (lf 1008916276754251848) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 9150620994035402981440) (lf 106115691421881) (lf 106115691421881)) (node (lf 999919527894007962) (lf 7305631311597431685142) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195173)))) (node (node (node (node (lf 1204357) (lf 3457325) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 1035944469373550603) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 9445602263833815416992) (lf 9150593983432754987092) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 123710025195679) (lf 1044936278686892054) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 81000834017446539126980612) (lf 3244383) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26940786663433) (lf 9150593952646429409308) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399305) (lf 6493974564656153624584) (lf 14027399305) (lf 14027399305)) (node (lf 8121032807) (lf 7674701306558673305632) (lf 8121032807) (lf 8121032807))) (node (node (lf 10403094675) (lf 981870490002604060) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 7379517379178834346028) (lf 16040468655) (lf 16040468655)) (node (lf 44535388905489) (lf 5682263784414951669772) (lf 44535388905489) (lf 44535388905489)) (node (lf 2023543) (lf 8560181054193896308774) (lf 2023543) (lf 2023543))) (node (node (lf 1269787) (lf 123154631229492) (lf 1269787) (lf 1269787)) (node (lf 12953526455) (lf 1117019159478976564) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568620961942) (lf 7305604288900155785236) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3260681) (lf 1071975470918910040) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 774704900767809564) (lf 12953329809) (lf 12953329809)) (node (lf 14295867593) (lf 1044931878425788464) (lf 14295867593) (lf 14295867593)) (node (lf 123710025212121) (lf 7305631313796454940698) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 385035) (lf 3408241) (lf 385035) (lf 385035)) (node (lf 1342097980609806346) (lf 116553870114856) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 14698520779) (lf 8560027915313891016712) (lf 14698520779) (lf 14698520779)) (node (lf 1949898) (lf 7305658340891777351716) (lf 1949898) (lf 1949898))) (node (node (lf 10182981059645553156114) (lf 105562176487464) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362477613) (lf 8043681230626878980140) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322158224) (lf 7674521151578461880332) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583272) (lf 7453376411968333201450) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 18143888187405) (lf 954863185889493046) (lf 18143888187405) (lf 18143888187405)) (node (lf 103366039781530) (lf 9150503894947532996662) (lf 103366039781530) (lf 103366039781530)) (node (lf 1777865) (lf 8560036929110215540756) (lf 1777865) (lf 1777865)) (node (lf 3178773) (lf 8560199086184591867974) (lf 3178773) (lf 3178773)))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 29139809902627) (lf 8043555121041219354652) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027736542807803314182) (lf 6051198663690790535176) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9445746397716005191888) (lf 999900282681540634) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 1433759) (lf 3375485) (lf 1433759) (lf 1433759)) (node (lf 11068262641749675245580) (lf 981890277923356712) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980237) (lf 7010555456314998652936) (lf 13758980237) (lf 13758980237)) (node (lf 16040911023) (lf 7305766427282834440228) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237139) (lf 126453166161960) (lf 1237139) (lf 1237139)) (node (lf 3557187603) (lf 9150593961442522431532) (lf 3557187603) (lf 3557187603)) (node (lf 14698569875) (lf 828753600296828940) (lf 14698569875) (lf 14698569875)) (node (lf 2105533) (lf 7674737344151785357360) (lf 2105533) (lf 2105533))) (node (node (lf 103914386137229) (lf 981890281211904064) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 7822338327135587500096) (lf 12953575599) (lf 12953575599)) (node (lf 12765570287405265141786) (lf 7674755343157132083220) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3375389))) (node (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 56628540203047) (lf 7379562406379015110684) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333810761) (lf 6272568599774962565128) (lf 57730333810761) (lf 57730333810761)) (node (lf 135805726957799) (lf 8560036935707285307424) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 9731940489) (lf 105562176487435) (lf 9731940489) (lf 9731940489)) (node (lf 846771849111306380) (lf 1117009263874179112) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 7969849198544423469064) (lf 14027448523) (lf 14027448523)) (node (lf 974965) (lf 8781442903887011250214) (lf 974965) (lf 974965))) (node (node (lf 10805747849) (lf 1008900880973791243) (lf 10805747849) (lf 10805747849)) (node (lf 11437512784544503578646) (lf 954873077803057204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577716441) (lf 1044936278015803404) (lf 16577716441) (lf 16577716441)) (node (lf 3227907) (lf 1044939579503476798) (lf 3227907) (lf 3227907))) (node (node (lf 10805829787) (lf 1035937872303685643) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744825) (lf 8265096218100487585864) (lf 141300197744825) (lf 141300197744825)) (node (lf 14832853149) (lf 8781370837496880168982) (lf 14832853149) (lf 14832853149)) (lf 3211559))))))
set_option maxRecDepth 524288 in
private def p45075 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38c1a9515d86f220128adc11b22b30de487550db818e1ed4465885721b5455e01e809ea2ab03441ab51538f3a204a89fc0f309e644fa8a7c4eb00be108c8a7515180be453e23b845ca297452c063514d80be11dc230514b8f6a1e7403b51498cb214fa8a3c00900e91eee3dd80c6a28b0b4c1a9415580be05528a1c0cd01be0d4a8a0c375051d44fe155847d0f03017c3c0513d8f0e118289dc7b1018d44e68538282a26f017c14d804100e544d63ce8826a26703c414f8307100942be1f58356900b017c86b88a3100a0a040098007215d435e02f87a10fa2435a898c05f02b120fe45d883ea16b031c85a8224a25f033406f8356a25b0b4c1a7512ba1a21f6285cc019018e42e43be48179146205a894c0e30a7d449e12882fc90bb210c42e512587f60d5a3fec7fd018d448e128826e8f671ecc063512182060d3a863c24f218d447e02f80e9013601d488ec79d0f51427e035909e8573022c15c511b855a446640688d4a1f71c6487d511786720fd288ac1310b460652889d0d10fdd205645d8814a20b040c8825111821a0d5a887c87910861eba3d6c81711461eb2886c10305ea0d3a885c31b06ad20f6390861110794396047810305ea4392884c2430cd1441e43e8848a20b0bd41a9510386360a3a880c73f21ff1d6c46788e311c143f6418880d918a20323c9c7931105427e18d909e8a83150431b50fb8e421cfa87cc8f11123238c44850f78c1e166a468c34307dd21f646988d08f731ee4063482591c621f2407c80f104a0d2287ac50501c943ce28886288f1703fc3c546d980c61edc40180c70db20a1a408c2bb018e42e440850f191b6203a400c8cb100143be3f7879d91961e72874c063053e43a2876c06102a943ae030815aa1d300fc03947a791ba1e9a873c7970ed9439602980aea1bb237440850cd80c643723fec7b111b61e923c5c08f009202ba3c3c85d018e1e2c3dd477b8ffa20143bd87870f32216c86650e38f6a031a3c0c0c70f621ed43bd87810f32215c866d0cd00ed43864658856a1bf2014451885aa1bb093414150db8cee43662118462a1af01cc0028152a1ab013481850d3812a13fc07250cfa19e031a868c8cb0f99433e3e688cb0f69056e06387b50f021f340ad48298f0e20a2866c00908b91f2646d87c8a167018485950cb80c2010407890c980e6428e06390a30f31431e193806b070a0a3a862c8bb0fb5430e42987eaa15742ac3fe50c183e6054a85fc327073142f646d87fc8faf23743eb485391b6214a85dc0c70f6a1e0442b845aa17323743d950b78fd6087a85ad0a30fd542ce08d90b1818e1ed43c087cd02a91f3e3e788bb100542be0a98073215b1f24855c8db0f311f0646e87c0a1531e1c40250a7900a031c3c387b8a14b093414050a391b61ec2850c06b064e427e127828e91871bdc3c8c79111854276390876b21373fd439e5099804600dc1375017809e405a476c76b0f2f23b43cb88df91be1d6a7fcc7211ff1419639b839f02ca0d8c1cb483d8b56149435490648f2b1e5441e509584ae1c5a834c3cb0c1641a23c9c79311ad1d0638c90950e81425e0b28398a12b0f3c3079093919a1e5c47690918e421db2847c5250c694236467882d91c620b23c7c8d10f1e21241f7508b865a0fba83ec75b0c7241f447050898e621dcc1d08754a10f1c143b647418e421d02842d03f00711e36448878d11e2420e394876ca103211441bc8ef106d41fe31a887d20fb238c454507b8a9e16d430481490ae920be41783f10f1e212283cc8ed11de20aa83bc36f20831d6c820882ea0bf1e34470905ea0eb1c643a0487f91a621fa447c88f11de1f7a839c8ef111d41c63c7883b06fd41be3f1906d91a620ba835c60b014a08ec0f15069847202940f150678ed21bd447688ef1179419639e90638c6a150646888d3115514de29b80d10a81418639483d306f9417e364875aa0bb007c01a8452a0b7094c12883be8b3f10bc2cf5057a0ae343c23a8d04a0b31dc43ac5057a09a344c23c8d02904b236c4125055878a0efa829c0cd01a218a2828c72f0ead413e1e48762a09b11fc2398d08a09701b4399846e80030024002800109da11cc22d815520932164823c8bb0f9d1a1623786850e2d41161028628a087035c06e8038a083234c472503f84a61c5a81ec72f0ea140ee28880e4a073180c27350378e5a1d5a81ac6110c71226e46d889aa067032c06c8244a063019c2558082a05f1934816c5030a7d40ae0338109010540a603384a50105409e0868354a04b0434811c40d06ad4086295885311b621c280fc31f0dc1167e04a8507098916662cf87110b31195632e86550ec5407632586410ec5406e2cd85990e664062808c0950856404280cc50100da121c214846ea02f019c085849f01054056102864d0a0618a2809c0670a02124c237501189ae13fc262500f8eb60fbc47088e3108d40362c58577032d402e3058762a013175c803c75b111e23bc46f500585c2400e3ad881f118a239a800c6030ec53ffe3478fe49ffb048c09681e09ff714bc29a80e49ff31cfc7fbc76b1feb23347f9c8ef11d93fc609681b49fdf1c4434c869306520a3a7f6c7190e4a1d027f5c5530aaa00e27f4c7190e821c1c1b64fe78d960cfc37e4fe584aa0c8414b4fe38d9213327f0c33f0d960b8239ec7190e793f7e28e8525182d) (q (ReplayFast.packedGroup 6 0xd52921c31d021a10041a752418a8a175a91fc249226e42ac140523d82220d5a91dc48b08dd48e6277885ea46f101c3b15235a23a0272919d08107dd432e27c90caa16f1f2485b522387d20f1c9115231863e0d3a917c31f06a546560349194a45b131c04e522b880248a618e9110a44f0c4487152258c9a0912911c361077d48861fd831d06ad487e1f080e4a43b0c741089186a077084481d521b8c6614aa90cc05b08a5203e1068069101d485e3d387eca42b14448f1503b865640ea909c4810c6601ec877821ea423470c0395031821640c2907c6070ae9483616b87aca41700f403952098f321f248e852078f7e1fac09d821d240b0db4416884707dd480e319821ea40343b43e78286a3ff43b48238782a3fb140429c5133820244ca8fdc74f23f319bc35d43ff87fe1d8a8fbc07b2387470c3cc51f586ea0e9a8f9c42908a547be42f87bb0f3221748f751f1890201ea8f7c07723db002422d5113a22643b28f5c85f216d47a6322853ea3cf416c13751e5836e053a8f1c32b0dc1456e8ad87bea3c300a413751df85a602ca8eec24d23b743c415f47db83421f6c15f51d9a15642928ebc79d00ed475628791d3885211ba8e8c1f3023643b28e7c84f0eb5473628780e4a397411c87651c9813647168e287a8a38f1e7403d51c58f3a01ca8e1c7c902a9470608284e3016546fe40b82b88f5b026c3d682b88577022c16a824b057546f63d491bba1a243b28dcc75b236f213c1f851b58c0609128d9c42d0e2d46860fb885ea31301cc85690c0a2f71d2c1d3517586560fa28b1c79922b71f2487651578f2e1da28a8c8e1227f22b431a513b821e14e289cc86d11c144ce32a853ea23f1cdc1ce50dfa1a2054a1cdc803208e43021c9c3930e260e6a86cc28521be11723dac06b0f691ec607d87b0a19707dc859505780be458a15dc30505751ff604387fca09b018c89c46d9862a1b62342c06d0d093f8e046913e91df13cc8bd477b80ca1dea475c1ed219523a6046917491cf0c4c8ad48e589ea4362471c087223d237634e905691b707b48d048d380da46220aac1ed02a9232e0f69132919313b48a848c5810e455a45dc05704dd22e6240904c80ef017c03b407380be01ca03cc05f00f101d602f807480f7017c03d41a181120682140c0630501027e043809e834702240d141a58112069222fc06508bd1176032845c8137021c04d44b3811a12ca22dc06508b5118e032846288c30194230428780c60a1a141c06305050a16031828482af01840ab415980c205620a9c06102a512c604684b0813b021c04e48b78a423f8a1b8c71d06e10dbe38e836e86e71c741b945698e3615a22b3c71b0acd159638d856486db1c741b642bf81160afa25ac08d09691cfe38c873e8e871c643a145638e36158a15ec08b057922d646988b49077234c41d480b91a6202a457c8e31191219e47188669037238c40d47e191c61f823bfc8cb0efd222646588888f87232c3e1485f91b644ea3bcc8db0ef1214646d885e909f2144427483590a220d2411c85110451fa642887e8915b22bc4564897915e225a441c8af110521b6457886c8fcf22bc3f340fd918a03f2459c8c5116d21ae462886a8e1f23bc38748a591de22ca421c8431171228e42188a4911b210c4464879908621e23fdc8a30ff5222e45d888a8fe322ec3f8477d91ba1df23fbc8dd0fed1d6e475875a91c323a43ad48c991c21d6a3dec8e70eb51e26472875a8e1f232438740fd8f7a03f200cc78900311e163c280188f071e0c00c477f8efe00623bec77d00311de63bc8018a14b018c85250c18236018486051ab83d646aa881c06b220546c602d9028a05f043c81744c5812a131205bc08f016d02ce04780b29fff01ac7ff428f80d60a3a14bc06b052d0a4e0358292852301ac148429580d60a52237c06d08dd02c604780b0815f023c05740b5811e02d2041c06701053fc60488ff0836b02440da51af809a40aa86ac10b21a93f960358fe4901f0cac87a42bb901e0aea8d6c2d304dd46ae0448119037206828b1c6330902458a8d4c4e30a75207e462881ea1d303cc87451a78b7a40f28d2c30901ee0fb41a451918eea0f24800517f819e1b82420c1f500c645fa3d8d1910c621ec446d87eb067e089240ac6290aae17d23edc8150fb510764518840882f1d743b08416882b10743af841490cb210c43247d591b61f528d1c08701da0b74022809a8ff3232c3fc8268a343045c0a9519f85fe46760818356a3370e7c1ab51998122082c8c3519786360d4a8cac20101c922860b1859c8f6f11a42ce40c7818e1edc45d88a10c31464e033804d010545fe08d917ea32303ec27780c6a31f1a84833518d8f6e031a8c5c5cd0cd14626088850101c9461e08891418a0603923fec7fd013d1f3618f83568f6b017c063805f0f6a232c3e6914102a546161f6821ca30707e48ae5181811643aa8bfc37902a5215e06387b51196215c8a6517d90a61e628bdc05f011a1e1c8a7517990a2213c1fa5177a22608928bac4230969429618690a4a2e704448b7517190aa218646e8860a2df024c18c80e4a2db017c06387b111b61e6403b80072271451e02f9146a2d3017c8b4516b818e1ec43da88db11961e6442b916980ea002422d51678b62114a8b2c06b063603928b1c07b21de08928adc1f50112456a8b0c0d122bf) (ReplayFast.packedGroup 6 0x6f4985c1f323761f640d0530980b600e2983c24b05b60ae2981c7350e2d4bee1a683c9014e0bf2979c30504964b2616a82b8a55713ec338845ca54f038c06882910042020a4d1c5071345433e0f690cf02b14a561e782b5077141662d885b708a50d6608180b286a30d6406783509a8741b44244a3b87ba0d841dc4a338c1602b40f349e993d2107a515c511203d287e36886a30ded28462e7905893ff148483344cf8486180426749e9a43a19a24c0c8ad11ed25762e786050cc5249e3b98762896f257451d89ff096e1dc494a8a1f146512de4ff89e90fce021c4c089270112070c10a8897252a12dc50f8a33255619a429892a693d327fc44b886d0fce26044938089011a021c0e1821513d212dc50f8a33255619a4289853109a2284250fc7e70112021c4c08927038a04c444b808d1a864b3450f92ff14554a563f380871302249c04481c512ba28ec2e49295143d27fe4ff8a1f0e3623844f484b70d924b226a1c98125e6249a4ffc95d147616cc4ff4981930228cc4ae8a3b0ee227a46a1498193d212dc4c08a2b01120234966889510d6110445b8a109a8712dc61ac6b9234d27fe22284b693d325742e08a3a9303257451d85ff078e1d8c3b989e90ee228cc4ff8087011630d44c086cb067e0b8c40e882110fe21b46a184b725324b262208a109a8704c42d185710ad2287a61ac1af12ba28ec2ff83c70ec61dc451989ff0112021c0458c350592350a95cc32307d127fe2ff876313fe06bc0f24e538e361ef261bc5c325fd27fe2ff895d14761dc451981af13fd30d62ff81d113ff0224046808b13fe12fc2f98e530d7e0c9428886e093ff18ac044808d010e2844364852109a221b44708c37186a13fc082853c934710bc23748698fd20712267c6690cc6107c90e8418896f268c97d89a3096e2604434813113fe133c51985a525924ae425f8a2a899f133c4ae8a3b0ee24ada25bc9ff10d204c44d1844b143e1b2c9818a330e36257451d84bb0ace151425b8a2aa6071c6c2d284bb0ad1268e043808d14221b24269886b13463f3e38e87bc90d327fc9818a1f10d228cc2d280871f9e4a8c2928d8d260b135c29b4fcf93fe4c0c50f88691466169404692b91422146c29b8fcea5df1ef43c886fca57302340438d8b09c614947e752ad820a02ca951c05509be423e215845290df0d7441a836c90d327fc9818a1f099e257451d87710ec621a41e292a290d3257451d877113fe4c0c50f84cf011a0224434929114561d8c43784b7142112ee44188e0896f1cbc2ab861b24be165c25d84b708dd21be267895d14761dc4044808d010e134c43787e9078e249c30d81c3042a198a434d303143e133c4ae8a3b0ee2225440f92b8899f133c51992ab0bf218144498a2b124e21fc2a292950acd133e044808d010e16948479291255a28ac49385fd1422146c267886910fe4a542b4508f811a021c44a886b211e28ac2fe92eea11f224445485a50c22423a981c089011a021c97f8a2b25be181c3008a111466146c966889510d64b02980c6110c6d4bfe2fd85510ae94bf638c88aea5f3153c2d8857492bb257446788cd11223fcc97c8a1125fa28ac2ab92f0a5fb0224046929125f7112c50f52f992ba21f438c92f78d921e2297ac6c925314bce0448087252a0712978c5fd0e4212fc2f792e7a5ce1afa977ca110a36133a976c1650e6e1682975c737072d4ba635590fa92bb1c844ae873ea5cf1b3c3078768a5cb0d74971c3d306fd4b86336805b085a114a96fc54f0ae94b7625f925ea5b71cdc0b28396a5b30b2482a52d7847a106296ac5fd097e17ba967c5ff259d4b4e3f388e0a5a31cdc0b285b50b354b3e0d785f0a59b18442ed52cb904a15a2964c089011a4a442a28893258f21fc2b252c58e4241d2961c52125831b2426852bf8aa217ba95ec1af2577155c2f852b9a5721b2c95b8980a573021c0458763078a2604171833f078627a295bc3c50ec54ad62d8865ea567441c1f8423b8b62198a115c23b04560392958c33f05c54abe09c81c492bb1aac4ae52ab811202342fc860125554ab6044808d0c1217fc955ca2b2522287a954c3cf07e14a9e3648a10a54b0b2436052a38d962602950c18903c14a7e87f873ca53b0b241dc5299811a021c94c529ba1fe41d294cc52109a14a5e04480870432070a949d29311254a5609c89a2a52721f483a52918a8a1772947c06310b6438485490e3001e0a0a946c08d09ee217a945c08f02020392944c01f04dd4a1e2fe85f4a42f087490b809aa50b01540585225821e4892941c7a710a935c607a80e901e635c2940c42308fa49fe22e927da2fa01da8a0c205021e4502472c06111ca41240a9527b80860184075927711b649e63e487a4a4ef06fc04d527586120fb41ed527386120fb4938c7b9083a0f6a937c60503cd49b68be8074a4d717e430181b5003e02c2934c0490161499e31285570bdd17a62f48ff08ccf1734330c6670eba1982932c09b242e087a931c1092053013c814526183f20de40a9525f8aae17e430d85eea4bb16040ce525b82220d4a92cc68b0e2d495e3048762886310c438b5255a1560a0a929c37910821f3c14052518cb214da927c31d07f648f2926d1b308a549260ee92492497104c2058762a493076c32a835706b2038c056853ca48f140423743f987f2100c3b1524587f2))) (q (ReplayFast.packedGroup 6 0x1b4a49548b8a4a11c406e80cb00da522ca49c53f1bad524630392dea9171494238847b283a01ac6dd869d289219ac6d9829b12c252168318742a907149423880dd0196520c29f8dcca90752140c1852508e20374065948b00da149423880dd019611eca41548da91a1214a47c47b1f1152367c2847d1f3952160348067290a066aa45c53f1f255216292847100d601a4a42847d29123e547838e1b1d263e5c2bf857701e207b43358ed90e2e44dc3cc87c902aa056408d83791cba0ecc7bd548988e25072a12cecd2849521e0ef80aea90b0374065806d290714fc7c15481804e006c0e9814e9c7f021c01e809d0f521e943ce90d110be01cc13b81529a8f351c71f81bd1aa1351e0df81b91a8d51fe3e48152a8fb1ccca10547b8e421da2a3cc4bf0d7d51de17b834ea8eb0de418990ce8f0f1e1c23151f9a3f2118aa39c423096151c60f990b2a8df03640139403036951b606d80d907ee0fa2a35c8cf28d320b41b65467988a317462081bb18b531166228c47037a323a622c1bf03723112481c067010e02344818c4f09be33baa32c06d00ce33b423a8cf6a4ff005c003927e991b01b40348067191a11d4642546380da019c6568475194550ce1e39432a88b51144f854618f32214c22d5283a5060272a2fd1370f3209fc42f520586ba4812a2ec34307e9516e036806b00ce3324a2ccebf054a3bda77cc06d00d6019c239848119913b060358067199a3b041528ef893570d0c4d5513f85320a6c67248c7a27e231aa2bc0d900da01a47188fc106f219dc7d791751fb1513e06e80d900da01a4a275455879e0e72a29c06d00d2153c2ce54518cee0a644ad544f8b3a155c314544da47a3dbaa25c9c3146209ec4aa54498b82511e99680dd01b201b403486290e5e155c2ce54438e4e510aa22c9190272263aa1ed43d0ed9510e31a88a728833fcca1fc6d10ed150f689f88f6a8770faca16543987a6420ca1bc3ef286b213c47c4ce78532339a519c3cd146550ce2ff81af03c150c608b90b0a85f18243058452a85b036c0658356a8570f0c20d54298bfe1d8a6e4cdc918c60a8c6da54279d820a8c65c542580d6019c6628ef5054a3af2766c29f05363b32a11c29b1a255086036806b0d31507e036806719da0a6c76b541d81ba032c29f51698f3e216423b9168a8371af4349527583de49d2a0cd0ad02b1505e183904c8ef71dec14154158e2a096aa09c249062a0a0a8ebc52b23ae21d2a08c50f08dd503e3449364a81b1b74349540b89be502621584c4a80f04640de81a2a80b42541475403878e402aa00c5d503494ffe03081fb0f714ff608081cb015d4fee2f5859ea7f30c3414353f783f2054a9fac0ff010528ee1e18a3aa7e701a403393f1848606529f7c06b052200bc07253ed87861d8a9f5c54f27d31cdc38b53e78eea413a9cdc7050e0e4e6a9f2c6050cc94f8e101931ea7c3078c0f080510165423e336805b211d4f7e366809927bb1ef443584d4a7b718442eb5139a27222da9ecc3cd015a0bf29ebc437089200e29eac3d307e14f4e2e292fea7a3015405b53cf88d21a629e5c71d27954f363b98752a7971e24836836ca4ab495403b53c98e3216ac94d53c79e7a35fc16b8f52a78b147437a53c38b724dea9e0c243032d4efe121841ea77b3fcc3b553bb8c16139a9dcc215032d4ede37086c6a76b1b2c45753b3915e233c3a14d9d9b4a36740dd8d2aa7631dd43b153af887e14fa9d6c72121fd4eae1ae836ea7430f2c047809127414ea6131835d27520db297cc60125f121a6434875aa75320d446c93a2a74f1c9487fc71921fe4e8a9d2c5b10cd14e8e355873ea743181411e81e2a73f1a74336539d8a8a15929cbc095012217ec9cb539b8aca0dbc9ccc83511094e5e2a885f4a72b0074017826ea7270d5c17d53918c1e420a9c7c7bd0f221bd2461c8c30f794e361d2937aa7170bf406a80c906ad4a062799280a7131ef43c886f8a0e341c447953878d9223829c2c83526e14e0e2119312a70314fc273537f8c2217629bec03d00ea4474462537b8e5e1d526a5c1bf0372352a9bcc09501261b129bbc32d0df14dd63c887bca58f4b1c3c444bb8976158a94fc719253d4dce39785c10ee61d529b8c8d90e7d4dbe0de8d54a6db0c8412a8290a6d742b40a9536986364d929b3c0550165096612c8716a6cb093c1485363a55a0f34058536189e6108c231917109694d7e216854f0d6a114a9aec06304921de291dc42924754d6e086840d069d4d6627b84230cee118a9abc67708c14d5604684f510bd4d4e1558f0ca6a30c4c0fe90e2a69f0a6c1248266a69b040c17680b2a6971c9c3b55349821a4d1e10180e4a68b04349a1c20501c94d0618c8352a67f140429d533d9afe010c6e74fe987e2211c424882d10fa3fa299dc5450bb14ce62c78716a65b01a49965337a63e039404883bea66b0cfc80753338dee4cc63c888d4a65f108c279847b24db49b422d532d80da1662995c10f020234ca994c4ed08ee49f693e8460a64f00f4264809c8f5b09343d653258d1e0a5a991c1f302360682916d31f0d814896074803d244a193429c81b724594c8607a84eb21614c7e049832301c94c768088d30a6370c9c14753198c5616b298bc1170236347a98ac31d07d14c4e3be879aa16301848585153a2a60ae2988c2d7261f093415c530d822e) (q (ReplayFast.packedGroup 6 0x5264036806711ba4cb423894b11a1e346427694a90cd632eca55806b00ce333c12480691916036c06c805d0eea1dc4327942d195233940f680f9060e0a6447f8cff07d20dd4140880121c6241c376909c91ff0c1c0f6805d06f20fb414088ff214d52c6a4c806d00ce2374996847100d601a42398ccd1912344c3358cb9295a1dd43b8864f285a329c671829912c203dc02e872121f623347f987690eda13ec1f688ff28e952be84990faa95b52a4a55c1810cd152a6015801b0ae652763018452a93301b40338ced19e611cc6784ce788e203740658ce70a75524e183824905ba524aa43c0cb0036521aa49c7fd013e11643d4880105055206203923ca82f0a64a0b5245804e006c01488bb079a33627c7c61b0369376e0f68224998301ac0338307060a3302673c5770d4a0bac9968027003640741e38cd98896053a649d385275518fe015801b09c215cc22942eb8d4a15dc0338ce705d6191431f42eb99ce15dc03382eb0c7f062467a42eb8aee1a946738ddb01b6032c035806900ce192431f86471f1e06242e28cc5190632843b194811926046ca49830d06260c1c66c8ceb19ba0bac922549380ce11c4015801b08a6131c48180f900d2320c0f684ed2161522e06d80cb06a53e3e6738067291615da77cc1af1cbb0d841dd4ddb99ce3be42bb4ce78d4a15dca20806d00d601a467386450c9218fc3238ddb01e206242e28763290238fc7c18e1b1cba3c1c23e811b1f2e19ac6378ed89c7f006c078806d00d601a40138477090638647c48f0303da19ac76b91370f3e1fc48f2821e9bb701b40c48d7d9d2611dc7474ce799ce06240c18e9699cf01b467381891f0d339e238847719ce194432b85b101e201ac034805d0056006c22984c709ae138c3b181892902397c7858e1d1f1e35f408d81f31c7d339e0c48f948d4b5104a248a352926168c6738a310d4a1c8c39e88cf105a20942d185b514321594386836f1339339ea4985a31bb65104a248a35120a15dc23880dd019601b4035806900ce0174a4c949d0d3a06246738c8303061ccc650853f0d3633c429486cf09da528ea3a909ca93b5264a248a3500ce06243548cf6a93311c406e80cb08ee11f4a4c81890a7e3e5aa4cc47708e20374065806b031219ac29f89551e0e0a6c76c5493a9265104a248a35293a28c435294a2a9275104a248a35143216a4033949308e201b4a0e88dd1bda1d0aa49d441289228d450c85a91bb611c406e80cb08ee11f4a4980dd019601ac335853f1e42507ea4c8ee89f830f344be4ef980da019c0c48cec9bb751042bb8fc11bb6112c2899449146a01b40338a190b52507c77c8dd8a83f01b40358067031233b478184831f1219aca0f89549bb751042bb80dd019611c429f8ddaa9475104a248a3528a6267439b90fb1386512e46792cb905a4eaa6edc06d00d6019c7c18f191a0606246ed4fc188e20374065802b003614e422985711bb2514c39b873328953be66828ddb98ba19aca4c8dc09bb301b40358f1b1df23c626e0cee509023b8a62ecc5d0902120c7e44c5d9f8212147e24577a88215dc0368c5d1bae3704036806718d2120c6ee806b1b7219aca4c8db09b8315dc036806718d231746eb84831bba12046ec80f51bb601a46cc806b1b725104065801b0c9218fc3238da703da19ac6d887630082092414d91370f361e7c3fb87f104d2087c16981b7015e34bc0dd82db1b3e0ebc6e04deda596233a638c06d00ce31a42408dd908e200ac00d916698bb01b42bb8ddb18ba52222bbc47101ba032c2bb847708fa11ec6388deb1bca47a46f64c718aee51042388c71283a528aa53c29f12a9528e23b94a3294b19ac6d954a380d636eca4cc29b12a931c6238857708f611dc6384e3f89e637a60dd8e3e98e331c42dd8de898e34be403580690056006c30d8c5d1b3636ec6f0866b08a619243238db328de36a46d080f1023631be8e1913698bb019c034864518b719340ca470f8a7e31b22bbd44100ce31c4387890500d631840348c5918ca11c402e837b283a31b4276847318de063c2bb857f18ba1c5c0f680f928ea42cc63383b318b51c3e0348067293210962dd819486f7019c0358c6101b6032c189830718ce449463143778cee0c5487190e108c60054213842521d60dec1bb873d0e1e2332a4cc6490c9a31bc2398c6ca883019c315852528825264a448c6ca93f2164870904721c6003487654998c565104292847101ba032c0368067293214fc6815499a88211c406e80cb0a7e5262673c06b00ce333c0c48cc499a7339c669549b925208644f554998a4a512406e80db00d6019c66694991a1e16aca4f8a390cee1b8468a549980ce1494a45c18919e1520e2f58628a883520ca45818929321a74292944108f65214a4d54a186264572a4dd44108f65264292847128920374065806b0a7e3c843358ee905362582a20d4492942526c2d585a514722884a2989a50e3e1cdc4e493ab288220aaa4dc52508e2526aa50c52508e25124a4d949f8b561694510949d8e66514aa4dc0dd019601b4a4e5499a916520c292847101ba032c0369499293612140c4949d8a7e3f02a4dc47101ba032c036853f1f89526623d847d2916520c292847101ba032c0c494938a7e3f5aa45c52508e20374065948b292611f4a4bc53f1bc952564168372a927149423880dd0196) (ReplayFast.packedGroup 6 0x1b8463a47b186ee0bac0368d411b16375c292806d00ce31a42418ddd1ba201a46cc81fb09de03d40358db900ba1ec46e590e30f3a38523d8c06d00ce31a42418ddd1ba213bc0348d9900d636e46cf8da70f6231c433589051b620a6c47547b180da01a46cc806718d237440fd80f500d636e402e84c70f6234bc26f8dd526aa1e6470ac66b226e36c23d8c06d00d236640338c691ba207ec27780f500ba021c01e918d0ffa1fc43d882252876370a6cfc5d300da019c6348dd100d236640fd84ef01ea01746cf80c69c1f228c30c4d9f819601b400d8087011a02246978dd51b3e072c702c4df01613746035806d1b720c1c1898dc31ba237a61fd942c9b9703740368087011a34bca058dd49b170ddc0c4893e9ae71b4433c47938f261d0a6b3c6d107a64d2a6a0c377127e0bac23894890312194403686570ec61964015801b1b4e35048b34d5b81b2009c6aac3c703693506033806d18d201a46cc81fb00d636e402e84c709ae138c6ea8d2f011a13d44b48d9f00ce01b463480f100d236640358db901b6032c02e83c3078a0eac1aa8dd11b860de4939496981e225a2654c83506e50dde1bb8471127e31962dd941c985b1964a0e4377927e01b403383770ae231946e584771b990dde033893f05d601ac034805d195213e41bb8dcd19e2386c783847d03f63e5c33581831db23a4c020829b01e201cc3cc88530f9205640aa800d002a517c231437785d632a42388067127e11dc23a8c650306328407c86310b76019c0c18ca100d2320c0fd802b0036114c2638903185a01ac66284f90b4601742e08a3506ee528a654c93f05d601b46e58f8303063a3c318806700da33b471f8e8e92d3046c6f4493f85d624c6307932c920f1cfc846836e91ff03cc14f83070d4b217c8588799000a01ca32ec06d2932192e325847b08ee3e4a325cf8509023e0a31fc06d00ce15dc46e863f08e6344a2bbc47b0aed18fe036806711ba34622bbc47708fa3f5a175c47101b615dc35282eb11fe192c31f847708f652a432e89071f264094334490788e211eca54864b00d2019c3b189070336036ca40465d91fe18fc23d84770aee1a94175864b0cba52ac7c948bb849a413232ec5770d4a0bac47f863f08f61974483847d00da01ac03488bb291a3ae47948e3b1ee203c40f688cb053e0c1c8ae837528da3ee245dc5770d4a0bac47f863f08f61974035806911763854707866b053e38141e294871a820b7449848bb8aee1a9417588ff0c7e11ec483944100d622ec77d8e8d0cd603c40f68ed300820a6c12491370f321e6c3cf90f10fee1fc410f8eb700d63beca438d730376395c1d78f31061a4c1a45dc5770d4a0bac47f863f08f6241ca20806b01e622ec73e866b03da3b0c02082a500e61e7c3f8821f044a0fb478a83c50756521c72881bb1acd241e32681811f3522ee47f863f08f60bac6aa84c709ae241c27182d312d222ec0468d8a920f23fc6aa8ca911fe0a7c2bb8907127d355623889b699530a7c4984969860e0a7c23d84c709ae22ec6aa8d8b0cd613cc4758d5a91770a7c079803d1951197632587628c7f15dc35282eb11fe192c238806d0c7e197424094ad1f0519760368471295a3e1231fc5770d4a0bac47f863f0c960364036806b00d2190432689691f0a38a478d8ea701e207b432e8fc905461d8c45d8f61060e232c8ae83751f520fdc8ba86eb1f9522ee0368029080e22ec772804100da01ac78d82a301b6032c039879b0fee0d54773c2491d6f0b4c1344e2b861a433245dc2f3117525a6352857705d623fc31f864d00d2019c4b4819a936f0374065853a92d323fc24286a50aee0bac31f864d0c82192c23880cb00da01a4015801b0cba3aa471680f103da38ac3b18eb708a64d8c0a48d8912d251b47d5496980d201b471681ed01e201ac78f831306f245744db88cb12260a6c7b280991dce0bcc4b44eb780d201b4716806b1e3e51b47d5831322ba0a6c9228ee69c5701a40368e2d00d63c7c1ba88cb1eca036c065919a99b30a6c91f465d819611c406e853b098e1a942bb82eb11fe18fc32686410c9619ac27187630cba241c6178cd9079a364e498893f867e24fa684c33f13ad33662bb802700363362673cc2f01e601b40358ebf1ac2010416e8ca9a38a2312617c32d053e516a483c02700360f2c66c465d8ec64fb4036806b285a3bdc7448d6f1d9e03c401e91370f361e9c462809d05b606ec79783af1ca918fe325847100da3f1c7c384811f8618fc0c086628c97036c03687750cba241c617864b247a3d8a617c06d285a3d7c2408f60920f1dd406d847708f6241c325942d1ed1241ea268fd48cbb11c406e80cb00d601a402e80f3120e11dc23e847b185e0a7c6548fd51c723f74335865d0a763bb475b84c709c601040f694931b2532a63ba80db01b201a4327864b1d5e38c4465837506f20fa47d74c2f9e4e192c790490780da01ac61789071e3a192c6ec4c2f9f0a3e1c240864b1f05241e183829f185e03cc3b8877500da32a448391f5119532a624291830ee252bc4b04c2f80da01a47148e2b0902192c71349079f8e193c75348ff85d61a942bb847100da01a4033932d19ce2374a4c89071bb2340c6428d090cd632dc12494ad0eea1dc4327942d1946338407c8299185e145c47f4c2f80ce01b4a168ce1185e25843768ff8920f)))) (q (q (ReplayFast.packedGroup 6 0x16ec6a047ad80da01ac78c87ad06260c347d383b51e811eb6034806d1c4e01ac78c80f1007e006c0148d09226e3b8c13782d305ea0ba46c187ad1e81342608b91c28a2f109417882eb01e2032c036806b00d2006c0db81bf0372145c78c8e271b06399c0f680af05a6342487282ed1dc63d0489b8249061a454a684c06900da389c0358f191ebe36e4874829f22ba1e647d390f1076a4c3c7a0451785d606fc0db82f101e201b4065806b00d2017400d8d8b0a2e38647058d3d016202bc27284df05a631a47128e111b72023427590e9053e1e643d0885f1052085c1a44517804e06dc06c82eb05e2362c0da81bf084a01b423880cb00d6006c08b81ed0a2e37647818d611b9602c463484df1dee3c5c04684eb1baa34241da8c2f1d7e3c4418488ea9bab01b40358f17011a372c6348ef71de60c14990451785d6045c06c81b7004e0bc46c581b5090206fc03684710a2e35d46c28dcb18d235bc6e8d1c321d1372e015801b0bfa367e2b784528a2f036401381b505e2019c1758131019601a400d80b10a2e064c2fe8c688a2f145c065801b1c09145e6dc81ed01e201b46e585171b3d372e045808d1e7e3d741da829f22ba3e926dcc06d060e0c4c1868f57076a3cba6cfc0cb003602bc16981ed022e03c401f806d00ba217c3d9815b0f32437403990e9185e09d468482b91e5d362e0dc81b701e201b4065806b00d2017400d8d471c9a39646f880b103da139426f8e6518d202342758e5521d20c1c8514d418a4a2482682c2eb0262340e034806703250756065801b03aa3502212c47101ba032c212853e99c3434408b88db04ea1dfa66dd11d21d1332608b8154985f30bc036945b19470a6c7674c9580d2019c0ca4657822e46ea328c6510cad1096175813100d2019c2124c8580364782628c0db0196319c1a74975a4be06d2178c06d00ce0bac06d80cb19da0bc46828975194633246428d030ca2325407580f718a2338432b8c6728ed3256328862b1b16195a642c62b00ce01b40348c8503da045c87690d10fde1f4c45180d90196009c07c821f1b1606dc0df81b918a232540da926b0ba61d8c3238d0709de1862664c06700da01a464282eb19da25d465181ed022e43b486887ef08e2507468180f90a4a087c0db81bf18a203e4033806d00d232140f6811721da411c0358cc90196017400d80af05a6367c66d82ed0a4a145c6708905060e46326cfc06700da01a464281ed022e43b43e590dd00d63324186930e996f06fc65b4d098196006c17780ae9a03022c126877c99f7010c65bc0eb013925d6036806705e2063c68242f188e20364065802b0036168c4ba85610b4a16a42298d09196e0bc43018245074a28d2178c2f10ec610448198c718c9e4cb2178c06700da01a4642811700d633246cf90ed0f9643741788c9507560ebc67d8cdb06260bde12682be85e3019c0368069190a00ac00d845300d633240658089261a314495184e3015e340468182f105ee13ac6708c7101f642ca684c47112ea1584015801b00da019c22984c70b5216940348c85022e04c406d81b70c16342462880431ba2372c64a81e503e60f3487687cb0f4e02740768db89ba3019c0368c510262328c0f380eb1b15372e2d181cd0ec624c403680671a0e193c6d3d44714693426238802b0036114c305806b00da019c6648069190a4a8c27180ad1a02340c04684eb18d2338418380fb216207b40f98ca327fa32524bac06700da01a42d1813101b2009c6d88da718a225d464a81b5039606524bac06700da04c46d88da718a2168c23880cb003625d405880af196e139403680690b320f143b184110c9e40ca65bc06700d244524bac06700da01a4642811703e643b43e587c11b4e31442d18131036e04f40238cb7032a019c03680db0056006c0ee81db0ec610448868ce125be342422980ad12e9369e033806d00d2321408b8dcb192a07cc8ad8da69b97010c033806d00d2321408b806b1992036c06c8027036a06dc09e87bf0f861f243d4926121da33ec05c81ed076a026c6518cdb05a60b5c6dcd35b19c136c62d1806d00d24bfc2cc861b2892286650c85ab1441369e02181bd0279367e033806d00d232140fc81f319f60eac64a4d998056006c300949c9b17019c0368069190a07b408b806b1992362c10f87ef0fda43443eb926119f60eac8d58c949b1701b403381bf18a2032c00d81b71a830f140574cd781ba036c37046578cae1d8a63ac7330d3131c6183830d19ad31ae1ba815898b30de446549698e66168249fc2dd013d1ec630c88a30fa51c3e82c853885d724fc238802b00360bac1bbc5b508a50bae1bb893f03120baa294c06b00ce333407c8c9c86f7213c1f742eb927e16ec1bd82eb0f6213e41bb8471127e01ac034852908fa1c3ca0e8d9b1b7607ec4b48d3309ca137c6ef8c691b8a023402e88fe92d311c4a0e84c718b237144b48c69a85a319e207923692d301ac6dd80691b36131c06c805d004e182c2fe818f036a36a44b48da098b303a401e806b1b76017414f949329491c3e06e80cb292d14a603380dd01961c3a1bdc2eb0f6213e41bb806708ee11d4639806718b219ac62f852906f53166043808d1882137c635437b80ce01ac630824906f601a462c81fb00ba438c4008c69209a0a1c14c837918c637a46334c6981ba036c033866f0da2) (q (ReplayFast.packedGroup 6 0x32c91e853b0a7e0d4c27093e684e711c4178847d01ba032c036802b003652341398f9109ae1c3a139c2f108fa1014175806b1e1a43a47a991371dba01a470f811700da523401f807308e2017404684f3084609cc3e58c2d1d32236c0f68ce104ee438a139c0691c3e01ac78680db019601743be8d0104ea09cc79e815b05d207b40fc834f1d3210047bf440585e211f423b847101ba032c036879910a21014a468f971a0a196429c84c709ae3e442798c2f884612ca202c7990f921e6c178847705d601ac0348d050f5a197470d8f07022e49847bd8c2f080a19242128f94880b0bac178847700d2386c08b865d08e21f043d3803f0056006c67384530ac215bc202813c99cf131c26e84df1af20274202c1b7206610149f64c2f85d60bc423b80691c36045c0358f070f3200fc7c6808d08464d744dbc66b1db11eb66fb8d048ca707b4325c11721d910960fd90ec85e3192c178806d0f5a109423880dd0196194c7c4848322923e0a329c64b00da1eb4178806b1e0610942388c2d1f0603d43298799226e19ac76b46538f5a0bc4175806900da386408b8471084a192c6168f8301ea26dc3248f8703f613bc617865b0ca6032c00d87d50ec60eac1e383c51cb202bc99181bd1ae930be034806d1c3201ac781805d07263ddc189837911fa056a4dbc7ad00da11c421280691c32192c6168f830d3a168c0358f032892149451a89b7185e0f3c1bc8393138530be0368f4b042a3ddc20089e307e6441c3a149b785e201b43d68471084a192c6168f830a4a01aca538f028c970bc403687ad084a11c43258de928391eb621282f105d604c423880dd019601b4015801b1b1639343d68f61090212147af8f651b0201b47288d6f01d201ac77b84c7136e1e6c89b866b1d9d26de074806d00d238440358ef7007e1e9c04e809f0cd606f46178ecf1caa0b6c6dc8f2f247e0ed41bc8f568f5b3934238842505d60bc401f806d0196006c07989b7022e339c3d68e511bb20a7c18390e90f361f043fb866b1b82092491f83751a7a139413482d3015e076c3b1841122f534f6065802b003602c422981b71ba91eb6036847101ba032c00d87ad18ba14e49b1865499cf26dc08b80f3026211c406e80d9019601b4035805d19ce31746c18d871bbe121478f8fbf060e43a43cc879b0f921e9c9308fab07fa489469e8fcc9bbf03cc06e80d9019601b4035805d1e36377c7de830721d20ff43cc879b0f4e489469e8fc69b0f00ac00d8d8589ae404497f84529b0736242428d8499cf26dc6c5803f08e201b46738dd9053e43a43cd87f70cd637046c38d83090236126c3c24905ba09a2673c13101ba032c015801b19ce360629c92f908a5339e673866b185d339e26b84c701e600fc03987990f361f243d3866b19ce0c1c6c3902f1b01361e036809d013e06f449f82d71c2a391c1da8eca9b0301b402e8d871b0234f60fd9354936f03cc01f806d08e201ac0348e0b1c520a7c24084851c4e01cc716879b0f4e394469e89b7098e027c16e866b1c01394606e80cb003644cc27193629c9b063c2124e3f85ba026a712c1fb02a5385603680691c023b7c08b92609c0b0cfc1fa4df788e230b46f8d4891bd319349964ddf81e601b403580691c523c6c7d48ddd853e0c1c8c14c8585e632126c5c40d2859354606c80cb0c1646d23d6c4e318b9145e0ed8762884b0bc4175806d00d610947478e790a2e3a243d6948b1aa20bd4738829b0196006c058806d08e2037463489490c0a14e44aa851b1d4935462728c688f5b01b40348df7022e01ac73c803f08e200ac00d8d5101d237743d687a90136027416984c7190a39c489b879b0f82362a3d6c06d1aa203a40358e79007e1eb26eec06d1aa203a40348df7022e01ac73c803f01b6032c6a38ddf1d3a07e4189837924c245743e8829b083a39c41ed83eb069e0b4c1748ddd1d09377e06d80cb00da0fec1da8e85225a3776035806d1cf2093418680e90572204c3d6c79d00e644dc1518e710cd63aa228bc2eb00da01a42128df7022e01ac73c82f121d20c1c3cc90f10f92498474e85170f5a35446a383b526223a123d6c2eb05e210940368e8f0a2e06dc098806b1cf243a43cc879b0fee42f4183829f007e11c4065801b015e02c43d68ea90906138c75247ad80d601b473c806700d23b9c73882ef1d0a06548fd90cc8a2f01b40348df7022e04c40358e7921d21e643e492611d3a1e6c3fb87c10f4e03cc01f8471027a158428b8ea500da00ac00d8453098e138c04e8d508a2f01ac0368e79053e03cc23880cb0056006c2418ea90cd6114c73884c7049202741348d5105a60b5427280af1d0a0ed41e381e0884b0bac178803f00da01ac03480f1084a145c3d68ddd03da382c7138e1109061494874829f1c5a1e6c3cf87f70fe2089c034806d00d6382c3358e0104920cfc1344ddd85e20bac036806b00d2377478c8e271ebe374608b8dd09bbb0bc417580f1007e01b403584830a4a087c3f7879d00e630bc6ee90e90cd63c7a6eec06d0cd63d926eac56102791eb63d68d049b1704f42b084528f5b1eb4238802b003650bc6344d618c12114a3d6c32d0a2e109417882eb026201b4035806900ce01740ca87ad1ac23c647138e67264607b408b80f1007e1f643ea879d0f86434489b813b24c2236c1ae92068f5b0bc417587ad1ac3) (ReplayFast.packedGroup 6 0x56c387840b05e201ac033851f010e314c6258c4d08ea315c3358c49053223ea28fc4df09ba131c238815b0e1e102c139818f05e20bac09880d900ce009c28f8ca7193e311c276946301f630b40fd81f31956323c2f58d5b03ce06d2616c04300ce01ac64e830700ba1ff416e866b1935147e26f84c708e2056c387840b05d6045c178806b00ce30b46298c4b189a13b428f4c518bd606d2616c1ed05d6045c616470f89ae1c3a616c1bf237a33ea50cc1170a3d283643084b28a3f07b428f41cf83da073a4cec1bf121703ac90b470f81ba032c015801b0e1d102e205815b0c7f11c4632463b810e02346b1440b85e211f423b82eb007e056c139818f00d618ec20580f10c7e242c7928d0900e631a43358ec0921703c423b8dd1133a342489b890a933b374423b847d0cd63db417a8c508c7f11dc23e863f133a19ac6c8499d837e03c401f801b005233243e587a7235a026a31fc1170c7e03c423b806b1aca31bc6ac463f81e211dc01f81170c7e48446348ec08c7f11dc01f81170c7e3424874890b98d23b42205c47108ee11f401f811700d639ec759840b1aa619ac31f8e728817102c3358e72881701ac73d803f00ba0a6c124840b09be31a47568e8b011a108c98990e88c7f092414d808701d244dc3cc87c9217a4d74876845701820a0a31dc2eb05e209cc0ad847d08ee00fc0c7811708e201ac02e802b003618ec73d8eb30ade101433584531aa639cc26e808701d244dc12493831d5918ee178847d08ee056c175811708e215bc20281550056006c22984c701e200fc03587cb208e1e9c3cf8cb700e635946c8829b0cd635621eac94f121604e449a415b85d60bc4098806b02b611ec23b83d50c7618fc79093f3285a3da407990e9053e0c1c3cc90bd0cd63ba491f824906ea515c141463b85d604c403480670c760652481c1bf0372353231dcde907ab24c417883d51b4e11c40ad847b05d611dc08b8273026201ac03480672892065410a863b1162213ca448f21133a27ac4818c691ed243a43cc87c924c20fc24cec06b1e4210347b4829f12c1240e06c80cb0056006c1228d511ac10f5623880dd019614fc0ad82f108fa11dc23d806d00d218fc2cc860f290a0f5247ec06900da166406e80d912050f560358f210cd6507a0adc2eb0262056c1ea847101ba036403680690056006c2cc88fd08a6240e97f862887ab0bc40ad8473120618fc175827308e236641ea899d0ee219a40358067199a037406d866b19721acc81286e119c6514468a499d80ce04c40348195046e4be44948a21027226921eac2f102b611cc033890300d6333431f82eb08f204c406c806d00d2009c2d48db10b324be4307866b032a4fcc11b8cb9295e43ec10a89d7036a09241ea88d9192e494c427829907e9240e175815b026219263248de908e20374065853911fb5244a248a190b4a16a451a4649826232520adc2eb026201a4033815b0329147e18381cf81ee42c20adc27305e20bac23880671be2343c2768c710a3e19240ad81f9039e33fa0adc11700ce01740a9815b0f96021c04680030f82315468684df1a79192603380db01f630b20e7c47100ce073c6cc81f319320eac324451f81b20dd413982eb022e019c6f88d0f05e213b447e80db00d6333c1bc83e919fd073e06c806705d609cc08b82f11be2343c2768a0d19fe23f406d81cf06ea0fa20e7c27305e237c40338d0f05d6045c27688fd0a3e283406c80cb048a240c638821500d6333c02e815b03e61494a248c9913c628d40e78c69133a255467282991fd131c60358067199e036c1838c2da04a339228fc0670a3d283603380d9019623f4122890300d6333c02e831306f207e40ad851f8a4e147c07d8a0d19ca35446344903810e022462a81cb193123f60358067199e017420683fd19ca33fc18380fb06f207e40ad839f11f91eb61fa863d115a213232ec7110e2a0e72324cc710ec509ce175806704e61eb467894650c92011c3358cb48c93339c263890300ce09cc23882eb00d2320c08b87ad0cba33c417884ed0c9207ec6708cdd185a1f2c3d38d0528ca01ac66280db019601743358cb504921df42118cef09ba137c9258c4f01de44b404f4ce780ce09cc23882eb00d2320c08b87ad0cba33c417884ed0c9207ec6708cdd185a1f2c3e08d0528ca00ac00d84530ac215bc335924b196a011c09e81b70b8a40ca481cc2d0f961f04139806705d601a4641811708e2021c0018903189e131c69e4ce180ce01a4641806b198a00ac00d830701f642c42da89031387131c22946499a0a09cc03382f10f5a33c423a865d00d601a467a86490a4a512451a8ce113860e4c1e794ae99c3512451a806700d2320c0358cc506f252ba616cd0504e6019c17887ad19e211d432e82eb00d2320c08b806b198a49842128cf50c921494a2494af14691f160f691bd196d09d606e80cb235109ce13980f101e603a4178847708e209d47a78d6d1ca23a1a13ac27301e203a4178847b08e2037406582750a7614fc2718d4f0cb235ea13ac06d05e211dc13980e91af203c413a8d7c8817032c00d80b31a7a0b4c3e287fb04d11016015801b09ca367a13ac0db0196006c1ab82350826102c05884e50ec509ce178847d08ee01ac20282731e0e3e5c89b89b684e70bac01f840500e611c413982750cd6509213ac0dd01b6))) (q (q (ReplayFast.packedGroup 6 0x384ea258fec9b971ca41e98dca9c231c6438d8b949c171b449a54e0383fe0392700c8af119e43ea6fbc061219d37ce1cf8392931f00644c74df186864bba6f4c72f0e2d377e18c83569bb341bc1b94dd5803224624f8c01913e1374608f814e9b9709ec1394dc183fe09126dcc5651b631c341b74da78e3604e44344d9f8e424a6a6ccc5a50b4e2e126c5c0f523ad361e07592649b0703b49064d8181ea484a6bec0f520ad236e07b88da9ae71c9c6b94d6f81ea45a26b6c06326a13596078821e9ac703d499448e583f623926b0c31324a523be07a88ee927f011449f4d5b83ee50024aec23712b93546020934e9a9b13ec9ab4d41863a4d2269fc11b261534f602192769a1b0c3c15c48e989e623a2471c03d11c5342e38c8ff8999717fc6654c8984ae3222324c20b0c9134261058c5091fb4be447e4cb7808632da682c109232d3406194932499ff0f4c8414cfb842245d267ac10526c533be2ff92bc918b03a44624ce78ee24f0a671c04927e933861d293728bd3082c2f44cdb8cee1dea665c1af0be533260d78cc78be21c541df4cc18a220c940724cb9a53221ac7e74cab8b76329612186629947022404685430aa217745134c9f849e0a3a64cd00305c5325e1b08394992b197c331816b2035324643e90fa991f16fc2cc4c8d86360a52645d16b000600449364c8987060a4a643c24f0525320e2189246990313143624c7f8dfa4cc43a14c7d81e61dea63dc715073131e63cc807498ef42b403a4c7185aa46923bdd27f0ef531be2888c65842218a262ec24d27f1316e02b814e9207240c9b78e4298ab18042ba4c53822204343304c4d8e6a1a4a46ec8dd181b1a7c3558aee91bb2bc43518c0c8aef15dc46e4c4b82120d5a45cc5771a2622e468c45778aee3172490c03d124131263e78158988f09241898280988b03fc9344c438aa217c2616c72121361da2615c5a7253d28661f483c3077d24c63409410924303a48e44905a8b20a7c65146498a12520a31fc4bd0d7d115e3998692880b08341f442f1849e0a5a175c2c905f109ce368876b11e620ec45a837d0e1619ea0d2d12b0349076e02a80ae83ab438422d401980d211c417582f1003207540ed847b08ee38c4a0e806903aa006417882eb03b611ec03384771c6204c44988c5b1c71076e03480670262322c2398649191107560348067003209cc17885bb03aa076c0c78c7883b711c406e80cb0a7e11dc034818f1bf107562dd8069003209cc17882eb08e201ac0ea803f08ee11f40ed84c7080a115ca0e8e0d1a7e31a465b8cdb1c25115e3ae85fd28de1384263806b00d2383471a8d3f1be613743358087196e0464717863f1c0510160ed8471080a11c406e80cb0a7e131c078847700d2037406c806b00ba383426f8c691c5e384c04684f308460c1c874879910a2217c25881f10ba618a471941db88e203c423e8477007e01a406e80cb00d600ac00d85391c1a38d4229856f0cd631a47018e130536092489b879b0f4e1fdc46d826923be34fa0eac21503aa16ec00c82eb026211c406e80cb00d2019c015801b03b6310c0df84570a7232242298d410ade079a22bc2eb003201a403381db188606fc10a81d50b7604c423880dd019609d46a0853f191109d630581e683b7019c00c8069185616ec2d1827305e211c4a448c89080a11d464685250e9e31a451a8c810e86233c37888ae83ab09cc2dd818f00d2019c00c82f105d611c406e80cb08ae31e40ea8c890a7209d426384d71886321c02184f3084632dc3d2885109650756033801900d201ac63e827305e20bac2768c8d0a4a03e43358c7b008e09244828c81060e286462181d503b631dc1e681b91241286629282eb037e0b747e08d40920b1d846344457831e1d84034806b007e11dc23e94891c6a38343358e03053637e407891370f321e6c3d3845718d2384a22bd0bd00d201ac7068249060e0a0c22b88db1a7e07546f9808902324d7246dc1bf1c7d1f1614f830721911de63cc80728e1f1fe43d441db8e1e032c034806700ba006c0ea80b3015e31dc26f81db0232321c63c842303d642e2387c06900ce022c0448c7f075e31da294c1cb0161102e2a2856286ef1da47fa907484fb0924a0b415b82624be200cc15b05d609cc178847100ce00ac00d818f08160ddc13e8019012e14a43ae8d990ade372c229946f0c1631146a0463f8f4a108c9ae452985d60bc40ad827308160ddc13e8019012e144c23885b50056006c273845280330bc4175827302b6102c1bb827d09da144c238818f00d6019c00c85291996312c292808d080a18fc6348cc28c7f019c035818f193a07b408b90ed216243441848cc10fde331c10f81b9076a324200cc15b0b760bc4175827302b6102c1bb827d08ea13b40c785a3022e01742da85c1003207b407c852521da241451a90d128ea42c43f78307044a1e3c3a1401988e200ac00d8453098e13b408b806700ba3294a31808d084619ac64d80470492006443284b28a3f42a4141427d831e045c238806b00ce0174015801b0a3e021c021863f1a16333465384f3084607b40df80eb0e1e131c2298561027a50c43df87c90ef209f446d470f8086045c3e2451f8c7e11c40c78067194e314c202851f18d2338a28fc0671a1613cc046806b143233321bbc15b08e200ac00d837704e6137463484df08e2) (ReplayFast.packedGroup 6 0x5942ce4cc785420aac6624c918d9243fa201c3cd05921b042018c91035e17fc66383bd065608449114c9185921b04362850b19225022772c3431185324620182c90d8a025436083cd015a182c22793d9097a0bfc18f826b06ae032c08680390356078a616c60f13ff3244a3d440385921b04362850b012a1b3c1e68a3b291a100c3899491292a528c0d785ff198e524c1de8ee50c1e40ec90a94210d3a27fc2d18c2c93ff284c4e48a350e5227faa51d4950592527636294998d82525e285940893ff1b244ff549585921b14360850b291a100c3898095079a02b422793d9097a0bfc903901f0cd65082616d48d0d9e0f340d785ff198e0ef4307903b242a508434e8c2ca43f0f7c90f5493a91a0f340d785ff198e0ef4a27903aa92318149f34403812a0f3482a83b9034e06bc1ef80e500561314a01840327b152361e680a3069a0bf2a44c7330d29521e16e8920a907033c06683e8a8ef1cd434a546f87a60fbaa36c6050ee216e411b8668a8d71cb43b885cb28cb1adc3a8546387a61e5e3cb8e0aa8bf23c43b5518b8a62462a299c5330a5a03928e4c3cf2391516e0d783ba9c2b1c8470a545987a62c2a677c3c7035e33bc31392b8a533206c423478d8c221e3494c5457a21e14aaa28c2b51fc141be8378788a89b4e642b353bda77a22f2a25c3d3179102a60548274a88f16cc96f54418b824ca2a1fc7050bb150ee2de8756a85f22bc4238e04a84b33fc83cd0791f55507e19f9438a83b0e8c3aa5417a7661bf29fec33f1fce4fe69d983eea7eb09ec33d51cd80da47329e7c51d09994f361949404a787016c1374ff79fee41d29d9c79110954e263558ade9b3f1c646cf5383867e0cec56f538186761bda63fc6ab067631fa9bfc33f11854dce19f9388a6df41fc2055363874a4f329aec343155d4aa6954935b80aa07929a4c73126913cc61ad8f30a6af0e141dc52b9877e4ae41dd5351867e1bda950c18f25410cf619e833123194d3e99d8b3506862ac299dc33f26754d2e19c9438a69316f4994533b86762b82994c3a30ead4c9645788f10edd4c8e2ab8716a6431aac56053138e664f3a988c26316054c3e22b930d86520a3a985c35d20ed4b4e234845686ff0d741bf52bd8632106a831d06320e9401e803933aa55307840f281010165447e0b2911ea53f008401b8452a5371d6c41a836d0e0e4a6a94cc54526fd4a4e365929ea4ff0cec17042738e5209ca93bc35d0e4a0df2935c777280549969328be6a4d30ce41f74d999b322e145ce85a5172936669348d990b562dfa934cb810b522e42932c5ab17ad494e04780950192035c9c04025812200949065245a40e0ee291fc02904b60b2c07252378a4214945be52258a421bd290bc20303c1484e3548b80a4231c649d9520d87760ef404992069f6f024404983bc9d473edc7d886331d453ede317862d1d3d3a867508faf0c623eda903c36706d200e28fdc08d264141de38e9076a3eb14947f351e1867e0fba3acc5c9074a1d628efc6b30ead47268e485d8a3af0d6c1b651c9833e0eea8e2c6b31845470ea1b876aa37b098c1b651bba66643ea8dbc6d10d3e1bd28dacec107a650da8d6d03f04dd46a609c8ca8a32f16ac35493b2a307098c7d5517b915e45ae42383f489a3148404c84d0a2d30f3c80751678072456e1b387169d5b153c7565153843218da899c13125bd3ab62d98eaca1cf1ca41e990e6a2571c6494d51158a3618d22a0c54120e944361b093eaa1731c643c4906d0e424eac85c929aa1d304c40e250cf858a0bfa866c36107ca0ee285cc1310b4615d2859c21927a9429e38e886ea13b0f4c807509b86c21cc438b50938f1e1cfa846c3610781422e1e99204a0b320d482c506fa0da4166383836ca0af08647384ff9820202ba452c8a511993fa610a92a89fbb2ffc3578afa9f9b0f3c8454fcb84ba19b27e4c5c120793f062f6871689771c6c25d4f179e2e3fb27dfc73702ca166a7dec73308d2165a05bc053016d3eae1ae836c999317fc1e38cc8995332a43ad44d38132134a437c86f0eb53ea61e1836107ba0eea7d2d00305c93e6e04c88e110da134a7cac5a71f1b04e473c4f87803226c27bdc05301613d8e1ae8f309ec308648dc4f5f87a646e273cd39b1cf139c61e98e709ebb2384820836f11063d0638685669e7f423439e4f3184ba0db2797c1391b6336c42b34f278e3a4a6a78fd1b711f13c761e98bc09e37415478cc3b9041206d278bc35d28d53c5605582fc9e231ccc38b4ef782d61662779d08d0e853bb607083e89dcf135c3304ee58792249a771c0191405273e00c89ce9dbf1c6438e89a49db3042c0414ed78ee21d8a767c55900713b2e0b28c8e9d831ca41e9876a9d7f1ccc2cb4eb78e661a6a756c72f0b2d3aa680392909d4f09443364ea58e42169c9498e429d3b1a7c7338c91992223ca746c6a90e793a26368869f21393a161038125036939f634e87429cf341d46dcc8cf105a20946dc4e73a8d61d0a738c82f2755395e3598e56838f4b4c0e34e678e4e50fa732c72f0b7a165a72cc3e7072d395e39686929cab41b41b94e5196e20f4c5b24e4d845a0e9420c4e47a92a233a721c54527b538b609c8e2c9c7f00e41b488b98ab61c5a2bbc577117138e60b48e2f8ab604ba716c2191c4d38a609c8e27a756350c1fa4e1b869a0c0270ad09320e9)) (q (ReplayFast.packedGroup 6 0x4cb2378c72f13d5178e20485e319aa183c0368069191e273a2f1ccd512aa0064378860f00da01a464785e28de3255400c8cd50c1e1c4403680690de20864647871e923301b40348c8f13611bc63788cd68e3f4b3c48c46f18e3e255483a88d9109e0fd446b88ad0c7a1bc47934cd799aa263c307806d00d2323a66ac71f20ea23347f984090e66335473389e699ab1cdc06c840912aa1c7c83a88d7115a23347f980190e260374036806922a633fc4d88913191e33bc3144caf835e28d61e383ba943b12bc35f49f780d601a46f949f382724eaa2b7d0ef00e91026204856f13df1cbc2228ee28adf10242b784108bc718444f9456f8032111439b89b10e22112c2f190b90ade15cc47e45e38d9227ba208c445131d1026397895501ba03644fb932d0c1e18a420489a5132a169c38f871300d2019c013801b0821102606e80d913ee4cb4314860f0e661c7c389895500d2019c013801b0bc6102450e85a70823150470a8215079e06540a783c328b51026204932d0c1e1c7c389806900ce009c00d81950262053c1e584110b4e37b483a4411929e1a9ca5783cf28b51026996806900ce009c00d8235029e066420482150c1e1c7c2088541129e1a9c4ff86cf1dfe1d8a2a0c5a70a81178e06e80d913ee4cb43148a35265a1c4c0348067032a06641fe840908220eec2f18762946b1cbc39b89c906ba1ccc51c932d0c1e0fac38f80270036053c0db823512c209ec6578a3507021e5447c8e66995f28e406e80db00d6019c37086d119a928d600c8a3901ba036c0358a350dc21b447404a3581e207b410e87ef0f3a434403a800521d927de39789f7146316fc77149f793ee16fc4c749f78e6e00644fb85bf136127de39989f7003216fc4fe49f786ba27dc2df89f093ef255439980dd01b61b8438f85a320ea23347f988cf105a00641f580cb00da01a4033836f027216fc48c853f0da23a24733823503fa184c68a8caf0c95278e998873e92fb3b04a59906092ab2554518801913ee25f435a8cd692fb512451a86ab13c61b3c3898d0b19d20f3c4be8e17878a4a7266bd421146130d6036806b295528c666b89e393c628c451a801913ee1dcc61a4a31aa92385c5184eff8bc21afa70bc6d119d24a944be4ce98d560cec36591ba93c755244f183430196036c1ab8a310d463d9477f8279289228d435d872308e24e8c46a88cd0f223fcc036806900ce399c3688e0b1ece385c67486fb03f213e4a5a4eff9462278c1a180cb01b60d5c03586d11dfd3d96036806b1eea3d9433b8efcaa9301b40358eb6aa8f1a3ca634e4d8ee6393246dc04311b535be2768d6eaa8b1cbca9c47598ee61d62175c3c505d524fe076893e92bb1dc44ae4d3d81d634f2a81c5f92a0554d63988771074654d2a3ac06328e9133e3ba84cea4e707bc9395249820a49228eec30d23b9527e030949eaa87200c3cf8073000e0a0a936cd6f08ee411c0aa8015000a49b2aa0c08928e154fe234953d8b7e12b2a9dc34d06960392a9cc5b90ea154de1a1900eaa6b173c3aa553380b2114aa98c5bb0cc154be08790f4aa5b171462a52b3a5661cfaa95c31f268932962e28ca49c37184484140a38146386aa94d4d306a5549e04880950be954960b495238b3a53ac2cd5521a99a535a7dfc1651f7e547e38a92ea804b0f1c048809301a603549118024aa1b481c01c81410356156ca86551d81fe02caa8dc18d03cd529e2ff94a6aa331cdc2ce55178fae1e6aa8ac68d0e2d49be1e5823d24dd159e2a28566a94f529c2fa926704160392a89c7350d31538639a8feb29c15446135866caa1f00e40d5920caa1b057c097550b86c2425aa84d4552125541e39b91b2aa0b27c400c85a713ed540e30d92ba91731ccc45c55018122024c1df5311a6222e62a7fc75f03cd3ce679c8f5105ae35ea755c0951d5553f6314864929f708441dd54f9a99a53de2ab93e8a9eb20542f954d386320c7c36053c38cda016ca69528984a64f0a75ac03325113aae21580389c6f2bec13d8c1c9bff18bc3b3862d1d69345671b86311bfd32be86890470fde345475a8eab1ade32ba68ac631043a03c468a54f388661312417c82f06d953c636786c09c231c7470854efa89e4cb2a76c165212e4bac1938290a9d7143423752e58e524b92a74c4c30d7d06a60d485f0a9cf00647668942a9cb2bc457f85a5160d538e39a94e1a99a1c5aa6fc03f00e9537608b94b783da42c2766d4b7196a3b3475e54db84c60ab2094c39902521c5aa6cc475090633b2a6bc737117153565a085a71679534e36291230cd953462058b58a99b0d8ca6651c180aa4702a67cb4516be16945ab45878b0e53162bd8716a96f5314a5b54cd86ca00e2a65c5030a71532600c8942a98f0ca41484ff78e423fda1bbc72106ed23fe03188fea98b0a9414c8cc4a98733dc7a9829f1e1953069eb94bf8e6e156c1b28716a97b058c10950978e6e425a9ddc0ad277549960b2839297eb1cdc38a839497b32f645ee8beb0b4a2fd25ecd2650b52169c5ec54bb846e1982a5ccf7d1ea20fb474a54b79dea3b3466e54b581ea322e0328c8aa96720ec47954b18c0a3b5aa56c12102461c5aa55c6b30e5a1a62a54ccc71dea0a8c66e54a78bfe17ba83cd0791d81529613d9060a9470d0ca1c54958a3a5232a49c8350d921d6a960c51d2581523636492eea7b3) (ReplayFast.packedGroup 6 0x34aab1cc0fb062a0a7cb02c47719b5495633992552c0958de68e96358b2234da92ac003001e49528aed15d1a3958ceb138d2aac630a94691562fa1c21182b16cd2b2c5705e40be8c4108f634d2b13d6272c4958a63768d3aac4f07ac0f881ef1a3e34dc696858b0b260ecc38b562582ea3482b11c1791a55588617a91c0ac3f19fc38b561d891624c2741d2691a8646f271ec6311d05367671e8d9cac37160c2bc8716ac3316242c79094ac2f1a3ca1d4dfd9bf218b46fe561581e20872737c3c51cdd584e5f58a8502722deab08d4cd25d506a62ff81a8ac1f1ea48688652ac1b008c237560b83da05629bec0e926f95826028814eac0f01640a75605862a0a8c8b6560183e6472aaf9d36d26d20bfaa7ac4fd11d5530e858949f1d77005422d4cb5996a3b74786829b19ed32d675d82a3053a32d275dcebd05523312737d05504120ee26e4c22f0cc136fe1178662997f52a4a614c9b9cde0a8c64d4c9d85520a7464e4cb38c5253d40724c739b9232cc639829f1b7d32ceaf982a118c132c665f96011d7632c465f96011d7632cab01c72f0b661d42b00ccbf054e0aa414e8cc299630a8465855ff8d9a0b92afec1092bf7013c04144dd89ba1784ab34f4182723d0483b55f98a9e3c42afbc095012602441de83c10ec21c542fa4da3827241da481c9031b4557d639088eca86b50d467f54f581ae034c04a809129e957ce15182ab1b6957c6047802d003a02440a7818103c554061e19500a66b1b2c99a55ef8132135275dc2a305560aa475d517b843245eaaf6c7a92bd7438468a52538882494aaf4c09301220d8482a55e784ba21ba9dbc0d701aa025404993b6abcb06ec10f55e38cde118aaf0c42309e6118aaefc09301220f141de4e479c8e43eaaeec9a3248e139a162c3c505da0c741df820901c906ce1e281b3058a49120d9c03903664832aedc03505920da495286c520aa142c0d984c4abb30b241e295d785d60bfc08180b0abab0d7c099836eaba71c6434f88c2aba30cac36055cf8a16478aae6c1391485572e1fe8cfaab93045c0ab53858e4a4e147d555c781e201d2ae2c853110d570e0d78fa8ab8345f468a55bf847a198aadec2c9147556ee3078596ab730924adbc307050556d68be8078a043408468a55b389c64a12ad8c13917194a0e0778d1509924a0aad7c7a7013956b60fc864aab57040c0f355a98e6a0e729fac72b27e9536e7868e1f06f23dfa87ed0fd29b5569eaa4869aab4b0b1482a55a3864e0e14a02552b8a3a1bf2a7dd52100713bf6288952a999712fc6654ed58a22142435f4ec7841653ea669c55729e532fe7638cd3197d3b1e763829f05363b52763cec7054a3bf2ad0c1f303d607dc6fe559f86862ab2acec05f01e60c148c65135aab60a9489a559b8a9e1cdc9ec55998c2251eaacbc1bf008603ac04d86cd196d56562fc860503695476024951ca5a3153c968559380b24be2ac8c3a32b1f05940cc4fc19f820efaac5c725274555f616483bd077204ac68486c49c7b562c71e957cab1b0b7400b80090ffe1fdc13450678da21c9c833552f81260c94a97558b837e55f2ac4cf770cea3c02142c3130509336e27d8cdaab0f03a403b558583de03e43dd543f8c223fcc839943f0ed150d6a1a93d4ab071c6c45755818ee2170c3a8557f8d321b826d5c0230105368e69a8da3037636aaabecd4f0372351271ec1bd1c79278e4f186fcaaf71b2c977470f808a0b74387893eaab70104aad5579855601eaabbc04100e955d614f9542aae70a54148838b212955c63ba93ecaadf00f404d556d8236068a166c6df059a1b02ab5c3cb03c555a628485eb2811559e2849408aacb11ec23e8deaaac709543418290aac3174c0da555f8eea18049f65135a26a0d22aaec3092169556e1528072aab31fc41125557807a01d22b7c56f0449555606680e10a754e9630093a4857734a469182bb1a4d45de0f6917702a5554e80b8668aaa306ec022809caa9f3c0c1bc8f76aa9b0f34a5852038ee219a2751c0f924053a867518ea0aa971acc336554984aa0c8414755458212442aa5ad28f08ba52be0088017209950de7058343286d52ae18f9155203d486e239921aa93713f42788634a50f12fc94346d58daa184c3b4543b86520a52967c9f314b54b2e0b2819aa53b1dc4aa251bb8e5e50ea8a9c5090989452e38a87130b3544e630c81a30fae227285cc22d07c6105283ec8b311e941c626185eea067156c2ce4f7d873e08d420a4f758e3238027b3c05b1d553d963b885cb0ea131f61838c7c8a2f1ca4838908283bb077428b4f2780be452a744c68924753a0601f8119037203c40d1951700e937ce0fd864a9bdb024c19080e49a2b13cc211845a99df04640f581a299af18bc0f88d6499ab04946844c438a4241f2518c5fb1885275e07980768e3f1e7c03a45e38d9244e2208d2cb11e110263978409082240cc2f185a30e6e01a403383a7033510464aa85e30e3e169c204841120f6275a208c9550bc61c7c2d385a30e6e4cb43078cd5146210444ca4cd5a0f626ea518c3d3284a52bc4f7c25d273d1c7e204871312aa037406c89ef0e3e526a4f7c9a508121bc451889290e6e272473889ef02722882518c4090e26037406c871f8e3e18a439b8cee8bc710242f186f12892036c06c871f0afe1cdc4e483e907a60e9c7be471f9462))))) (q (q (q (ReplayFast.packedGroup 6 0x34740ac87d3208e21743cf845f08c2002427680791a66405c62051db9a460aa415291499a725484694513d8fa62174230500d89f613f4697857d1a6d37de253914891d71b3c1ba80cd01be0a3caa48295049e349c691808b062223ac89e900d188123ae1ba95491a4e0c4404580df051e093c6918021052a1b3c0f480cd11d6020cb2f84711a5e13eca6180f91a6612ac22b48eb9882084c4758d3909f61a24697456b842634e462080f11a5a07a407080cd01be017c6fb8375193e0a3caa482951a56348c010803704ae349c34486870d060a9438b8d2f1a7634a427d96790f3a55dc238847b08ee34d4699856b247a5204229840f200214fa6fbc2131a7231040788d2d01be430469182a51a52548469d831723b634bc344829126da349cb0c808b1a6e13f46fb5521819a037c341922f06ae4db4b3151db83d20c5c27d949f1bee022c86bc0111a4e118c337936ca183084c3358d38842731040788d2d01be036406982131a76435c8ed82a91a4634ac1278c9f26d25ae41c5838306ea19bc697871708fa548469b820b1a3e43043e9904710ba1e7c98480750abe0024464845d1a6613cc98e51dba1ae31040788d2d01be5b041ba909f1a460104147954900e6091c6938799061e476ab60cc4101e207a4b608d23008244c403956c1842634ec62080f11a5a5ae4697847d2a4201ec69b879904165af63e49275a182347a86bc2131a7631040788d2d03d2037c69482ab05aa0dd486b841d24e90b5662082ab1a5a0fb418480f1193e348c020913505aa349c7ff8fe51a5e19bc35e92811a61084e62080f10426347c10596bcad7f55240458d26ad7b34b4b5dc7671a6d5ae606f868f26c9548607881e9019a037c23e84f919160c241878d291a4e1ed6174835284275aec0f48c410112084c697867109f611f43c087b50552093c6914213842a05440cf82132c325aec06f8c410f6a13dc69896b9085e037c06c9379193e016ca908eaa8f6b046c04481e901be1ed2b5dc0df188202ec18883170616349c6968d2904aa08341048d1d1a3e5ad4b5ccd2300820aa48c496b786ea0a3ab5ac3e7213d1de6826885f000e1de2b59c06d26f2039418e96a0ab6b19c423e95b508c153d607a8f26a27b080c1088d2129ea34da806c021010640342468d2ea01b008404184712caa348412a8d271a760c44045866f08aa13ec23096b31a3a05e422b868709564254699900d01f234dc0f8913cad675954690832702a207b4a4f80f701f234a469984a9247a0fec0cb5691862234ec1828d291ac65a42b32d6650cde50eab32c0bb2d6634a484f96651a455ace18296aaac93592469356b1a3365522b57c309062e34a469d81110a0a4592b56c66f22995aaeaa48d26ad53142469b519b82120c6c8cd8d2aad4f0c6c9b482952cea348ab52c10d2329404e35e8d269b57124c6d59012ad471ba469956a18dd634a2b4fc4931a655a763798d32ad3711c48e9569983f201841bc920121c643ac4008013050d4806006800f240144f6337847108d234bc032913c87370e6c1434d638d0634e406880cd019e03246b18c41021659f4b1ad6591a65358e3478d2f0d0634e4073804108fa0aa403b879921e2358c9798d289ac704446998d6309da13c4697868f1a75358e0888d33008219bcb1a8d631a5d58d60868d2101ce017c045868f1a760c44475885f1a3a07c4b1a569784960c3414d8282ad2b044469984ed09de58d46975691821231040868d21022234cc07380cf2d223494b4a9693052144c68569130ad2b039c0848c41022234cc0868d212d22349406796971a5e5a541485697821a34840848c41022234cc073926cad2b039c0848c41022234cc0868d212d22349412b803703da017c068846f2c3611c469a95770c661e643cf879d0f921fc4b3c81591bb634b41ba83eb29055a4e27684ef1a5e586469b5691811607b4186829b19b223aca50837509de13c46958d2d1a6e34ecb47c3fb19f54b2618292c8acdb07ec0f88d1d1a4205ccb368c40ad1b0c9c019812b0e2e535c3998296ad17214cb238fff1fca34bc337868308c211f469c56899a56431c6915687821634cc0848d29093259c2b42c57d1a695a0e00a801721da1f3c141485b90b2216c82390a921da5a060098282acff126434492a708dd59f6033810901c959ee0f7830910bd59e6045830f21c559de0ba8d2aa2e70c1c1868d2922e6349a855d0ab00f559d614d96739a560e246925309a3664c22b38c6f31a7142be8578224aac70c0c18283070616349c69295631a7559be239963cacdb594c69480fb054a010403b879910a659ac69d850b1a2a34c2b35c6ed1a5159a616a8d26accf041c9958c412ca60a940209656accb0aa4020928085f7095412782fb2cc70f2417f554587f634aa17dc255049e551417d565f849e348cb2f80212cc31234041565f84ae586c12a825d01a2041c08581091a520bec24682551a4e0b5469a8d331a4218cc01b846f2c321a243308d39054e2ac2b2ec6ed1a65596e2068d2aacb31bcc694565781ea01dab2ac18b1a55594e23b84731882063469a5651871234aab27c4fb08c1593603c82a305523494b25cc9f1a455926aa49647870a34aab22c48d2bf522ee04588baac87349c1da8d1eac831bac69c563f85420a6414f8d391a46310437690d51a6558f669a963b8322) (q (ReplayFast.packedGroup 6 0x348c12484ab01be311c14382990cde34ac6949481247a393435d4d6182ce31040388d2500c607a48c690472c4634740b38c412caa34840388d250db24c5c10494751a591b660f490ec82cf1b646968203041a08246908d1d262e059c153d04702a9059e0b38d390db234b41088d370412080c69080f1093a0a9c69790251a3e02240388d2500c607a43cf91371a4635848c6502589fa13d469d936b1a6135860388d2501be0c341838d60854f1b6469682091a3e02241018d2101e2084469b820d1a3a4c5c0388d2503d2037c27c842511fe51c48238d29061a1e7c6939137054e348a36cc1671a7201c469281e901c2033406f83130db23474103820f0402347c69b8d21011203c48128d29228a52d43f590c0a96b01c4692806303d24d5442f8d3109fa13e469d8d2f09224dae2178930a28b0fac91e50258db234741008d2101e2083c69b81671a7201c469281e901c2033414f83ed204a4306112862b0c5e14fc2538d34a04b1b6468e82011a4203c41038d1f0112083c69b80711a4a0c4c03181e90fda1fac86e885f26d6430469d46d980e234941bc81e902b201c4692837903d2038406f87d1208e42a48a2829b053e348c6948d2b24b640941748d211a4e03c4045824d18ba1b643379401a03e34ea8a2c0711a4a0de40f480df2942311c85280f31a4635866938d29054f0ba492d416780e23494151914501e2348410081ff0406347468f8d2d06f2059c6b087d1208e001c854879f054e19bc1425145a28a01c469282a303d25004697867508fa52d4b28c3131a5a3414a90d0ad00f55006b288d31011a01c469282a32a4234dc8a280d901a659d469a940100e600ec21490190e6615e4b5ad2070e2d500604680711a4a07a43cc879d0faa35b4696820d0412347468f9317280159d60388d250546548469b848500f61e643ce87c91ada34146965651890e594293ac0711a4a018c0f490c90112347c103820924e9597e151831524a9594607080cd2c9145160388d250546038406680bd2a4234dc27a8d31228a11c4b24c4d70a7545169b58d3b017a4514aa3c79900f554860388d2503d2083c1088d1d294234b29b5c0bd018a01c469281e909fa34dc107821124eb4574696514986f234b28a2c7c921e202f40388d2503d2451469690c11a6e083ca508d1ca28b080c10682091a42347498b8154a18303140388d2509ea34c435e82f71a4d408e07b80f31a1b3484b2a8c409a0b07a4106820921823472475c0f32ab50a9e039807901ea11f469990191a5d059e10081ff02cd084e106820902cf49d468e4071842601c46209651054d01c60b3821304023484078820d1a5a01c406680df00e61e643d090f1105223ac1479549048e093c6938d2318e234348a28d2891d7594410941678426037c06c80d30082348c1278291051e1cd41c781672611084e0388d1d204634ec682821311d645228edd6471a59084e68e807103d2037c620914901e2084c69a8159208e1e7c03d8073090a11ec0208d391a5e503c691502380e254848118d05ac763412811d0231a3a08541098194a29334841018d2d040a34dc03890232a421d9c69d50239a42080c0ff825704aa0f02109cc4100e203c48118d3b2a42093c12a8d231a4e010403987990f421f2441491db1a5a084c6389148a3b707a4b2450c1a62e43b2811cc4101e201c40f4900d11d6408c0018005008243ac691830b21825ad4694502380e223ac07881e9204601cc006936aa047017c03881e901e223ac8c490c91a3e0c5c1048d2c9a0b0a9cb2a8071032e0e0c1c58d052cbe10c4a90967f1a7634e48cd96a09a0b59540cb8599054e0e2c1c1838500e2341412a936d2a42476c34942a781be0a3caa48257054e0844682c20b07810a9e06f828f019a0084b2f8163191e020a038c2a71a3a588c03842a7854e408c03842a781be0a3c01b8021052a03340388083054e59fc34784931a725a8c69d42a781be0a3c01080cd00e2020c23896551a425524693808b049e348c14a866f03d234bcaa386831a720a9c6958d291a0a34cc07c84ed08c2530c42c830f208e34b4b24d0ed04124c5a682c0df051e5524127923d1a0a101c17f55479a5e037c1478021019a01c404195491a4e022c14a81e91a7613ec188845708e2595469084ab1a6603e4a615023a046476e0669028a04734e48cd86879a52405cb4e456b89f634ea038c1e901be3104038936505224db414a8d2323b6349c1ba82a52cea34ec04583111a5234746959547070a48f42b58d331a425a4c07a81ff262e43aa038d0231a72310402f81e9019a037c34186890d0e34ec69784fb00e234741068207040234b468f8d21062e022407887b321ba59241479549048e349c68682d306765ae61a98d28ac930364069828b2cea0e3c0b393091a4501c68118d390d0634ec3448d2f09f631040388c41019a037c147824f1a460a9469483572a8f310469582a51a5210341fd856b1a4101c66978d3b0cde07a41ba81590fa62174230846300e2004400a90eb062e0c44b248d2ca047310406680df05520aac6918d2b1a52327c1c483851a3a084c8118d20aa43037c14886832a8e34bca9080df051e058468e8d3906ea0a4433781e902b21f4c823885d0f3e58ec620847d00f2002422f552181be0a443418d392a8e34bc14783750cde07a469a847902c2) (ReplayFast.packedGroup 6 0x59bc4eb8d24aceb311c01a952108de19bc2ad815f1a3a12d408a81fb09de43ac04492011a3e34940958690aa4311c40ab90470f3e123462095211a4a437c694966fa04655e4744ce891a7134062788d011a75437e019807121be0c6cb375521891a31040ab90470f3e1f448548471096a275ca908d29017a437aa90c471096a59d41519520aceb59d403b49d7853e275cb3ac0070501055e0af8d1d022a055a86fc15f1a3a018425a8115006a59d418f831b063a0c6469d8d251a5a349c0fc808b21be438c6238d332d5a124469c86732d4d5ab6237866f2d4f4fdc3e7c7cf18b959d60af8d1d096a045401a8027005a01c407288d32cfa039c0868d33188234840f6815321d6411c04480030f3e347c03a812b025a11c424186851a7159bea3a8d3b0d1e0a42b28c4851a69493e9278d2aac4b0a8c03d555580e20a841518d292cfa3102a5ac027005a01c40738c4701ca141469946918d221c5a707c0330521340601994bf1a0112d6a5f84b5060600cc1474d5b88ee59bc62047dd91ca347225acd25061a349c1898d2d076a00d40168027003e481c01984b51a6e156c71f8593025d12d6692830d1a4e0c5469d86bd1a620c4c69683b51a3e0c1c694802d096a009c6a08d2122e634cc06280c1022a18c42ea8d5b1c1e1f7225acd25062a34ec2858d310a1e34bc21185111a6e0c3469383131a5a031408a83b51a3e17546ad87dd10ca12d28b9c3151a7601c42829172a803268ca5a8d29280254862458d38a803141c3749400a96b141c91d9670a9030954360547589e213ec27b8d331a5e34c404a88d2a8e307e43ce8061188e59e4693879910a6003400a885f06260c246928d292d6231049b6866f0d1e2324697513183f24dac898945f988e01d423b84811a5e586c69a536b83f2018462380030012001402081531a461f4c868936910ba19bc4648d2f0d1e34ec93ac4f1062e438a930c0631a4e022c3cc885f1a5648a669681f91a3a07bcb1249d7853e275a8b6c52b098e45142cf51498a1e01c418f93792cf945162e98618a1eb1d9c69650c1863e43d242bc2990542348c86a8d388f771eec0fe81f11a5a3484aa292288f7711dc62384fb00ca0c44045918d10be1eec823879910ba430442b86771a4a4da46468d2306ea010403b96a71a3a3aec712485781160c4427d8065188e215a860c065188e1eec42e96ac9ac30c4415c4a2b8cde28ac692831b06ae0d4c682c3c92be528ae3378677145634ea63bcd29189334e436cc6eb1a7512aea4f845a82cf10a4a7581671a4a1a3c3448d3b1a721ba4142d0171a65059e28685911a3a1624a75866f202e34cc1428c4702ce34e434086851a760c54aa096991a3e0ecc6964167850a405c699850d2caa3484038937902ce12ac18183072cfa34a2255d4eb0cde164468e81ed042634b462388bb2a82590a142d0171a66595469085911a3a07b42c494eb0cde019c27884eb1a7634c44989259012a34e40b382131a5a40ec03e920684270de4624828482cf0a741508d23235e34a205fd0a918b901c60388c41017e11c406695fa80e302fc23881671a66311c36c8d2f00e234940708481090634d469c923b0afa19bc34085851a6e34ec68e8e4d062a5a64aa08d2d0412347a05fc1671a6602fc2778d370db234bcb4280711a4a059c69980bf09de34dc1088d2d041e34741bc82051a42082c98b8c470c6643048bb40bf82ce34cc62380711a4a07a41098d051a4202fc6b08d2d041a08241088d1d262e34dc31884ab1a6a42c487683150fa621e4446852b0b5e16b436495830e42517a255cc77095535860b38d33188e084c05f8d051a4201c4692806303d20c4c8c687f11ac234741078d370c620894860c0cd01be0fac1f683571a5135860388d2502ce34cc62383132d3102fe0b38d33188e01c46928089017e347c10382091a3a5a646964c7782ce34cc62380711a4a35840448003001a347c10382091a3a34b463b92609ac3059c6998c47042601c469281e91ac234e4151965122d9358636c8d2f01c2358469d90258d0248ea6b0c1671a66311c10980711a4a07a418a916d053634363358d229a0b059c6998c4700e234940f4820103fe080c68e8d1f262e34b4044831322b1311e07a80f91a19084e33786d91a5e084c620848d0db234bc07091d2842719bc36c8d2f01c2084c62391d2842701c4692831304fe09e469695210425311e33786d91a5e01c469280e1188e34d491d8d39054659d40019274988f1b642448d2e91cf022c0468d2710831af469846d98db2058c68e46d982ce34cc4208d2109da03e49368c410db258f2420c1671a6613b403888411a491b660b38d3309da01c469286d91a422106b2a81ff0406310468f8d2d01ea239a36cc1671a6611cc27680711a4a018c0f480f90c661b643e990d110ba21e4446845b08c2353429585af00221b2487183072ba51b660388d252c1634148a444abac7631020b3c4ab02ce127c62044ab82ce310406691930cda059c62096551a4201c469284ab1a520c1c07b86d8895712ac07080cd01be0d4c91e853f2322555236cc167188212ac0388d25108234dc7268d610112003468f82070412347469686d906f2311a420c841041e3472420c20b1a3e084469680711a4a0de44208c478f9e311a726c4f9204a34ba623cd2d00e234940b38c4121aa))) (q (ReplayFast.packedGroup 6 0x52da24bc3911a6e02fc3e78e2f1a3e001c697815f1a3a12d408a8027005a01c424b8d29233234cc3e88d2103da49b4620967d0a1234c404690b08fa302fc1c88d37092e34a40af8d1d025a34943e784b5000e34bc33b9110892f001c697812d1a4a19dc1c88d37017e1f3c0af8d1d096a009c016963f22c607b4690965522823104b1c8d32817f04b469280071a5e057c68e84b511d202fc4b48d3b0cee5a64696831d064634a4693963f0dda38ac699880710ba4d6498e40bf81c604b469283911a6e001c697815f1a3a045405c8c47204634cc6948497063e0c640a98d3b1a4e1f4433b80be92d304b4692815f1a3a12d408a832b064a34b469381f906f24602474c12d1a4a0e4469b8e2f1a3e057c68e84b5022a17ac698808d11d225a469d832b1a5a07e48ac49699c5e347c1c88d370bd634c42e9812d1a4a001c697867726c123a607183911a6e057c68e81150172311c8118d331a52125c0a987cb10c223a2096c12d0642349c04584b5063634a4811815f1a3a0c9c69681f9239523a67178d1f000e34bc2e985eb11d234c2096c3911a6e38bc68f812d0256057c68e84b5022a00cc3e789691a765454473829706ea43ac0fc968d1a5925a64b480071a5e057c68e81150066389462084771c1e19bc2308859208e0a3c1ba93f723b53896019828f233659aa4b4c3911a6e1f3c0af8d1d004e00b469991411a4207b41c88d371c5e347c0af8d1d096a0454858808d1a6223962f590108f9f009c016807101ce311c07285031a650e4601987cf1a4a25a419396b70f9e34944b4832702be34740fd80071a5e38bc68f812d025612d408a80331c4a1f4c42e88e521d60044231866f052e0e4438b48e5806623924b4c7cf1a4a00cc4b490d7204634a418d88e591ca19bc14850d79a5a435c0038d2f022a057c68e89691c4a1f4c42e90d10f9e34940fd8e2f1a3e04ac03084b5006643acb3c80111a4e118c190866f25d60a5a86bc0071a5e04540af8d1d12d238943e9885d21a21f3c69281fb00c212d490090eb2cf2435a900ce2f1a3e04b48118d29063655cc33788e492d31f3c692837502be001c3078e2f1a3e04b4019896905251f3e0af8d1d0f9e0de4a908d2c8f9f52bc69480071a5e52d469d86770f9e057c68e81fb096a0454472920121d55486a578d29000e34bca5a8d3b0cee1f3c03883752a4234aa3e7c15f1a3a045418c831d1a4e34b41bc87cf1c4958ee9278d2ca2235a646968d2b07f64442a5ad4af1a52057c68e81fb096a045418f94b52c7552be0af8d1d03f612d408a9023295e34ecb1dc8e7216152be811815f1a3a07ec0038d2f096a4a3e33b963f22c5472e08a90b0a2c74a3ca5784629c5f00b4013815f033e00d400f92071c5d31de8a78d3091cb001c697815f1a3a0454013802d00e2039c62380e51a66140c27f8d3711ca34c238fd647051d059e211846282af1404699400782ce31040ab866f000e057c68e84b5006a009c0168c771a4a0de4696871f017207ec0f681f31a6e348468f850d025604b41da8d411a4e34a4126829f050642f43cc807b08e21a142be96511a711c7e0af8d1d000e31dc6928d2b06f234b40b38c410e3e055c3378375096a01c48b191cb1a5254861fd83e8a397057c68e81671882055c33784b5022a408c14f91cb2a85458e18e83231a52349c811829f117531de0ab800706ea00cc3478689220631da0b3c15708d2057c01a801f02ce020c068904b0ab658ec2cd471fa2c61c7c696516382ae001c1ba815f1a3a0de4692868f1a035524360471f8e3e31042748027005a01c468080e5263e5742680d6870216059c69984ef1a6d1c7e38f84e902ae001c1ba815f1a3a00b401980711a02033c8b18d3905560a8c69491651a49458e34486811a4a34ec1bc829f09e234b4694924f1a653406038828f1a4a0a8c14f8d391a521a04a3a8d3a8e3f1c7c05e80c302ae19bc0af8d1d096a045403d90ed208e550c692868f0d1234ec69c900d2ca11c7e061815f1a3a04548b1449782be3474013802d00e21c7a0abc03502ae11bc24b84871a651c7e90e81111a5a45941bc8d24892f055c0af8d1d004e00b424b8d370e3e07b40fc8d211a5a350469489d78dda485469d471f806a055c0af89d71882311c23784711a3a0454876871f208e13c43cf8d3b1a0201ec69282a321bf587469c49d7806a055c246846e892f311c289803502ae11bc2ad815f1a3a12d408a860f03f613bc38f8c412caa126424b8d211a7234d42cd8661216218bc39784b70d3e28da38fc03502ae11bc238815f1a3a12d408a90ed2162411c001871e8d230ed4693415782be347425a811509d2143428385011a6e34c469981fb011a311c858400782be347425a8115000e13a428685070a0234dc6988d3303f6023462390ea800f007ca9080071a66055c76c8c4082af275c69480352a42156c237815f1a3a04540ab857d1a6e07ec0a99047204619bc0af8d1d096a55d469286910d1e04ac69d8d1f09fa55020abc9d71a52408c01a952108de19bc25a8d3502ae411c3cf95751a4a1a2469c84852af1275e0038d33004e00b40388111218245bc3604007806a5484237866f096a311cb3a8d370afa34d40b38c4113ae055c2408d290fa2411c86f90a90f3e349403a8007050d275eb3a8d370afa34d425a81570fa2411c85484810f3e) (q (ReplayFast.packedGroup 6 0x45268a08d391b5704240859634904f450469c90d71a764524694882702165a72638c04d2245209e86b8d3b229234a428791411a724de4b2a8d2100ce01c4072830306520c941958d251a4e34b4150824d1b5619bc1418801104e31c469186f32d3e464a6d5d0d71a76452469491411a7236acb4e517d81064a9cb064dab821636aa86bd0d7050945de6948d230f6b0c643da51638616438a8aec35305a635828acd6a91a61435e86b9141a2b234ec8a08d2f093210a44985141a4c634a4ab196231a3a450469996551a42311cb1e90bb89da07b423990bb0022530a8acd2631a524504b2e50bb88e642ea8a0c04f206144d6285831f2cf942ee0f684aa9ab734bc692830700ca311c27486ed1a76142c2888d311a6e02342118d5b217607c469096551882345442e87a300f544c60f88d20a2230cb469d850b1a62144469b8d5b084602340328c4709d2093c12a8d231a4e0c14b3690baa18343042878d3b18b2435e3748d38a183393403893ee82b301c42868159063639349f741598afa34d4240850d1a521644b0c8d1d2cde1e643e4829305220dd4193815903f234b2812c07122ca39367268c8ca02b497469b4e4d822234cc1c2cd2b06ea0e241c283831a3a44c469642f1819e4d9469187a110521e648788e4d1a5a405468e838902ea0bc40f78d20a02b1e648788e4d1a5a033c9b28d230f4220a43e481f918d60bc607380cf05e20a5c7f296931a4e4cac6388d209c9b033c9b28d23070a0a5c7f282472592349a717c04101ce571c03b8d21054a04346944e0f853e408c8e34df788521bcc69c86ed2c3a34ea6f6cd390d0234ea634cd1d03f2457242bc47b1a5e140491d484189fe1afa24bc0410616408c66d80771a4a1e6403590f100e20c2c9798cdb1a4e37b469242d985b2042c6208c691a5234e428284971a4a0a7c1839023108219bc3358d2304920a0c85e87992ab5210616c850522fd125e06786830dc10b662828d3900e237dc6348d29060e34e442b8d2b10823484811850505b234d4253874f0a7e1aec322866f0d0234dc697849703e2458a16ccd3918d234a442b90171882210469090230a0a144c2d18e0f00f61e8441482d91c5e01a40ca4e2f8a0a01c4712d37901c90b663678c3106560c946968d27234a0b649c748578a0a01c46428d25053e215c62048418a0a01c4b2a810f1882210414f8df79a4a3216194868327dd21066fb8d35021e408c28288411c4a349c3cc90f123ba34941948c849bef043c2828df69c4b5954620850500f6383e23d90251a5d2106b2a8c4100e254bc03680191a5e01ec8be8d1510813216038806b0d0637b49b28d2725e6348a63ec4292c3931a669c850502220c7c24e88e71a56319c91e48e78a76180c29f485b81e259dc69040bd9a3a4de48118d29188e34cc038806f12d2234c697847d017a02e405d88e71a6e461c281806b1a4a555433a968310b61172473cd1d26f2408c6948c471a6601c4037896911a634bc23e80bd017231a4473846100d619d46924c6988fa216442e90470f4605642128375000a59324b4cc4101e23484b3b8d1d204634a418d8d25063a34b4151831f1a7619cc05c821291cf01c40738c471a664de48118d29218234ec46980e51a5e13fc47384231a610bc602f8fe505e2349c691808b061e0104864471f86361c7a0b3c6cf064e059c69389691a5e316634494810521059e27b936d10a619bc34481671a5d25a627b842310a6578c19390f10522091c15f48e990a63452473c47d25551f460f893548f9f124469c937900e2234cb5044d98c5e12d61f68224892f13e469784911c990b5605f8d3709f234bc27a8d3105aa123c98242d582a20652096c111218102fe6908c41017e04b4694963b00da34bc2798d31017a03140358d251a56032c274837919b2348c6428c69203a136429e40bfa6f201c405f831f230d04b605e80c3000e01ac0368d251a5e232c62c829f09e600641ba8d2d1a6201ec67d879f07d604b43f893171a3e089431584b4817f34846208d29017e02f406184e9092e34943e78d2d07da0b541ba87d10c5619148bb82250dc200143f7868f0d061e7469795652b8d1f4627480710c5253dc1c18d2a85ab34b41f68c41017e02f406282d5193e34e46918683226a3f94b3447cf9a42310424b8d25017e1f3c3e886491a6213cc697868f2c320a423e8d317096a347a3e7c15109d201c43228533242a1a3c3468d2f09e634c4669859c892f02f406180c5119631641ba8d2d19f60fac24b93171a3e12d43158225242a1fc43379574896b030c63785d3034a055224bc007076604b469884f31a5e0e462c49338825b19249378d08817f0ca41958d2518b234b2003c071005a009c01a815f1a3a001c6978e2f1a3e02fc27484fb09f213cc2768d3b1a6e34c469985eb098a40543248d210a660ca418f832b1a4a34a4696901718b2310205fce2f1a3e057c68e84b5022a009c0168071072234dc05f84971a76239c28880e5025a34cc99591991a42073c694412d825a1f44690412d800e34bc0968d252ca600b401384971a760e4469b8efd1a5223a4b2a8c4118fa19bc0af8d1d096a018405f87cf11ce47bc0fc92151a5923a624b8d3b025a34941c88d37004e00b43e88d212caa3bf4620829f1a511f4605f84971a76239c1c88d370f9e057c68e84b5022a) (ReplayFast.packedGroup 6 0x22c3dc881705ed20466958d29244248a23dac1571a4e09341868285188234ac1798d33188e34a417d805f01c613a4286850f1a6e34ec3da87bbac4e07ec68e47b581161ee440b915c82af0a146208157053645da0abc2f31a66311c69482fb00da055c0388d2b0f7645bc3da84e90a1a141c2878d231a6e34c469d8249011a504c18a90a9104e41323ddcd2b05e634cc6238d2905f601b40ab80bd1a720a14620805f00e2349c045830d1c56200485488110f760394274850d0f7234dc413d62727fe34723ddc0950f76257a408cd270116311c1428c4100be0c7c18e8d3b1a5a48a493a47bb8d021b1a3dac7b51a510bce6948071017a34e417d8501102234943dd806d22de349c12684910a7e239c16c8d3b02ae0d4416982f30ffe43746b042f386a20a14620969718ba348c1ba82f31a563b5c1d3481186361a249f747bb817a34e417d85010922204217dc0bd1a721eec17d8827093a20464738810904f25a405e8d3905f61eec4138d3110b71274b2448279a5e02f417d82d91a7613ec3dd8157050a3104211882701e23484420845d10aa43741ab835106320b4c693824d1ac121061428c4108e211ec29f86591a69209e04680bd05f60b6469d83151a5e13ec1428c4100be493c1ab83511a560c6416992291a4e1ee412691be85f71eec697815700e234cc4138d311082349c049916f22ca349442d80691a3a0a1462082fb11de0c4c51542fb83da07e417d48419a5e055c1428c411a66209c69888e918ee3494186884111de58cc68e4c77856a209c3dd80bd1a7201c464286c691d3209c6988d2f1a6623a44b4d10b1a4923a60ab82851882453c42a90dd049a0c3447787cd1a5634ec9148d61063a44b2413cd2f1a6613b41428c4108ee311c3dd815700be209c42d8d2706ae34ac18e8d2d245258bcb3c485b80e250b48b748278f7601c404a91651a4a34bc0ab88271a760c7c07280691a3a404c420c4ed050a3104623805f1a560fec696922906f259e44008c5c904f13b41428c4108ee311c0ab805f062a23a414d8d231a5610341fd8d211a5a07bc3da8d2724c259e4870914708b91eee69780e3104e0d5c8af84e902ae02f41428c4110823494b2d8d2101e225a469987bb1a761444285885b1a6e34c4870808d1ada28aeaa28d2c8f770a14620831511d20a6c6918d2b05d20fec69392290f7623bc8ac4969850a3104b2d8d2101e213a407180dd01ae017c03882d9230e13fc8b98d3b1a6e34c40f8808d21b523a61428c41188e581242dc28518820b642858c771a6521068af8761017a34e4af986831a76216c4208d3290b70a146208ed51a6e1eec69383852a91209e07183571023319c69547dd88ee595a17dc2fb1a59055e05e8d390fba1f3469d81571a4a19dc697866f2476038c1ab47dd82ae349433780bd1a721f7491783531a76038c33b923b1a5d1f7605e8d390fba20442458d2e90231f7423880bd02ae34941a588271a66311c1698285188219dc2768a2b1a76204469386bd05d234c4691829b0082570403b48119a6e311c1428c4100be022c186824d2a8a34b40fe88108fbb02f40ab8d250696209c69982d30cde0a1462087dd1a5e19dc23b8d3b10b6348c174901f11a7142c362485b85360924020965704d21fee3fd87a08fbb19bc03887dd0a1a216c2878d3a90b734dcaa290f48fbb01b43ee80e4904f19bc69c807105b234ec33b8d2f0a02234c24887dd806211ba0abc66f06364da49b681571a6648f4b31835282af19bc9b68d2700e21f7469d831b27de055c697828518821eec5158d368fbb0c6c9178d0506ad02f61428c4126f202f4337882710b6349481293690fba348c02081571a5e19c423e8d3b00ee142c3cc88e91a61055e18d8285188243040ab485b817a4de403886730cea34ec6978687863e473205ecd2b0d0e02f406d9124817b0a14620806b1a4a0a8c03480bd1a5a0c4c6344687a6f20a1462080070d0e0a8c1548d251a4634ac84f824f07160e0c98446878d0e34ec9bc869d050a3104038885b21ae349434b8dab22de03946938969063a022c7158d2d100242f43cc807b050a31042428d350afa40346b68d36a1af216c34393790d3a01c48b2846d08ad216e9bc8285188201c442d8d25204a0c6c9b48d230fba435c69788d3218234ca86bc285188211f402084e924f9216e3438d3b26f20a146208071062a36ac8b780e51a4e25a471590bd0f32435c69784fb10b5435eb4d828500f631026d5c31526f20a14620807101c613a43ee885b1a5e234cb51485b88fa1dea3eec2851882216c05e4687a6f20a146208071025a0c7c69980e5188e120c287850b1a5e34c48a7885d0f461f7441392810082348c9b486871a49209e1428c4105460aa469293691a451f760389379025a34cc1428c410a1634c42878d2f229e21743d185111a6e120c62386871a4a1a3403a82851882001c00280411a46427c127930906ea0e3c3ee4687850a589462042fb88023482142c2fb0cde452414290d71a510a1614291412ce10bee8a08d391b56209c69791411a720bec69286750d0e435e4138d2f21ae34ec8a08d3926f25954690806700e204b418f913506ae34cc0728d3107d6311c27684750a22108c69b845d03e218c4aac885885f7435c69d91411a724de403380710652531c8a480e50a0a34cc17d86f32d71)))) (q (q (ReplayFast.packedGroup 6 0x217c3cc80d1019603240038513050634a40898d2b07060e2c15f8d2300820a94b338f2705e334bc2418e88857f093c9844283850a0e14620427f86ea055c68e8d2d03f202f40738285188209dea508cd905460a0a0b3c2e906a1055e0b28157017a0a1462081671a4a393439982be82cf02f40ab810d1a420bc469785911a6e07c40888d3309de161469a8633050a31042408c5302ce039c02f827f05e611a45768bb113f209da179cb05179e12dc13bc27710bd09fe05e8157021a34840888d3305e234bc2c28d350c6616446298d3702ce039c1428c4100be19bca008d310fa209e413f8ad285e3059c42980bd02ae043469081111a66039c1428c4108ee13b46a68d151a7634c435e8d27061a322c0f8962720290afe0b38853017a055c0888d33019e0a146208e4d0cde50142c68d2f2d2a45320b3c0bd02ae0a1462081671a4a393439982bf1a6a15ec84a910302ce59ca15fc0bd050a31040ab81671a4a39343998799022234cc06580c9000e12047178d23213e093c1c7930882cf1e641428c4102ce0a8c15dc29b0507343469c4167817a055c0888d3301ce0a1462091f11a6a1614697847700f5055e0ab8d2f0b0a34d469481671a4a0c1c1428c41053e02f407382bb090212146998d390506215c3f8866f2a850aee0ab8d2f050a310469481671a4a383c3f782831bee34ca141c1571a5e164469b85851a6a34a405e80e7021e34840f8862f044a34ac1f583ed1a5a0e1ca4141579a52059c6928307050a310414f82bb0f32214c85e8157057e0bcc141801708bd0afe14280bd2cee044a0abc2bb0f3234a40b38d25060e0a14620847708f634cc69a82f30b02055c69b42bb850a310469481671a4a0a7c05e80e72c5a01ea0b3c0bd019e05940b38d2f0b1a1654a02416782ca34a405e80e7019e0a1462081670f32556cb25416782ca34a405e80e7019e0a1462088531a5658ac64f8d151a4634c4152955b05e219bc23084fb1a76358c809415789f2214c05e80e7050a310402f846108c611dc008932b2262217a05ec1571a66059c6978df70179055e15d81671a5e01b405e81571a4a0c1c1428c41053e408c0388501057e4de407283251a4e0bdc24888ba85ef0afc0b38d2f00da1404038937901ca0cac19042bf82ce34bc24881671a5e1404038806d05ee0c8498f8d2702ae349412680bd060e0a14620829f1c561ffc86e82be85ef0bdc698808d0712059c69784918cde40621c4c2bb017a055c6928307050a310414f902300be1de2190cd2d03f207f4b1b42f79a760aec0b38d2f017a055c6928307050a310414f9023064234b417b89a308e2124469c8c6924aa16440fe8d3685ef19bc69d83211a5a059c69782bb017a408c0ab8d25060e5a6417b432182ce34bc28080712d66216c69c42bb80e2059c697806d064213a405e81571a4a0c1c811828518820a7c15d8c69245a34b2190c3211a6e02f40ab8d25060e408c1428c41053e0aec6348d2d02ce34bc036937920750c8605e81571a4a0c1c811828518820a7c15d8c691a5a059c697806d00e213bc27e84f51a6634ec698832b21a50aee06181671a5e0a1462080bd02ae349481185850b2234d469b84ef09fa34cc69d82d926f212144078e0f1a5a1fbc695817509b234820b3c16701860aea0b3c1571a4a059c69982f3017a0c1c1428c41053e408c3bd847b1a6a0aec1908d1d0b0205dc8988d3686430aec1428c41017a055c692829f060e059c69982f320461dec23d8d3503da34840c78d2a85f713fc42d42f38cee19d416c8d3a857702f40ab8d25060e408c15d8d3b09f64a3a15dc1671a6602f40ab8d25060e0a14620829f20460b6433a847d1fc634c435e8d27215638aa0b3c455017a055c6928307050a310414f902300e258e46ad847709da34ec3bd866f05e6349c049832501ca01a468e82bb11f6059a15dc1f9057634b2179c1571a4a0a1462080bd060e11dc1268e0f10260afa15dc1fb242a34da0b3c05f23dd055e05e8157065234ecb2e8157017a059c1948d3b0dd6127469c416782ae0ca469d80bd2c82055c190832902ce34bc34489a30d8d059e0ab8321065234ec1938d2d01c602f4811832d050a31040b3866b1a460aec24b83ed108234820b3c28518820a94686415780d602f481182851882017c03881571a66434c698808d05e634bc0b384f308460aac15282d91a4634ac69d9365218e327c1c4830b0cde34b468e81f90f0d0bce0ab8d3300d601c42808e2482cf055c699806b00e2059c69b85031c49059e0ab8d33017a0a14620816708fa11ec16c8d351a760bcc0f881fb1a4205dc68e42f38616108c279808d20460a14620805f21c64384231830b20460a14620805f251a1e6433793652ab6348a0b3c4f3011a055c699806b017a408c1428c4105e634e416c8d3b0616059c3c08f270cde01049b28d2282cf0a1462081fd1a5a059caa342f3817a0a14620807126f203942828d3b0ce20c2c7f187bb1a55055e05e832d02ae596469c4157817a055c341962882af055c69780bd065a01c4b35829122224fba0abcc590d1201c428793ee817b0a146208d29017a34e417d82f31a66055c692831b0d1243020abc2f31a6634a417d806d00e21ed40ab84f109d634ec698831f012a039217bcd1d0b225aea0abc1571a4e0c341798d33188e0a14620805f1022) (q (ReplayFast.packedGroup 6 0x3e6a179c6cd01323e92178d04123050b661a1837a85ab20d4365875a85770b449eb42a787a649a2142c2c90d890a0e25f86c485030f1c92b427f8e36401a13bc6d11185059e20494ee82b313bc0fe885e82af0cac9a3415381ee458a062c75d29fd02fe07c9238817b0154755407191a61b82007c4b90d7d003626f9366800f003c1ba80711a4a055c68e8007017a003484f8d232d225aaa006c00f06ea01c46928285188202fc00380bd1a52044c1858305001a34ec6938d2f05b23f94b32869d0d1a506c698400f82ae34741428c41017e001c05e80e7001e34a4089830b060a0c240068d3b1a4e34b469782d908fa55e41da96bd0f31003e0388d25000e055c68e80bd018a34b40078d272d22348c127871e801f031469680711a4a003c0ab8d1d050a310405e80e704aa0ed468f91890076010469182e904dd031605e81111a6601c4692800f02ae34741428c41000e031406080e7062e4dac69d80730f3251c4a3f40719a5602f400383071a520c4c69683fb2906055c68e8285188202f407380711a4644dc3cc87c9000e03046354071800e0c4c69683071a520fec18681671a4d003e00382851882003c692830706260c3414d8d291a5a349c6918d2b07f6059a007c007018a02f40648285188201c40a98d2d06125abc6948d33070a003a0a9c007018a09da05fc007017a043469483091a5a0c14693830b1a760c1c69280c5050a310405f968b0f3102fe05e810d1a5200346978007061234b41838d252cce5a22006c007061234b41828d27061634ec1838d252c8e3ffa003c157017a039c1428c41000e00340a980bf265613bc27881591a6e34ec6928c691a56572c6964153850234a41428c41053e054c69240bf800e0a1414080bd022602fc6988d2104fe34bc0ab8d1d019e31041418d25054e1e643e490bd057614d43e782d51a750aee4d1866f2d02055205fc1571a3a0a1427b84f5017d0a9e69082831a4a055c68e828518820a0405e81131a52001c13f8d2f01ce01cc00290190cde0a9caba4283801a02f4067964b050a31041408d29017a039caad879921e20a0c9798d2685070a04694800d000e09fc6978fe51ffe1a246244153850234a400382851882054cb184281801a001c13f8d2f0186055c68e80bd01ce034406780c9050a3104038811128ea34cc69d84ef02b234dc6928d2b2d1e34b4a5095551a721a0480f400d800e09fc69780c302ae347405e80e701a2033c064828518820dd40068d25050213c42758d3b1a6210bc402955521bd0a060ab8d1d017a0a146208d332656044469088cb1a5100361ba80c302ae347405e80e7050a31040068d2302b234cc0888d292832556a0acc27f1a5e0a1462084ef09e234dc69d868f02b1003605e80cf04fe34bca078d39049e0a440068d290d1e1b6213fc1571a3a02f414284ed09f613e4699932b017f34ec05f8d3682a7093c05e80cf050a3104148800d1a520aac69c940f0d0615ac697400d817a033c038811128ea34cc69d84ed0d1e34ba003c007001a34940a98277ac8e055c68e80bd01ce033c1428c41052a428469182a5055234a469c8111021a1a246998d2124da34ba0a9c27f05761e6487881571a3a07cc68f8007001a349413b81531a520ed469392f32d1109fe003800d1a4a09dc0ab8d1d017a039c1428c4100be4324002804121d6348c1ba8280801b003400381571a3a02f407382851882017c618827f1a520bc41f582830f321e7c3d082f30fe220a4690834903da5854365885f011221a2141c00d017a039c1428c4100e60aec001828285e70ff469542f184fe34a4006800702ae347405e8285188209dc14181f303f607b468f8d371a424cac15d8799217a0bc469796391a7633ec1ba90a50d210bc605e81571a3a07b4690932b03f634dc00386f30dda37b44eb42bb817a055c68e81ed1a424cac0fd8d3701ce0a14620807b2ca61204b428d2e850709fc69481571a3a0a1447f8c4084ff0034003815304ef022c044964282a7055c68e80bd021a34840f680e7050a310402f86a4801b02f406880cf01920a1462095550575001e0ab8d1d017a039c1428c411a5a07e40038d2506f209da003c00d1a52001c696800f850a310484f8d23008202f40ab8d1d022234cc0fc80e700be440caa482571a4e59e43ce945e801b001c1428c41001a0a9414f81531a46093c692400d817a039c1428c4100be055c68e8d2d03f20034871880121a2003c692837904fe004c9fb400f800e0a14620800f0082348c140c24f017a01de067828e801f055c68e8d2d03f20a14620805f017a039c864800d800e34b40ab8d1d017a033c0458003001e349c0068d2304a2054c03b8799217a09fc64f8d2484ff0de41404153817a033c1428c41053e0a3c6924077817a039c14280731881003600381571a3a34b41428c41054a0034692837912790036b5f800782ae347469681f9017a039c06582851882001c1ba827f1a4a0bcc045808d001a349c69882551ece348c03b8d330222054c6944077800e022c6938255011a34c405e80cb1ece348c006800306ea055c68e82850a260a0c694811300ee1e643e493f680ef0a1462082a5017a039c06880772cce0bc20a9c153215a556a179c37505e602f407382851882017c699932b022234849398d2885e7055c68e81f9050a310402f80bd01ce) (ReplayFast.packedGroup 6 0x436639b90d8a1af006c013806721ad44b60b281972596012c0a751258d9241da88cc721120d44460ba8662a2171b7c35f5101aa224f5a87ac2b529e143ce25790eb8d9e1afa863d0c70fdd437e25782b50d89436e39c83a6a1b31674a8f832718f542fe06a94cd217d435e0a78198a18f43448e850c1a0ba581a85fc737217e584285dc0e9241542e626484eb0ff9406e2a7901aa15b1aa490850ab81d6027a109c1f904253d0638e88e111063d02854c71b0e3a2dca850c71b0e3a2afa84ac36527ad42266688ec08627122c336430f86260c3c77850858812514a840c7130b3941f6204944e9827149428e8c12a09b050c0a580389ab707ac6ad50418d964d4264ac60119291c7e399871e9d0307ac740502581f242ea811c3c52af94056045959ca02703acaa8500d81e655e2803c5c12b21028e1e580a29fff0a7c9a94fe389e651ca707c48f1c1d1df6088877c994b1dd46524d058eea3412248c535092115ae399856a9f4b025489a4f9b822248c2795c0e92aad3c6e01e95869e2b16d4acd4cef837233ba777c39f21710076018801c9dd717ec95f477b83b21dea3c0c1c90f013b3e08295b29d8b0d9c91f4e898a1253f273fc3c72a1d39662ab94a682530d940944e578e3a4a6a726c6cb26e5360e38d9040899f17142674c7f8d9631fa012c3051b05007600e80249c5f180c8c54e2b86c64c0a707c5010cb11ec63d8864a9bef475435f4ded82024a126d5c7190e3a2e626b6c48723f914a608085289ac7015c8424d5b81d657926aac4df254641ec6224d4d845a105269dc2d72add34e6a44846e9a6f13fcb244d3584124c7a638c31518e131ee3888c7a9a670c9c14a47ad84321eb2698c83b06f934be2e4941c9a5b1b449c74d2b876e3c549034d298c2250f2693c72d1cae1a6464fc66d0652327a173c81f05cd349636789fe9a470864a1a4d21a6da0ee268fc6c9244927a6145825a870b1dd430283cb13d20e1268ed3330e7d346e3688d0a8f1f1e3c9d14cd98e424e8c66c88d89a1b1b2c7ba4d058c0a56fa66cc84f28dd334637383ee992b171464a4ccd8c024ad265ec6cb0f11325697c854f192932963008ca4995b1b2c93f4c9d827215a264dcb8316e22d944138aba990b19a480b81948efb141429f435f8532092403182dd008a021c3ff958d0f4e1fdc3be91a3127e099c1af86c9026641da63bc7330b3931c627d867721b131aea5384c101ca06a631381a898d3026480182e698bb1b1435f8325864a1b8262cd3bd0de9196632c913a98a73ad462d4c498da2382c83e867a98830b4412d4c318e62510247dc34322f1239e1a1917a90d31c6c963427790d209dc47d88e718820e8c6184c47a1020df2620c6b31862059435c8b43286e0f3ca8f909a98631ae458f83d30d6650dc5a14a2b8ee64e32474cb191616209e1e9943684ef21a447485a7167a09dc3648441168d1b561ee882684ef23a443485a7167a1c6436a869d04ee1ad45aa49f98e4a275e38c910091ff1484a4648099012211c15683ef04e25152474c62b299e1ad45ab862b299e1a744eb88e88dab21a436a88ff0b4e18aca6789d70d3a1ad4474c5a711d22d824ebc6c908822d3a4b4c72b06f9257e506885491d31b4438d88e891ff239c1a188fa91d322bc9c788f111d123ee35c8aa891df155c96a48e98c5a399a473cce10d722cb245dc8b527e91b56556959f068a0cd45988ce1155a21a434e8b5711762d5458986d516460e7c5aa86d11a160f3c41346d596ae1c8c39f88cd106e3fcc46a88b304f60d7493b838103f21b445ab872312ee19f436a94c2917721a435a8b3c90d318ac23885a50b56533c6708b312b3e169431585ab08e2533c29285a30d3a22ec43486b316a922ee1d186b3155a2c8c34e8b550e5609ec36886fb1182202c45a82b108f619f2434cce116621c9c36886fb117a3fcc3b587691d820f3c3078fbf1645216e7e483a690af216c4348857035e55c463744a7894e14da42bc85b10d206bc637851110ae485467d83b5079e1b3ca9a947d0d3a1b1445d844111a7342c7714857a42a215c195821110b621a40d78c6f19f614441e381e7076a06ac04886c5117614cc02c8eab0516542c0c2811308060d42465c4ed24d9230e0f6821e91771cdca7993fb0b764f62434c3c703c5216e2ff860518dd215e108832b0a2240ec98f8091244655ac9d085ff21e52106341943a904f0d8496d481780b6448a408c2e918e1201627c862f08b657142d6480199ae43bcae3405183c601440f047cf80ae014c0f247c580be1f123ddc1231d9d1ede31086610a0216623dac3c50592576c2018f1a8f0f047c0da4781823e07fc0da477b82021de602880b08e3f16fc3db46d98d8a0bfc285940a8d8f0b241e282fe8d4b1b247ba46938e3a403a14ec693053a326c3528631284d1a9676282a319790a7664e82a9053a33443188ccc8d271a4c73a8eef0c623baa349c6930d4a0a6c73f86311e551a9665686311a351a4ea118f248d231aac9d18343223505860b083611cb10abe35593a322320aba346c55908d616722b5c46b0d2513661c1828b29ae4c2224ed3f90ded125e300866889230904333445f9aaa0ee21fdcb5f0a422d3a1c7c0950a124d0a1c5c3c308310e26a6386c0870b1dd41e592d686f71cc484494c5072d0afe03582be864316d496f42f78d9a))) (q (q (ReplayFast.packedGroup 6 0x261e00d8027029e036c0658357003216dc03589871b6a09ec7138934930f01ac034806707aa09ec7038cc31df6045c01f85af110e222c3e4879f21da24a605c80749233246410a8986923324642db8929134a15840348067004e006c716814f12aa17340ca49198b6e0d0c4b048fd831e23f42d189190de1261e2db806d00d2323c3079434924b482479549198ac216dc06c80cb00d2019c013801b029e065410a824528d624944ad89a1068638a247ec5610b6e036c0658027003623f44928a390ba20d5c4ad814f13420d0c09c8dc691fb1ad4a3e48ab829e0652378c3a707e5063e0c786371a4a272231bd0db07e5063e0c7895500d2019c2df8195289204c44e490851376169c73c8986831f25541f98019042a063c0c0891911fa183c4dd9449139215042d387230c6e271c455947d10fa39f22e3c06d00d216fca8c43f39356171c4aa86f113ce0fcc036806b00d2019c2df8c8f198e4504307821502622654204859d18f626ec392835d2756241c419869d115a12b428986388b8f0fcc06c80cb00d2019c2e391410336052412249ab935611141f946f193ce1bc4510806700d20fcc2e3819b22821bc44d28215026216dc4e78e71139126ae1f985cd1355331e03480670b7e066a4f5c1f1043d26ae03480671355279e1f985bf0ac201a4033932d0336435c11b907c9357279c0cd43f39356340c09886f11dc601a4033898f07e627c40cd85a31cf126ae4e782150de23b8c00c85b7136226ac2d189ea9357263c7f688d9109e3c5c1fa825d065a26aa4f3c23721ad0fce1f9806d1e290fce034806707e6066c00c89b1042a01a403389e7033127ae996860f226d279e09886f11dc61c942db806b00ce263c1ae89071c4e331ca6443f393d608543788ee3003226c439285b70b4641d446c884f11ae22b406d80d900d6019c2dd895507d20f4c7fb863d13ce33ac780963907e527ae3788ee3003226c439285a320ea233c4168d0302624eac4c746f180d601a43788c7b2135279e036806b00d2279a378c6f101b603641f485b701ba032c61a83570dc20f4c00c89ea8de31bc47c349ab80d6019ca7346f18de21adc06d80dd0dc2032c1ab8e21138e24ec36889ab1ea938862db86f10d6e036c06c83e901ba1b84065835708e20f4c4f5c06d00d6019c7a48f811eee33ac7808343066e0d1c66d46f1a376036c06c83e90b6e006437849e7aa9e3882378c06d00d626c41e98c350de256244fe49cf80d6542a378c06b00d2536a2dbc5b70de216fc4e746f1a65a183ca2789e70de116de4e785b713d53ade1528cce93d7273c996860f13ce27ac692c6b92539279e6928e9d13cd3496036806b28fa3adc34e8d24a63b0b441df531780b24d6a984c2c925b20ef41b0821122ea4a92982c3b70e2d4c0e391872515a9115e38987150d324f3422b4d2f8e6234ba975c6c927894b5ea56856d1ac54b26127866ca58f132446252bf8096020a95ac5bb1b91354e6a981bd037636a26a9c0070372354a955cd8d037e3aba701c0911c054a6e6bf81bf1d313f4627884fd09ee3f427f7c49900ee19b2255c3c5060101de033804d049e3fbc03b80830192033c9b284ab0e6a4a6c953c36124994a6e033804d049e3fbc03b8083019210eca7d44ab887a5382008d4c3002212aa6a4c087011a35222f3c5e70a1253ca89ed13d21d94a3e1e283b8a51b1cdc2ce871524f94a061278388a4ff13ac264852b221e027a93ed50729f5432e04490caa4ef00d46844dfd836e34226fdc60f1bf618bc6fe4dfb9c6218c46fd52738e2e49be2af855d007149b67cf86ed1ea139160a881ed2b4207ec7224fefa6f2093c0338fef2982321a7f7c24f00ce4de4a608fee8407080c1224fef891a49b4251824f094a019c7f7526d894a4de4246824f00ce49b41478c870652115a936c15d27ad498655a833f15c93fbe7f78c7687134db41c451dda47a038c8ee51118bf21dc42ab8ce70e5e186c888859aa217442c62e525789ca4a1292ac2850a164a92927cfc11fe148fe1208112a47333bca8b91f0a4630b1c360522f8c8a14da916c3c505920bf28d4c71d235148a635c91ba88bf117c1e0517d8abe04ba24cc4992cfe1a2401b917d019e0a42660c0931981468604491a0a44b0334070853ea4471d8420b841f047e055a910c3c307713fd67f68ff51d812d062d485a7168101de03b8082a417155c2cd4e25833e389419195d09c4b041c1018e24a403144435f4e2580ce38942ab84c10c4a17da8fed207257147c601f80f100e547be045830521c54776088853e9b07360c1b751db84ee2d4a8b8cfe322e2345278fcf1f1c15076e0ed84e6a39b1b2446f51cb8cda110435d4c47988e0fc28e3c837294946fe87a938ea34b102c41288a90c2218d28cdd39927394666a69923ca3171c9448351899e2a460496851878a421bf2896c5bf02ca065c89680330ab6048438f94eca30310a4a75517f86423c54214904ca2f7041c8c951798e0e4e8a8bbd4cd27d545ce39186a70e7d459610c945ca2c71ad4336515f9db63d4414c8f08a2bb1aec33650b981de42e28acc7c90ca544ee307913aa29f142c2624411882233fa8a6c84f0dde0fba8a4c84711a1451e1a18ad0a10f421c2ec514180d2019c0cc513b842a50d289bc019286a26c289ad0172595441e1f8910721f544c655f94371725) (ReplayFast.packedGroup 6 0x180c33440ad815a182c0f14d41868651ba682d54929110e163ba93be847b08f49d083851a0934d619f946e9a571b7436f80e49a4b1b74a068d038a0e1afa218c4310d09059e1e6816699d7467c17c4cc7a4b25042661c209242d02d608180b48033006496b4cc180323302659c0191c0532c600c928c98f700649394c73803249ba635c01924f9315600c9222986b0064b5a4a39803245fa510c01922ed284e00c8d629407006482649fd803242fa4fbc01923f927c600c910093cf006484a49e3803231aa4e7c0191a690e1600c83849393006469542bb80320aea1c7c019071d136600c84d88f7700643dd49c78032434a05ec019017926ee00c8f66825b006409641578032055a162c019058906ce00c81b293630064a7149ab803232ca4d2c0191c7d268600c9244931f0064a9d496f80323bf24b0c0191cfd255600c950c929f006472c494980323aaa4a1c01929f124ee00c921e8a670064299493580325332493c019240d240600c920c915700648b3480980324f5a3c7c01927c51d0600c916e8e1300649a246a580324c7a34dc019266d19e600c8d40899f0064267463780324a2a115c0190455159600c903a8a93006490e40e5803203922a3c0191ff500e600c80388a6300647f544bb89761c1489544098796182c49342e38fb21f0c09d4167815a0bfa06ec3c5261103662888814819700649379071007101b619f8aa880d70d0c3c740698bfa1d8a033ce052766410202ec2b505c500ae0868dde80530a2ca3b401b9d1a1aa499892ea803300a46708019003600ac2df94c8805700a40b3867927e60e7ca648935127614c41ae89490d92111449a81311b06253a00dc01b00da019ca9e8019003600ac238869b019500ae00c8960804f1c54840401ba99200662048ee3005200643ba8637048616ec01383cb0c0a1d8a00cc637081200a4036806b00d20064a82801b13620e7c4fb8c7b0e824bb200dc95513e2541400c80290056006c7f688cf105a01744c78f8d230637544b7823501b24cb40c48a3308a503664c78f8d1baa00a411a80dd01b241f43148189286501767f688cd106e235445988cf104a1c944f88019120201b4034805d0d4a15942a187090e1a15242a388090c1e418c2a08e1506ee13c407c83d707b249d485890e108b63862404c725003201b403580690b421ccc4fe827b0d4e4fd44048f0a8d4b006401481311a0608d4a2246378c6e16d48424637881200a43528637073e1c947c3463780521a9497c839f026200644c789b106ba1aac48344098c6e1022013c06900ce009c00d88aa922709ec351827290131d9c1be4637805218dc1cf88088c6f18dc4a189130052265630283cb2761256e3649210928706dc014877527da009c00d8601029e00a42e693f2844f36d4631829b1b5d088639289e28173089c05c82208c6f17344a1860f00523414652863692871734014877504864fcc71781311286562c4668ff30e4a00a48488769079e1b3c1e192a52916106a4a1c9a51426234e1ae91249013173433c46a58b8a19e6014806900ce090c0cd46378052009c00d814f27e516deac085c30e2231521f9c3c71df10f56276845a831f174c26240cb92b61ad44a1402981961cdc1ea80cb0b6e01ac03486a5068600a441688470cf100a6352802907aa0fcc2df818e87e718dc1f980cb074628e42db806b00d20d6c1ce83cf286d063e2db83d507e6032c1d18029134a1a9476f806900ce0dbc0988195042a5174423844120be284a014c6a507aa00a434e8637019616dc0348067101226841a1818f21f6233c46c884f28ba0854416836f026212840ca48098b6e1a941a1917311b2213c1ea80cb00d601a433cc67907dd1a961ea863707e6032c1d1896112b61a6e0368069191e183c74e45c78d3e1a92014c66d003600a4137806b00d2032c2e3839d07aa037403680670e2e11042df8c8f0aae0f1466984ad203a31bc35f45c78196171c1ea4679879e171c1ce463787aa032c39a86b52841171e38a85c687ab0fcc06583a300da01ac03483d51f961a7431b87350d361b3c46983cf06c256a231bc3f301960e8c1ea86bb1f950f561f980cb131e0e8c77180191286006c01483d50c6e27f435391730e46233c46a882d11660db4385835b0cda09bc4c38679101219ea4c3c6cf2549202600c89fd00d619dc46986f1879e447a31bc06d00d6544a1eac69d0b6e0fcc065898f07463b8c00c894300da01a435d83430e6a063c1b68e73105a168c404871518ed063e035806906b61c1ca8440db8e0e51a2065c019031e26c431b8a0307aa036c065806b00ce250c378835719611bc600c89b1131e0d744a185b704ba3eac61a882b238e27f21eac01912860fcc3a785b7265a183ca51418f8de209741ea818f0b6e11144a7834321162652378c3d501b6032c1ab86f100d6019c6588445129d24661ae918a91fb0f3447e43d587aa1bc635c86f091fb02b418043d591fa0cb41ea806b00ce006c01486f1081255341378cb11b251026204806d00d216fca278c8e91fb01b40348c8f0c1e063ca1c85b687ab18dc2b0818f0b6e0364065806900ce009c00d88fd123217440a78195042a0914315898713560d0c1ea49ab8ac2006c013814f01b6032c1ab806b00ce26ac35c8c729357174403380690ac2006c013814f032a08542db8e711269)) (q (ReplayFast.packedGroup 6 0xcec59c434b869610349a1c5470cd14ce640486ba85270a4c8fe92c8a66f19b4999c4450d75347619d8d1ca6631b2c3648b4e95571b2c3648aaaa65b1b2c9bf532b84ee2d7a98fc2c72bad1f7602087dca6371b0404994e900714c3e2888c5ca61b512c5f6530988162d2296bc5ab16954b4e3af8664a5a30ee41f492b5877208241df4df7934637da90ed21d0cc54a360d785ff0aba130c2fa4eed81c63bb26f4c5591bd14a2ea8e951aa4fb0b5c4905273819e0344370526f80ee3e02698c7290ed634c447952078d92518a7efcfdf240d1d563b887549cbf07ec72f5267a76e31aa815c4c124cd104e3ae84132ad5012e025902aa48b16341cc5223897a1b1290fd3791b5d46ee8dd8bac88af11ac22b521d8a0614ea18dc31b2809486e214904aa42f586c34c4daf917236bc01c520d9346504435f4c61a812317262fcc5f05323182904c5250a3a2bda903cbfd0a42302a8bfd17f1f3947f6aa491c790821b028ddc5211761440e8818cc4a33f18049f3513fa9ea3c9c0748d788ce744fc33986751f1544fe78186711e1d35464a486c48ff71fec6a851039e0611dc7834ed3821a54a2761c0710d813ade881931b083532ee75b913f19760a7c7694eb79df63adc7614d4f81d203c46a750b581d642d28cbcebd1abe0b6c778518b81e208928bfd48f19ed3e067c08cf71f2e11dc7c448c7918e1bf2452c8a50e7d45de1158050a2df1b2c90851678b52006a8a6c093011e4e2a8a0cce3198944e612e9384a1031ad48404c7f81ea01d2519cce324c60c0247ec52518fd059e8c18adc805728cc47e802b02cd40ee35a903aa26f09ec5bc512b8d9a12ea450d5f7114108c62fc8230a22316e4888501b8b62406a69dc0e91a75425607c9094919703c446551258d6a4b4a864c6b52625125e3ba84969a93188c95a46d9811235221d0c6d90d810dee1d0837a9393017c86443ad875a27223e2c0f30f8944263b89538a203046cb0050db89f656d2162c08f0589435e0fb91389d8b00bc76250d38e32465a693c6b31a4d278e2ab89e28577024c15d50bf81ee59ea05fc1f1017d336e18a8cdaa12b13b490d46a78d4e3dd27dbcb41299d134636684d08367577c0d949a19f6e26825a0d4d5168216ac5a950918e2e46cc2b69532a10b1a7c3558ab2a1034c4c98692d286b30bd41ac507d955a0cfc56e50718b9a418e3ba9108a0bf1dd41218e2ea09b090c0ce503b88d2544498793129ff7067408e819a9fdb08248ba4feb87a62ada763c1b11fd617cc38a8ec69fd706c42fa461f88d216fc30f871502c63b1c64748a1878e249ca2d461f8e6611a445042318462187a6c1c3c31b05325630d8c9485fb0bf417c4fe98e66153cac9843d18693e06a6c8cf108fa3e0a7bbcf8508fa33ca77eca0306413b8e390876a99634db46584ddf80a6015c0f34bd98d563b8a4f3c55b1eed23e621e88f889b31b2c3648b4c851b05046ef415d89b20a340ae473b8a623fa2146d379088a153cac98bd9087a26c20aec28d273e05745ec84411f0110661c284190cc61524334428d82ba2f649bc836313cd05760ae828d09b105769cf873526f21a7402d815d0e76417422984290d320e0c15f473b8d3a13649cf873b2a22016c9bc8ee7887636d239dc69d00b61cd49bc90992512448c1378453259200a439d8699223e1b1470c961b24b21624773415da73e1a7402d873509b23bf4a88815d08a610a434c80771fd505769bc805b087624d439a803909b216ec0ae4efd80b64a2477e4feb8b7605949658199046e430273ec0371cf93b66355869f1db22c12771c69f15c513669cf84d917b24de42248437088224d47c04e7d806a3e1a658c29106360be2606c0cf01c614f25ecc6a91819136626c873526f21a742348699051615aea5f880889b3136434e866d04da54449bc81650ad6168c5ec456b82ca136434e866d04da54449bc856b17b332c42358db48ad71a7426c866d26f209b4a8894bf1dc600e438a84290ad64bb436783ff8c1e0dda1fbc3f707fd23e62288e7c89b31a74336805b09b209bc39dc735259200a4287869889b31a74336873b26f2426402d893508a6250c26c8c6525a11cee34e866d1d6a4de434e866d00b610ec49a84d91fd6112c01c80290d9e0f3c39c87191fee1cec5ec876b11e223e48a688ae9fd74de434e866d00b624d41cf8efd9dfa09ba174c2e90d893fa6501952c8c3f187c3324f87a6f220227c0c73726f21a74a5f89f10e2e11249e1912319a6142c360415d82ba0e6403b94ad03313dde39b952485fb3dec17e4a2188a228827b3c61118093c56944866c9dfb4b2484b4ef981a203841224ee38e6a4de434e94bf2c360afc34c44d982ca1cd496d84d90739389e0988e2707e534861b08d209dbf17e43b14d219a42447a76cc5a715f906a62ab81a89d97065c0cd804b1db13aae0cb819b028e020a24bc5c50486125a73fc5510e2d39f629889b09cf30f941f380e48c0f181c73c85750872280a73cc44d0a6139ceafd81949cb31c8430890629c7f1634a894e2984220392713cfe928653886288831f01c938661208156851b4de434e84691d96544c3118621051a03942a380812a7d31a63668c689c0f0f741c54e038516544a6efc1ad22f9375637583ee9b6b24d46354daf8ab23c426c9c52127bd360e49d89a08dc71bbc37191b49ac7) (ReplayFast.packedGroup 6 0x1afa1cbc0b50cda1ce435d8735082e0d841ee8717249a0e5c027857b273e32549814b478d06499259dcd2b0d8122de33683f78e6a0d841ee8fa9192e1c5c34185ed0d7d038605a910d01c2168c4ca877526f219b405a841707ee0f2445b8edf24c64a6459d86b52182413259dc7390ad61aea1fbc41707ee02d2070c0e113c7443405a43f78eea0fdcab840e181c226542fb48b787920c046f6841e882f0e7c05a40e1878603843ba80b50ec60fde1ee8e071da6105a070c3c30eea1d8c76f939f016a2654336873906c20f747d48e8501c2458c9ab8d511939038633686bb20ba4fa4ad495950d06038466986be816b02d4201939f167602d420183f68e7b2aac17343f7a73e0fdc9c5442d8a4a39621fbcdb907ed028e0d480a287ef10b41fb40a3814617fc1e6902b13c6263c16182f8885b100c05a43f78e7202d4216866d23fa4de4652939f26d622dc39e85ff07ee356245bc72527521ce47db8449086e255239ec7250e7a3cfc46788251b7e22dc9848b469b7f53445a94d518d76318425084a522c232ea1fbc3c70bfe4a340d792a9262e2404a9983f707f21294766442d8cda47f49bc8605132a0e9c1a88d591b7e3b342d186bb20ba4a7c027901719c657ec08389490072354433486bf085a1d7c33f930503c536e683d80b49ab30e9c33691fd06a2457c7668187078e4a2a652d39f194a3dd245bc8d50f22233c43388b6994b02d42018b10977704e49cd8db90e7902d605a939f0bee2cee7ba895b8d961b2459044cf827251344f940b58bee1c949cf873f12b602d4467882d099e4e7c7ba495b8bee4e7c418cb111ee9133e9a386cb0d924b3a25dc6c9230d02d622280b485cf4bf446740b5816a12ec1e484510592575a110c2e7106102d6267895b1da20cb49cf8719016a16ac1108bad23765232110cb3b13f102d62678537194a256c76880b5065a4e7c1108ebf164e2eec53c8bb104c6147404c8d589d7f1c9439f88cf105a460c9d992d684433afc98d8b6b246e08824add39f276e4e644ad8b20a7334e7c392873d119e20b49d893ab02623b4439c85b522c219b497f845127321aea9dbd3b1194a1b2c9db4f3f8e4a3cfc8c14ed1994a133c9cf93bf278a484476892d7a5ae16ac4fc8b1ea5af27e45934ed1899e14dc9cf833b04c63b4496b85ab13f246ea96bd2d713f22ec296bc51d25ad4f169cf871927623afc91b92ef06762c3c2d58b16a46f147491b8b80a77f133c59d8ca50e7219b435d845123fa16d465d915f0106061406892ff273350249cc53b784c6395a9d9c6c90d962d2a9d8d39f24222c4636486cb16214c6e3648b88994b133c555939f242227e456985ab1595325676d8cf3054a3d42267c4450976125c65285030a764be406484cf02de17143ba87390cda15b435d8c9526fe31da267c3c3099d3bce77989f2a5af27e45dd4ebf971216ac5be4b3b8d921b2c96b8b3a89771ce425d8ebf07420f1496e877700d148c625f828487430f1416483a09d7f17dc25d4ce9858e48c436286dd098930b63b083008bef57642f0c0550d8d12ee33684bb19d2178421d844f28f219fc9bc892726d631ea2f0c4bb0cda47f467483510e720e9c35a9379273e4ec494f905d0bc2168c9c58ecd009e114c639931b08521b3c6168ebe8bc319b425d86b52762417494f91fd19d20d4439c83a726f24e7c9818ecd009e31cc4a48d51263619fc98285f70bc217d29d8cce926f210f49d885a325fe4dac50153b18cda47f439c83a706a24ec42da915ea7634e7c9c553a18e662692674c4bb19d2113c21d93790e664dac4d24d1f9a1a2aa264ec7190e86233c43e88250f12347c64e86cb15594e4e36589f899d312ec336835123fa1ce41d386b5273e4dfc9c58ecd2bf6013c06680d128121afc67486292726457c9cc938da71a3dd29ccc6bf087a19b49bc892726d614c4b0f53938cfe013c0bd935f0b4133a633684bb0d6a47f439c83a706a24e7c9c58ecd2bf60344a0486bf0d9e405c67485a3048230b4330538b95563dd2674c739097619b48fe93d106a20e9c35a939f26063b34afd80cd01a209049c594092182417435f81b50d9e36744ad8ce914b54e2e9bc843d08a21cec9b5c36726d54c0e5559210993b102c64e8ac09a3f29342058a4a96ab57ec083819689774e7c68f930308824e2c5aa84baa6074c0c8ae4b558e42275c390873f119a3fcc467882d0d962d542d48a5994b22c7c4f98b0ea60719b49cf8739074e47f46df8aab2606275a9c6d3470d961b242d48b3aa71717f499944bb8e8623347f988cf104a4e2c205938d0d9612ea9c6cb33164a359c5ad538b8e8623347f9887d0e3232f45aa5333897e51e462e92730a0a076a5aacb231662359c5aa515d8e72457268fc66d0e724cca45bc8b721e6347a675d36d051233aa9bfc6810b3e1afa2f0c60f0bc243ac4ff53738d9254da6c1c2cb1b054ce63368c4126714dae33691fd18814d5e9b69356a6cb4db47614edf8eea3b7a9b0c5a9081536fe33684a506a23b32642cc1101322d5a3d8c1fb0f6108be1178dbf041e321277dc2a31df54a6616383a0a4c34a64930535b82fe12b2049c093011e032406a9392a6b3062caa953559fe23a142cd534594a22be404c8ab4a5330d0c9a242e185c24a649344d1d8d9634729a9ce6f03690d660298358a68f1b2c3648b46a68b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12f634e866b1d3108f633884bd15e21ac45658725047a251c399854f25f204c40a18abb192610f4509939e8d6308f44a3854f1c5623e211ec23d0ce3339c35d88dd1d3112f63968754847b339c578823d0e423bbc0ae816525961cfc7658109119a3a4c3308e871fe6183c376947a847b1ccc5748ce715e21c8456584bd047a2aec523835d0272369448394ad18b64e7a25ecacb0e66251c61c8ad907a619c4573933515520b14142844f04d612f44d2467195b22b2c3648f5e862b2bb457385370a423a4a143ce991d360c5465088070d7e10ac33686c104a23a6c02d8e9926f20a1c7478671213e39dca448df7203226942388e930b1e165407a84f11d2e37d40fd965e8ce310ac6da42878d823a6c3368e9908aa11f43388375189a4da473b8287054631c2338ce990d62552473b82a3054219c2358ce990d62328440888078dd63a1a358c47d0dd61ba47438e93213e588473b8d4f19b519c6743881119410c569548e98850f0c5474c815d06ea19c400b8287100e210c3588ca125531ba480b8e928d630a8c23e86b09d771f2442984f91d761092953c34314ad0b8619c82e0a2ab038c8aa4ce585423392945cad91e3e2bba262d1b30989019e56c8067155149fe3988754a4cf017c0328ceca4cb14143704da19e0613e47854d5382ba342a3a9c6b30ea505a6224843702d220226a5cd531c82354c6a58da0a49710f450149fd8876113c6da4291aa2200e4136866c82d305a409489fd052114c62288530a0ff184483f939c82531cdc0944c498e4e312239dc43d0e7548fe25f93c29c73581c5aa436586ca38e291bc243009716ec11e804a89ab21ac3c884d505ba1bea8e7c6a118cd46ee3658b1aa35b1b2c55a518f8896024a869c6cb21a546262a8918e87bb0f748c4518f80b646b28b0c05b007144d636586a30da244d28afc6b9269145763659135a6ea4e025bfc71b0e3a2dfa896c6d1231d4456336805b18d50e1621d844f1269012e0258385092d409e6108139154128e609c8afe8a5b2d5c09c8a62814f029c08943dd8a9e38ac51c437b86c20f741bd44b98c124c5a0edc0d1097214b40ed4fcda77a41027bec3cb046a02a279fc3611c2d3bfe1aa90272b553bbe0b292cb257e065a5aacb5503313bae21f9188889b0f1c22684391ad13b5681c86bf0d8a02946604ed383560efa768d30f0d7d3afe25e80389cbf40fc01c40d9878e036270ec1ab02820782703c60b041208440f184df0be537be7038e5f1bdd381e0f981f71c3936e631f86c105a200e2054c1470151036630584bf28f2332c0d78ec701b135a66dc89608d8f35a433b8d88858b0f1416482eb0d8e488c04780ab124e268477682c499a70d6c12e8cd29b7f0b249684db985a226826acd59921e64f6a6a8c2c91c2e495497d893a8dbf0b2495286df25a133ae4a4828498830d9c6204ce98e32473a669ce171f9a0baa20bc68f09590e162e291348097090c0b285bb082e3b2c02590630ec20e124f1c16313c5279e01a89e684631dd41184c558eba315205ac0b5019532c6071910a875b02441d642c582060b12655c28524aa1312652c39f1c0d327638388bf105a46f264ac15d1ee9319e36892ea98cb0cec8c34b478b5644524f1c627191d178629a8081247d0956195841a816b024404a85f281471dd46554093816a028c12a89e30bc2024c228843d144233a447c4a33879a50a22f0c25513c6458c05a873506c217849264a21a72e15444d849e393c609548b180b5273e4e3490893470e86233c41285630a8627a61b093e884ab4574224873904aa02d245bcceb19611cf6077927e8dab1b2c3648b2e8c1b18742608eea84ab0d84a5f926726f20d8499c82550511168697590f3279d15ee09c8a7e873b0a2c1ce446b894a19b20cec14f0339105e1cf824322590e56a5696068097090c0b283950b76012c0cd4413873e1b521fbc36313d10f8e6d780390e2a11ac2d04397873e0e121cac2430b760d360b28196814702d49bc80a3035b10f451040e18e3257d2051c66d016a028c07081ad24c60d320d6c0e1035a02d21a6c5a3046a0e5a0d6c3dd1ef9038605180e126f219b405a834d29a6498c1f19163089210dc49a81ad0c1a319c1fc873726ca0e520d6c34d016a028c336926307c6458c0d643e38b4643041cf958e869b0d3405a83e3089210dc9bc893514760b4463543e3a0ba3bbc0da8fa8872f0e7c965434d816a19b40d6839f116d06b69bc87390d76112421b894281470e5c1a683c90146458c1f181ad08924de405a8437126a4a6463541ada9a60f249bc94291d860b1c1768809035a104a1cbc34d0792028c2249379016a10dc49a839705f10f8e1a683c9014611249bc80b5086e24d4aeb8397858e31aa1a6c0a322c60d34336939f0e7231840718ec326da1d0c6a8873c869b028c9bc8437016a11244a1428985123b0a051c0e126f219b405a8739082e0e5c1e48a330d760d34051823526fe417494f937902ca064c02c87bb12924bb435f8ed518ca2d1a1a6c0b50cda1ce41cb86bb0e6a0f24519841701c24de486083f7069a4a1417f83e30c1a492c0b2819287c70d3486087390d760f8c0b2855724ca064c344868324963bfc97643e387c61a9469584c10d7d0fde05a83c9060201549534397882e19b405a87390d761cd41cb916107ee50241ee8c970d06) (q (ReplayFast.packedGroup 6 0x1fdc3d387990f9200f406880c9085e268c498904b0af2496465f90ed0242004c50985b50b7612f475e8ae915da2bc48d182dd1f2a099a94ac10f1cee390c07381111dea04146af810b198a1e7c3f8879900be1f4418483051e023bc494a821d259f06ec954c3b51c954a5608883371de90cc63cf87f10f361e9c3cc805f187606fc69e9597043e087469d83311de21af48a887d11e09458678187990f920d24787810b198a017c0828d5f02223bd48b084f31b423c1432285811c1247443248e4aa2c31e64429879d047a3bc4813cd1518531af47824bf78afa3c2a414cf2b19891e861da8ef089f752b4509434982223bd4185810b198a017c0828d5f007a021c0878e7701ce2fdc78184fb18523c2423d95c70f321e6c3d0885310be1e9c41481f103d607b47858e4b1c123d7475e91a305ba085c76683489ebb042c087925d024a03242c9858b08b610845094eeb8cd63ffa614c10f1cee30a4721c1f1199307b478585811c1130a65fb8f0309f6044477a830b021633140828d5f007a021c07389c9021633140888ef518433ffc3358ecc983332dc6db4bf782223bd4185810b198a04146af803d010e043c73b80e701a20324243842920962fdc2be85850af23c2c70484fd03e227240e78ecd022a40fc8b04bf7890e0344214904b02223bd4185810b198a04146af803d010e043c73b8bf70b22382460c84f71e0a135c808861b0a6d30660f6842901ce03244e481cf1d9a045418a916097ef042c662810f1cee3c240888ef50616017c0828d5f010e039c0668f0b0c5e13f40f891eb018e06dc0dd85d326aa392a1f9c7eb01e618cc1a1822485c30f1c1b081af07e60efc1e782b505c12f4e39583d30da2470a06ec1af059203725cfc26b04da31ea5b0c33f21150b1e14182c725e2113c6394b098e620e149914aa18e5a1d4251ec4031aa10eb65cf83ad185228f455086c91aa23062550cb0918522a847a08c209613112c1d68c29078a409a1d6cc2915422d841d68c21173e1b2c7a043ad96120eb45fb8c2915422d8419c8b9f04c61c748458c6917a63bac60c40dd81ba3322637c4af0bc51b0e6378e890d8530a65cf8c29079e0f1c1d68bf707a634845e94c298e3a0eb45fb933508062d8231fc71b1eb90eb631f8e43252a18fc61483c91c2e0b24952828524460ef4285901f07594a561e4902785923df695282850a1649cc80f82fc9c87100c31f4c298c7e0f7c1648ec28c7f18fc5508b6108262f4c6148c1901322e7c58482218d960cec8c18263044130a62258b9f0c7e409c5b086cb08264c2c5e9463f932a18fa613c6111c8643cc8ab463f96c22e7c38e863f18321b342098bd30f1241b48c18b088c7f2d843658b9f0e3a30a41e5841317a628f439488df1fe603646138e1b0c220f3c8ab86cf0c7e3df46b4524f84c632b28efc0f123d53fd63b8937b23be1dc43308ff52539477e8ef8660a44f0f4c56551df82ea166287ecf211ed20a7c687506f94fa04e45e34ff592624dec397855902ea166a265caf9171a098c5a7433d9fea1b9ca3742b78bd6454a130c7ab099613d404680eb1a7a463410e8261056e0cf48024e298a0638a282ccb77067e2c5a7fbc08b244d3dee08c8f5f8baa435a777c1bb1afd3b567338c189d9714b458d423984720392763ced10bdd377e6ef826e9cdf113c73744578876024a018c03108ae36ba74ac7391d293a6e36086bf0b3e569a74bc71920de43fa74ad07b1b313a4e10886a49d1f1cb48ef4e878d964e02737c43b12c1177e36787670d7e12bc2ef4e2b8eb641644eb4d51889e0f1491882c9254a0a1491189a1124e573c96c8d511cde1b7c7f889b09beb0d841d192da869b17041a643a188060b241d082830bed0df6394837d2966420a6dfc6b325393476351833b04f643f48c14c9d8d96347464e93809b6b4cd494a90049b4b1aac68e4d598d564e126a7c34321150e7638a8711073933d6083902899b709b41358038845b08b4a5e4ccb924e0f02654cad91a46291a650c717207e04ac4dd4c9381e201ea638c1011ef53136032808d09e6438a61cc11d2366284a1afc24906be0a64adb4aef8b3a16642ab905291f31d7c1a8912f0e820bfa46ec5890d09201e40380d8908717f491893329023457487a9004900f0f1c2ff84bf19963b1c80e8ed48eab1ab4a9546b18a9e10f42288c348ce30f1495282c9089e488c4d08927065636fa2c7c7752001158e365900513de4cb22a0c71d19510e262c58593207d0c562c78589207d0a260298cf520390a1e46788cd11223fcc6ac423d81da47ba033d36d05120e22025c067050e1aec34e8af121f6233c412804b15da19ac57887210126112c57485410b4e158c30786110a864b54575404b847a2b2c39a804b0ce20f14201836105920a1438b92d91cde493a11ec06715e208f42d182870d3a1d0c4668ff3119e20b418a8ad90ce20e2e4c38ec0862b265455d8a4713e61714574428780ce2bc474c815d15961d542d182870d9e3fd47fb831515b20f3c576877507150c560338af11d3205743aa85a315961c943159075119e23344128ff30d622ba418a85630816150c9788aea8eab019c5788e95047a2bb42d38ae90d63112c18a406780ce12f62e0905080cf338425e86b30d3a019a338c67115b1019e57786d11d36019ca5582ea8ce30d44554833f1d0d) (ReplayFast.packedGroup 6 0x3c1c2648f050bce15fc38b4d8b998a004c24a8f06918b392c428d5691e0920a607380cd196e02747f18e429027004c783811108623c0c07f8cc5020239dc24ac58111963822218c57d0223004c78380d11e160444318862d1cee3c240868ef5047a3c0c24784950b0615e4218448f80263c1c23fc6f31e1908f60098f071e16148411e8f05019a033c06880131e0e18c473b86371abe043477a847f05ae123a23fc0cd019e03440098f070c6239dc31b8d5f020e33140868ef5020a23143d4879d1ffe19ac3ee423d80263c1c3188e77021a3bd406680cf01a218dc6af8107198a13bc0828423047a57b4963423d80263c1c26481050966218c3ce833b1e3504460098f071e1613bc082847f1e0620a46af81111cee041c0868cc51dea00f400b8f05099227d439e832f1b15005e428810d1dea041c66280131e0e13bc08286bd1de2005c0ead00d1025005e16b830500ca0ae49798247002e3af44dd81d5047a07dc0fd8e4b024a3822088c851010e01940098f0709de041407381f1204e02fc87187b310e242dc86e852b198a13240848f051dea1bcc0888f0ca04f21440098f0709de041485d8cc502123bd41828ef1228a21d48709026a28b04140098f0701ce14ac2648c28a17707c40098f0709de041407380d1216e21d444f852b098e13247829145281142de082900d8f3a3caa428cf0f10a23bd4084810d00ca1b5c6628e77010e004c7838105017e1e64795482988fe3c0c78588291e163c1421181011cee07c40818ef500ca004c78384ef020a039c8068ef103aa47ba806cf05020603fc0098f07201a1f74177866b27851f766628ecd0fba3af2806c42300263c1c277810528c120a60808e7703e2040c77a806500263c1c27780e710521e748f7848f8dda123a414c1011cee07c40818ef500ca004c78384ef01ce1bb478786bd1de247bc80690e1105140360808e7701fe33140828c198012571a414c10500263c1c277845a88ff11fc785929510523c1460c8cc502123bd41858305091f123c7874c1990523c1406080131e0e13bc08280e718321e643d1889b10f245b260cc1051e5520a60098f0709de041485d887510e61e743d38c191dea040c08488291abd306608280131e0e0c2c1828f0f1de240346af84c9127e3af41288c7d00b63ffc6628107216e306473b50b781a20324214848d0072412ca564fff9ffe3c6a806c10501fe331485b900d1e1942ee08280131e0e039c29584c91abe040c77a830b21754a561a4847f9abe040c23f8ef4a3471614784516180be21d4438879d017e000c03a447f80263c1c37686f31e1e3c3434092728693004c7838f0b09de0414073808708fe382403081fb069111fe0098f0701a2033c064847f1cee5a9477a86ed21771bcc7878c7d1e1942de63e8f0e93eb331401e805f1dea021c0098f0709de041407384c90e7a14ac16b88711de246840ac8e4b076a3c0223fcf0b03e2021c0098f0709de0414073847f0693217c06388710ba614ac26384c9069111fe10a81050026017c662808113ea1614330410580263c1c0828f09090211cc23f8cc51e063c340848c7d1ebb3bd4775c6ed1e1d390e6db8cc984ce3c12082c0131e0e04147868483198a331e08488db8de63bd21a4c59f1e0904160828c7d020a004c78380e706923c2c214961b0b0a38240fd88db1dea040c0868d5f1cee18c46178db700b22fda617c1bf216e194a5fbc0c9124d236e78788518026129e3768f0688eb1bb477a43498afa041623880131e0e039c8818f03021203fc083806509da11d477a8d5f1cee3c3404381050f4a1e9c1988f0f06161ecc05f8cc88663042477a806500263c1c27681071cee03fc6af81050f4a214487887a706620d246178f048693042477a81071cee03fc6af808701ce1af477883050f6607b40bd8e088663004c78384c91e0a044635e8ef10cd64bcc75e4105809e044426384c91e0a10ac08284530ae236da088ccb7030e36da082c8db1c85004e088810502163bd46af8cc5002623ac85d8eeb1d79004e1a48f0f021633140878e77020a357c0888ef50a26039c06487990f361e743d3801317ee314478483311b6e129c6639019085231f4345866d0af213ea663ccc500be021c7818da108fa42fc11e8f0d1e023bc43358ebd259e468a253ccc518a23c243228cc71e0611f478684a7098e24fc721c66b1d79331e628857d1e113146242847b1e1a31f47814bf783e207b47218f0b1c123c2423d8bf680271e6442990f1020a357c0878e770026030406181f103de07ac0f68f0b1e02392c70483b51de24c1c75e8f5d17ef164478140138f3e1fc43cd87a70f321f540858cc5021e39dc0828d5f02223bd407380131b6e06fc10e8d3b07da3bc478083b52356392a133c1b70376392c08f8c508027099c0094975a6fa0b5c247c6bd1de1099e3cc90f106923c3c0828d5f02223bd435e8ef1060a0b5c15e40139e0a570478184871e0a570478183491e1e004c01a81210246331a009c0130f3e1fc41a48f0f021633140878e77020a357c0888ef5019a123c133862b1ab6359472581b712e9123e63e8ffe84cf042c0878f091cee066c57685910c5e3c2a009c10f1cee390c8b080131e0a4a545fb401381ce144c0888ef5020a357c0878e77021633141a48f0f0b46390c1988db722c2123c2c28e090f36))) (q (ReplayFast.packedGroup 6 0x1e0472581f701820754111c66b197d075602080cd019e034431b8d5f010e041c662803d021a3bd40098f0700063c2c2778105227e0c241828f0107623bc2060c0cd019e034431b8d5f010e041c662803d021a3bd40098f0700063c2c27781051d9a3af478d913f05ba1e6c18583050f4e3c3c77892c71851005e2e980170182392c0ea8d5f037a36dc02c80410ba6005c0608e4b03aa357c0de8db70242000c51891e483ab000c02085d3018228c47258017036e040473b81b91b6e0484b0440c180263c1c0018f0b09de01041d98f01076e07f477880c11abe03fc0818101198a3bd473b90150c620fb43f8918a818301041d98f01076e3bc40018f0b03fa004c78384ef01ce030477a8109198a017c85b9678818301041db8ef101160ecc780830f00063c2c0fe80131e0e039c19682d7018233140838e770c6208fc25a40c180263c1c0018f0b09de01043898715020a01bc02f803d29ea42e47668ca11e09005e0098f0700063c2c277810501ce088c6af81d51cee041c0868cc51dea005c316823d1e123c0c06085851c120cbcab683311c950cbe01e805f010e1f64862879d0f56463478d832f01350cc60868ef5020e331408280c311c50306001823d1e063c2c0098f070c5a3c240fd85851c11005e0ea8e77021a041c1118d5f00063c2c19880c1069227d478180171e090cc607380131e0e04140018f0b09de088c6af81d51cee041c662810d1dea186401e889f113a1e743d38f1b0676026a0eac0131e0e000c78584ef01ce075211fc0031e1607c40098f070c62021c277810501ce1fac3f988790a561d9c2648f0f1e0a1af4187834910be0194781422380263c1c0018f0b09de039c0808e7703ab18c40f8861911461fcc10f41559d02392a061c0410e261c5416b81d48007004c7838003018613c427684eb1e1e3c0c7828c7d0afa16447868f091c1205540098cc71e0d055678680131e0e034406780c902aa39dc38488da83ab4c147784155998a004c783863303aa1e643cf87c90fe205548e88d65022a37f472541d5998a04147958c931abe040c65f40038082004c783800303aa3c242be85811e0638241118cc51ade411c11f42239e060104389810501ce03440678109020e128c77a8e7703da00441858f0f066255fa0eac1d50b46010438987150192013c111859d0852249a111c1071cee03fc6af804f008204140098f0701921644781816d1b6e06fc02192831e0a10ac49341d58006010408280131e0e33140ea8e770c660e3470481270b22497478180591ade1fc444585ad0ac20e440f5822287234794751438d80263c1c0ea8e770c660f3c08280e7187607b41c687d321a2411c43c87ef0f3e14ac112937319250e3611f804083ab010408280d1019a033c31b8d5f1e561e643e481d51c1208fe8e882238766392a0eac041071a08fca41400380821c4c38a810500263c1c06880cf01923c040018d5f03aa39dc0838709198a3bd4184822303ea07e47258e090b223c0c795879910a60f5468a84211e0a0adc65084c70fb9088e662803d1dea021c08280e718423c9a0eacf01020a039c10a81ef03aa33140848ef5082a0c241118f090afa160478180111c11088e0ea8cc502123bd41f6830903de000c6af810500263c1c3198087216a27842f089cc83ab07bc0018d5f010e010408280131e0e039c02f803d03aa3c2431995c70f321e7c42f87f1061e356c1db8e4a800704140098f0701ce03fc0818101198a3bd473b83ed03de07547848d7d0222000c1f941d58afa125478141118c6615ba020c10500263c1c073811108623c241118cc503aa357c08181011dea39dc31983910082123cae38f010f3e0fb40f79558872313b41c88f02891f07546af805508623c241118cc5020239dc0098f070c66040c77a8111020a039c02095c70f461bb437988791e1e3c342959215098e4d7cb0f404183aa357c0808e770446331408880131e0e0324002803f008236dc75e848f1e1e179c78188cb1c12164c2c58c388bcf07546af81011cee040c1118cc502220414073859118fa382465f91f6891f07546af80131e0e040c23a43f380be07bc85f83f283ab075406480d10222033c2f38e770e123bd41118cc5020a4df416e8ebd0cd6123a409c4eb1e09075606480d10222033c2f38e770e123bd40098f071dd604440098f0709923c1406480d1019e179c73b87091dea088c66281050d7a3bc418282d703aa0af22f3c223198a00f42188f09022204140098f070c66571c3cd879f0f461e9c3f888791ab6392c2f384c7099221422f3c10500263c1c07380cd196e02742958db709d6332223fc5911c11088e1118f0302123bd408880131e0e0344214848d11ba11fa111c0ff1abe021c0838e7702123bd42188f090222004c78380e71026131c2648f050856179cab382b70ba6392c0dd81eb0446068c08d87170b263822111c4ed00ca18cc86287d5231a1fac19b82229027004c78384ed020e39dc2188f090222041484a887510e6438443087a723da03fc6af81071cee32dc6db80e7019a027441481b70376174c2bfc7871c9510c62bf84a302123bd40098f0708623c0c3768f0f0de60cc4786457f9026357c0098f0708623c0c08880d1019e03246c58e770e123bd42bf848f0cd61f7677a8ebd0fba447449f457f898e04444098d5f0026) (q (ReplayFast.packedGroup 6 0x129c7848f07030602fc0db81111c1205b4662858304b239da2c1c1110bcd0966316847103e2335c6c087ef0fe222246b785af1e061aac3124111817e06dc78384ef094e3c24316818308e207ec0888cc504b21f242f090ed1cee00144004111894e05443078111030502fe78384ef094e3c24316860f030602fc73b816b1c12178412c81111989096623882590b063c0c312c48b1e1917860fd87c91136474430c8e4b0ba61e022c1c0f50c5a1e64443807b0d5616ba12cc0f503f6000475d8c78817f129c0c180bf042a183c0cd8111891a166205fc1f11e0e03e427784a71e1218b40c18471000605b4662805f0b0614ac26392851abe021c01e8f2b02221e641f58259017d160e0f880f910ea21dc8b0879d0fe23cac03d95772316357c1998ebd21ca3bd22bfd27923a1129e2df818288633c3422a8cc521c21e74795807500f6357c0048cbf196a2324339831f22090c168828cb484b30c0c19b83571de9060e12c8f03060a061c6628431030605c473b8e09119614dc7834431860a096478181c1198a10c478385c1094e060c73b44a7998a138c6af84d71e0a08f423e8f0d09e6108c8fc8cc501d200f4263805910aa1e9c04e81b7037637447254431860a096478184311cee232c0b88e088863060c182c2591e063c242bf8cc50b06131c25390470b263c1c2f08e7703820c1421845e782d638222f0c4ed08f6425443a90e10f3a306422d459389c6135c6af823f1e09160e12c8f0308f60704001953308563c1411f8d151abe21643bd928503a21fc473b81b71c96335c0f58f0b1d46532c783456da1863452253c79f08f635bc7958f0709c6357a12cc1c104b2581c09088b91bed09660e080590852114c30592530282070402c842908a6000c01c82590106100c2b6866d18fa3c3c12384a700060d4c06f80e31d89129e75e84c71dea3b343878d5f09c6129a2b6cf090852000c3358f0d2bf63314242856d197e2ba457685a720a22bc22b6c35301c60c7c69c425983820164214845308060964725857d030e05c40c18def198a382473b9101092a094cb0d44958f3e1eac078805f0112131c0018ebd0cda404c4758c7d1abe3bd478784e325460d4c7e88303231909660e080590852114c0018091023e00e41828e77092a3c242be81871e1633140f8814f036e182c0e88d5f2bba00f42bc858308da096450991970a7e361c3188f06892b070408f96070006070402c842908a6024408f83050b46123c01c860b03a2100caee858d0b2a3a3c12c8a13232e3eda247d5fb03350c1608f81c92c0d07060988561060a3c1c2da8f09088a1254704856f0b26331407a848f0292066c5c08a87042a16b4443888b0f921e7c8e88f2b2aee37640e0448f891e3c0c21485730ada0c147838593198a03d42da8f09088a1254704856f0c5a3c2c286904b0bc2392c8e890470f3e3cacabb8d5f1d7a023c18a8efc8bc30164048811f1155164e222857f80064afa2b7c00309024afc662449582da33142da8f09060a3c1c24080f5091e3c0c22285610b223c2c31685ad02d60594444888b170239dc5d887ef0f3e07c464995771a9e462a247c5b51e120c14783848f092a153c2da8f09060a3c1c2398455088a38242cc859d0c1e1cdc25a8cc502fe39dc319902517022ec41eb835d06f912d66b788cb208e39dc8e887811c9512562da8f09060a3c1c23984ed08aa000c9cb84951c121664313862501ca0c0c8128e7702fe331407a8c8b2a8207e47258f0103920f7c6e044958b6a3c241828f07091f123c319816b1ced123e2da8f09060a3c1c23985610b5a05b44458d6f198910c6725816b07e7474470443919a2a3c0a197c00307190c161828003065e0e3627f853c865f0cbc24f8cc508e20c140018d6d1e0615c478485611e0a0e3478585030a790e362118805047e39dc198c77b1abd0cbe29b830580060c147818501275d0c162da8f0909c6135c6af8f05060a05b4197430589ae3c1427984e30c76357c1988e7700ca16d478484c70ac238241c684791e1a39dc70481ed01d6000c0cd91b124c63af477a8045127e0b743d487a50ffa434485f830523a23c049548ef0871b108c4028d1522e23c2c42c85d30a0618a4823820b0693474472543318b6a3c2427184d71abe3c140bf832f998a08fe23d823d884613cca308f2a83ab05fc73b410589924082061c6e91e1d030618f850b2329027e169873c80831614781401789e213bc787896f1e15004e264852a8007005c6af80ff198a040c77a80031e16027c73b80131e0e041407380c100823bc2060c05f03e218c4277901523de1fc43ce82250686324a020c0171abe03fc662805f02063bd40018f0b013e39dc0f880131e0e18c427780410e261c5407393050762392c780808907da557200bc0031e16027c73b81f100263c1c31884ef020a039c060852b10ee1fc410f80c31b6e027c73b8017019a06dc0dd857e8187004c78380031e16027c73b863109de04140738043037e0304a2b809c8183005c0098f0701a2131c26494091e09027e0018f0b01a203340678637021a357c77a80c11b6e07543ec809f0186392c0fb81bd0232068204fc1d50f52033406780d10c6e357c0838cc5007a005c0098f0701ce4b1c04f8f05098e50220eac0cd019e034431b8d5f020e42dc66240c1820e043400b80031e16) (ReplayFast.packedGroup 6 0x48c78180ad1e1211cc2768513002618ac0b6817f1c12418c73b902503da03e418181110fd6376c19b8266846302b4784847309da00f4001842b1e0a077c43a8231198a57ec0bf84351cee4a142f390948463004c31580f503a6179c29541df815a3c2423995ea820b3c0c0568f0908e613b401e80130c56000c0ef842b08723c149428d5f01de04120efc5611e0602b4784847309da144c009862b0b5a221c444885310ea345478282310c36077a118cef70cc1077e28491532816131c6af80ef0a55048e0568f09007a004c315812304623314246817f2c0e05b42b08e0903be3c1c330856f0b5a221c6a4861b0f921e1c1a441df846233140b68e09024600f4b03801303be357c0bf8e7704b2406c96e86230f0e392c0dd8d3e8463048c01e82311e0e581c2258259890e1404001853a8463077c6af8123007a004c12c84c709923c1404a85070b3e08c478786e91e1a48ec7f496068463144c0018c7d1e1a1bcc77a831f01ca08c48974259815a3c242408f2b0f4621e43cf87f101d200f4009862b0a5613bc27884eb1e163c3c7828d09012a25d47258ef51ab6005c73b41df815a3c2401e80030ef23b3c26f84c71e0e3c1427581df198a03d424081d310ea21cc3ce886107e601d20efc05900065982091c03d002618ac0018115023a047c7048e4b00c202240f981231abe1de47678f0700f643b43e9887903a60766afd8cc483a700f47678f0700061de40568f09002618ac07a8481039101ee26f8f0509d611c4246848b198a3c3407a81c910ea21c43ce885f00f60c0c18294a882470474704811f1c9610a40918471091a24946624123823a382408f8e4b03e6048c0908115015a3c24009862b21da434482387ef0f3e356c73b817f198a3cac24084851e0e3c342808684815b16ec009403d807a357c0ec8e7703a2392c0f581df036e004c00180ad09c6129c0e98223a02e33120e9cf030c5603c410f87ef0fe21e740e98ebd2aee11ec28c41d3a382138cb1082ef05123bd47788da1202902b601e8d5f03b239dc0e88e4b03d602240db80130c563c1c07c821f0fde1fcc3ce8879015a3c0c03284ed23d6074c6629103192655dc0e483351d7a0d6477a41d39e0e02b478184ed007a357c0ec8e77002618ac0db80f9030e3c24239848e815b000c0569645198902b601e8d5f03b239dc0e88e4b03d6004c31581b71e0e03e410f87f310f21fbc3ce806f015a324cabb8ebd03920d6411141c9898e137c409852a815b01bc214803d1abe076473b81d11c9607ac009862b036e3c1c07c821f0fe2077c2388331090612047868f090ae2191ca99866b015a125201ec013036e18ac0e48cc5065e39dc01e8f0702e212042dd8f0882e303a479582590f3e3c2c3f889ea807b05c472581d3065e39dc0e48cc5002600f428cc6511e1100f604880e9036e18ac001803d094e3c0c23d8f2b0f361e7c3d387f1043e335c0f78f0b1e02140c4e78549096b3bc469d8ef4894f121c99f403d807a03a4263809d203a1eac78587f119ad05c61978e770392331401e80e9012e004c30281b70c56000c0cf8d5b03c61fbc3f6875f0f3a43443d38f2b013a11c42638331243a004c3228f0b02e2382408d84248663181433493e50afa440a197c237002507567838cc50902468c88141c983aa0cbc78380130392000c0c38f09036e18ac10a866106623c0c23984ed091f0e340b68e08871b07b446181110fd50cc62468591091d0cbe0018187093e05b40bf848e839303ac11b8e7683833cac074923483071fac1998224817f0c0c07240138026060c238849b093e121c6628f03017e38240e08f05047a34546af88591d9e411c0e88348838333147818f090b260cba05fc013000602fc26b838c817f060c00984871e06127c66284711e0a02fc0e481d1038102fe78281830026121c781849f198a11c405f81c99d9e070611e8d5e817f000c0c1801326f205ac73b8e4b03d6121c7818f0509e6127c66280f109363c2423881b7017e3c2c281820f01ca0c0c64540bf8ada335a009cf07094e3c2400986331cee05ac7048f07094e3c2400986331cee02fc785818308e2070478181c9094a331425a8d6f0ba6411c8e88e4b0bd63c148b8823d098e0cc20e4ce09094e3c240e081831e0e004c319935b1ced07067838013094e3c243198e770a321782009cf070306004c0b58e09038213b42758f031e0a122c04a8f0d002e236a0e0c01300b207042f08f030b0607cc72581c91ba1179e2648d5e8bc302fc785820500b23c1c0c18003085212342868cc526f203d407283032a82392c08f81c91b82360c01c4583894e3c24783818308e2000408887990b0631fc662458382fe004e2538f091e0e060c2388e7701f2004c24684a502da3c0c7868e0909da40940f6830302221fac6ed86f307d6099e6258ef48223214c3e4845b002a43b2009cf071cee03e405f8f0b094e060c2388cc50222160c6af8f2b04b2066c3d1820f10f2099c78284eb0025160e07c80030ef2131c26f8f0509d614ac43a88730f3a2184ae383f3801212ca088ccc51e0e39dc05f8f0b094e3c240c18471036e09646af81d11c9607ac75187ef21a204441f9425981f200f4795879b0f3e1e9c3f8809d264e356c26388c4822306dc66280bf1e16129c7848f0703a2392c0f58ea30fe216446b78f02817f)))) (q (q (ReplayFast.packedGroup 6 0x3c2a16bc0ed000640a2076c0ed051333140098db7013a045c70481d511c507d602d84530cd612b204ecf0705123c2419a83f3013a331447182d301da016c0fa8ef503ef0b5c8918ef083eb000ca9440ed85a6025c00181f72682465a04ec0032c8a3c1c1448f09066a0fcc0098db70086027426380ed027a1efc3e387d5111a07d4785862d0b5907d621580131b6e0adcab38e4b0ba633bca038e7703ea389478040ed9e0e0cd4215809d098e013c2b08453094a3c3437486f31e1e3bd4a4b89e31f4902767838f0309da0a24784833507e603bc0098db70086000c04e87a90f5e43843e18879027a14ac84a85610c5a39dc7858461071e03b42528f0d0de619cc18f8ef487e711cc0ec8f02866b0a247848f07002636dc02180031e0a132419a8cc507e611c4afd43f3802636dc0218f071e123c142648335198a000c94196451e050cd624081c085133c1c07780131b6e010c1448cc502ae3c14264932703821ea488190d10afa05ac78542899e0e004c6db818d1cee05ec704828901de010c19a43d18b22065a1a4c095002636dc0218f2b0382131c2cf82b70ba60cc472543358992194c93c809c8513055c782416b802636dc2c2816a83ef331475e8ef51d9a521a0acc00309be4d9c201928482af0254001808702b211c424484a3093612847818cc524ce3c1c78680f51e5613b43cc885308b6118400a86730692142c70485811e1605c473b81572329056621580131b6e05640ec857d0b0a3c2c70481fb0c961f2c82387a70f3e3cac662804f031a39dc2da89c3196d05660ac8f0709fe135c14486591ced05660ac8cc50b6a03b20acc0ef066a3c0c27680131b6e010c6b78075218a1e64429845b002a0d2470485811e1605c473b81591c9607dc0de81a082e3004c6db81bf0c6205c20accf03066a03bc0098db7008601d4276879910a6116c00a83491c12081c2c08f0b00ca021c04a800307a2142c072815782ae0c0c0ac8f0087a33c0c0098db7008603bc03a879900ca021c78783d11e020c5c0ac43d1a45611d21a4cd6f208e02540098db70006232cad684251cee3c04785838f0aca0c747ae40eda546357c077833508563c0c27680131b6e013c22984c706923c2407681731cee32dc887909481db3c0c04a8013000638242cc81970a120e3c181801103f23c043c780ec8693004c6db818d02f639dc7048cb703da04443d243358856144c78180131b6e11c423991031e12013c6aa818d0b6a114c6af8e7702f6131c65b960f1c110766238800306920cd40ec434988e2000c78583d12bf60d221e8c4710856141c00183d10b3e174c2f283f31a6e3c1a1f9c0131b6e000c28984ef07e638243d885270c62146c1c68e771abe072c94243f388e2004c2c281d525be013c22943d188e2141c00184c709ae137c7838d5f01de13bc1c68e092bf607521c6c087002636dc001811703f642c432583030f9632cc3d38cb71ced0d26662833508e2004c6db803f1c960d2426384d709be3c1c0ea8d5f01de38240de857f01390d264d1842b0006167ca818a311ada114c783805b2a96024c7ef433588e2000c2be8f0909023c1c80884d70bd6540ca654331802636dc0de81190f321e6c3ea87a70346004c6db81bd000607dc0fa8f0b1e0214243c786790969098670481ed002636dc08b8061037e03ac021808d000630ec3298c2f0f964344823862b0f4e1f043f78cb7027a04ec2638561009e127c22994cb08423c2c130878285df194c704428989fe000c1448cc5095214ea144c0131b6e03c4144879f0fe20bbc197c1b7037e0c167678d5e85df13fc001853d0c56191410f81f11e150a2607880131b6e00fc27f800300ea11c429d42598fda1f5c0bf81a283ff004c6db81b91e1207fc66282318856013c24f8d8483ff004c6db81eb1d463c1c0ff8cd71e1616448088f030ba611ec74041ff842a004c2d1819683bf03dc8c240c789fe18ac04a800303be39dc0ff8cb30606031c0fe8f01064603b60ab86c0818f021c27f8095018e03b477a812d0cf23c3c3b38f00818f13e4032817f018d077e04384f900ca004c6db800303e203ac0df91eb043e0c0c3f789c721a2081c3258e0883a7004c6db862b037a004c6db811909f2435c0bfc5d3202105ae6f98e0882471754a034105898e132422980551abd02b69bc80030de61ba477a86871e1d00f60098db7041e08141058e091cee392c0dc88c2802702b401e80130006041492b86030bf2357c0918f0303a605fc782901109ba525c7838f0b0cc2368478780ef0f0205ac7258def1c12432c08d86d32279074e0918f03015a3c24239847b04463c1a0bfc03d0006041492b8d5f002617e431584f30846074c662816d1c1205fc73b845b03da03ac1c68859293e06ec82387f11c96582c6ed878707a2082478041d3807a000c08292571abe02b40a7c23f1e1104160828f0702463c0c0568f09202e331423d81051e0e405c662803d1d9e357c02c8f2b0f321e7c3e4888b03a615840a7811d023e0d2470441d3815a3c2498c8012820b048c78180ad1e1200f400184ed08e6041443a88710f3a077c78281d31abe3cac662816d02fe382473b81ed0221074e26f8778820b048c7818105046202b4784847309da144c009862b04b2331407a81d30a56357c2638f2b2a661e7c256888b0cd6099e04985ae84b3) (q (ReplayFast.packedGroup 6 0x44782801509e63c0c2c88013277100560618f0b042a00f400a81551e0d005600a8f0f01863c2401e8c51044500f600a8f0f01363c040f780c31e123c2c0088f05011a004c6db800302e2331401f80f12b8e05643cd879f06120c3c3d387f11dea33040ab803d1abe18cc17691c11e0d05c600a8f0f01363c040618f0b042a004c0018197036a05c4187817f198106d678580651e06018423f41979e16030c10a801301f203ac07b8f071abe3bd4047812d02ff083c0cb41719e160054787851101363c040f780c31e120044782808d002636dc00187b310be1e9c3f581571abe023c02481710372392c10580e5063e3bd41f682250c66020c24f8f0682e307bc0088f05011a217c3f591eb03be3a8c3158ef51e0e127c3be415783de004c6db81bf001634f40ef821d05a63bd41f58f9a802b026c78081ef00223c1404680131b6e0c5c0ab8d5f008603ac00580150446056602f8170802b004c6db81571abe03ac04d8f01062e07bc0618f091e160044782808d002a331402f847b21c63c0c32b847e802b055c6af800b002636dc075809b1e020c5c0f780c31e123c2c10a80111e0a02340cb85911e06019423c87b31e1a1e9c86a80151a79055e0618f0b042a000c0ab847102aa3c1c28191c11d9e138c0ac415781363c0418b81ef00223c1404680131b6e055c662805f007e03c40b8d0a32b8d055e04d8f01062e030c7848f0b042a004c00183d11e0601940ab8f070a06470476784e3093e05661e6901d0a71055e0f780111e0a023400180f90c6656148f58879016706dc0e49284813702cc1118f0b0422000c05985030d4a3bc40618f0900223c1404680131b6e03c404d847b18a23c0c787859106225374704409b81e2004c6db803f1e16084400180b30a061a9477895c70f361e9c0ab8d5f037e026c69d82d31dea0c7492d41578f3243c410880030a061a94778808f238238a41698303057902ce0618f091e16004c6db80031e0e002c07c86331abe023c2b28f0f02ae331401f84812b8e1e643d186ed00aa43c443c8ef5039202cc9a6835905a63bc475e824b1ac1055e78380031e16002c6af808f0aca3c3c3748f0d094a002c0ab41559e12004c23983d11e05030e785857d02aa030c0ac800b02ae440a0accf0b02aa000c28191e882af338c6af40c381863c2a005c0131b6e06fc00540c38afa3c0c0088f050026030c6db41558afa3c0c0088f05002636dc23880c38b0234540618e088257411c32940efa6f2000c37986e91dea388478740c3a092194a00bc0df1e0e331407a805f0006030c78081f901de005c3a096791de103be78688db1e0d030e7868f070656030a008c01102b2055c6af40c78b220662039c1731989004600881591abd00460098db7002239dc0df80c700163c2c03988e51c9501ce0088e77002636dc0df800b023207ac12c81fe80233c2404a80131b6e03bc662812b1e0611ec79580111c9606f4198817f0015004607784af00e63c2c2f59011095e03bc0398f0b0bd63314784812b1e0611ec28480e91e0e002c0db8cd5208a0044704412b895e03bc0398f0b198a004c0958e4b02aa002c0db8cd5033105563268648825710bc0098db7037a07641a440ef822a03ba00fc42f0a0e412c00f8d09241606d200fc9a3012a00cc00f812b1b5d0456001964481df3c240098f0304623c1c2398f031e12004c6db8f07001603bc0de8e4b02e6382400881551e1618b408a41558bd61424822401189da004c6db80030c560454785838f0c9e190c181801103f21d8c1d58f00822b045c27681fb1d7644f443888870a56171c2d740c7895e01cc0098db7037e08c40054073998a03a47848f05002636dc662803f00e63c1c24080750f32031c4298f050a0e142c7818f0f0da2593a063cf0900e63c1c3168cc5090213bc0098db7007e01d43d188790a56131c3cc87c91be638243cf888b012a017c00194090ba64bfc06380e506064684725812501da4a7c4dd826681db33147848f070902004c6db803f00ea1e643e48df31c12031c44d88530c5a13bc0768f03095a1a741ea84610c32109c0fe8c4881db02b431240c7802636dc100820702aa39da039c00309fe01cc26b853c81831d9c787407389ae004c6db8cc5007e030403987990f92226c6f98e090c56331480885d30c1e02540098db7007e000c17d8d371e1a121c7818da121b6186478781fd101e3c02060c00305f634dc65f8cb5090e0d647818d5f018e074c725409f802636dc01f84ff0a023c149978f02813b570403a401585a63af416e8ef5012e465c18c800306a5002e00a805b013e33140058ef5013a32fc49082d303ed027633580148017027c0098db7013a045c70481d5013e0a241698cc5002a016c0098db7013a04647258091022e382400581151e0e03bc021800303823cac26384c90f3a3c142158949056e09447858ef109de05c473b80c124863c3c78081fd1fed027e00a805b002636dc04e81171c12046472582071e0e010c00191b11e1a020c0b98471094639dc78486330dd21bcc7878ef51f4a0c7c782809f06a5005604b80031d7a0054169919705ba4d0477a40159e0e03bc0098db70086026c3d490e105ae3c34076804f013a04647258091022e382400a8003010605cc23884a3091a39dc7848f030c66361c276845d03de07c43398f010aca) (ReplayFast.packedGroup 6 0x13dc0058e77002636dc26384e1007a38242c8858d1e1617bc29f862b0caa01cc72581cd1d0901ce08c81bd1ebd00f6001800100f6357c28080111e0a005c63e8f0f09ee01cc01e8f0a80e7010466280e9002636dc01f81fb071a192c72587cb037a56ba00bc041198a00040058e7700223c140098db700063c3400b8f070a0201cc704807b1abe03a404784851e1215f47078f0b098e13d40fd816b071a1f2c72587d70245023e0098db7022e4de40208cc50022000c79587990f9243b4ad681fb1e023c2c2b286be80f7138c99f4073800240642809379002636dc0208cc5007e002c73b80111e0a023400182010b224654785830309ea01cc78081fd00f604b477a8cbf01e6272203dcf0101823c2a039d3790006203ca4440179e1a00040058e77002e382410080ac802f01046628f0d0906004c6db803f01ea01d43cc87c90f3a144c9bc8001001639dc001864b23a207ec7258f0b0a1a005c6594041822a00060058e77000205cc0058e7700023c0c662804108f605dc7844041802636dc039804100223c14781800b1cee08f468a8d5f10ba1e8ca6f80f324923bd2039c073001639dc0008173220501ce0058e771e0e000403d80f500e501ee0088f051e06345442e87a3001639dc00080131b6e537c039404180023c0c0058e7700223c140098db700823c1c0b98cc5220600fc07a809c8083002c73b800100223c147818173198a05dc784823f060900560058e7700223c140098db7007e03d403a87a310f214ac26384c91bda357a000cf0300223c1421184f3000201040088f051e063824000807b1a2a11c421184f3002a004c6db811700ca023400191d12b5a392c78091931d7a011c25988630efe092c3d0407b80223c1421184f312bd00567048f0300223c140098db7198a00fc03d80151a2901ee0098db70002382408b80111e0a3c0c21184f308e2440c01e8f0b084a010650687ca807b002c8178e76802b216442e90470f4624a432540019c12000478384c71e06002c73b8003002a357c01e8cc5031a127c2cc864d299500f60088f05029e002c0208e76802b38240008f07098e00447828f0309e6002c73b80131b6e3b3c0e58e4b03e6005477a9017198a00fc079803d1e12010624d9250807b11ec03a81110f3100569248ece8003131c0098db7022e00447828f03084601940058e77011a000c2648d5f00aa37b49b38529036e392c0f9801501ea03ec6628ef5031a0bb417a8f091de23af4000824b23fd00560f980131b6e045c781800b1cee004478280150f9643443eb8c4d03460c0c2ea8f0b040a18dc2888f0f06160c4477a82ed1de100560f980130c9636da005c03d0016357c03d801500be450200ac015007a3c1c31880f900223c1427a81f1011a004c6db809b21c61ecc8f590dd036e06e4725808f0082027a047c03d1e0e03e40088f05002a13d40f8808d002636dc214808f013f50c4704408f800600f40058d5f00aa02bc169808f024a3a1401c81b3076a091c15c8ef0813700f40058d5f00aa01ec047809b1c1202cc02080bb1e1e0c2c04f8ef4808300f47838f03017e440c2398040817f0044782842321c200f41ea8f06817710a48ea87330b1a30d2059c03d0016357c02a808f002a3c1c31880f903e2183c00880131b6e000c3f7821f044a06dc0dc8337015e495c7258ef505da0bd40928e85019650542f7409b860600f400a8f070c6203e40f8800301363bd405990d10fde42ba059c0130ca636da04fc303007a002c6af805500060c5c1888f011de24d3417684e507f20d5204dc0131b6e045c00a803d1e0e18c407c81f1066e08943f790d1084901ee0598f0308e200f40058d5f002a3c1c31881f100223c1404680131b6e000c2468cc500be026c03d809e816711c401e800b1abe0054783863101f207c40088f050006108c05d8f0907aa216487087f110ea02cc75140bb88e200f40058d5f002a3c1c31880f903e2000c25184a108621fbc43a80b3043d027e0db9284808305ec784403d802a07c40098db7007a0104704865321a2411c3f7879f013e0c0c05d821d07d6405c662815523e1027e00a80411c12004c6db8117018611c40088f0509ea07c404690b1039e03c477a95fd198901060618471007a0044782801509ea07c40469017198a017c07881571c96024410380411e1a027c784858502e23c0c2e984231d0a05648ef8c4d0c564384231866f0d761d24a018536813f03c402f80111e0a005427a81f1011a000c317809f017e477a0b8c5851e06405c0ab8e4b02e2004478280c3202e3314078805f08e200f400a84f503e202348ef87b30c5621847f184c70a6d05c610381598122000c18180e50a0a3c3c18b83110f423c02020c48508fa01047844157998a03c40098db700be00f40088f05002a13d40f8808d0baa48e467790c50faa46343f58303043a0fac0aac333247a3bd2061c0c31e120554725809102ae081c0ac817b198905660088f05002a004c6db800300be00fc07880750f32214c3e8830301ca14041c84157802636dc7048157198a00fc078807522b21e620abc0c31e12126c0088f0504c2357c27185bb0a6d05560618f09002a004478280131b6e17547408cef198a1f64868817b05dd030e01e801503e2004c6db862f0446026e01f95c721de359201ec013065e36da00acf0b0186))) (q (q (ReplayFast.packedGroup 6 0x22ea0abc59922961a046414155990a0264ad8414f96362d5c765863e825f1544970412d80b619b2094c6010475048e7308eef1d3104568378b6e820b1d841dc83bd06d2565207dc603256d03d6366878881e742648918c8081df0f84a1540ed85964332074c93b2441038e227843b078e03640d78927114208dc83583bf1dda381c35240cb9a564a92063c71b0e3a2d9a061c5b320a1030693b82b6817f1ce48e580928177097463440b38882024a057c28504d609b4aed84c3007102b61cf9236813b1514143409b875e17ca03cc6e3220d01de39188a50cf500f65c8807900ee0e8c01e8b531436026c51e8c0e813701dc3648afb01362f9c1a1871d115e22fc3aa922917fd026e670807680f32f0c04e8e37007a2d4c04d83c900ee01e41d28001013f3f9464682f8813b01dc04d87730e5a0e943a9409b97862bec5f3834307a62e4403b920506ba09741f7954b1092307471b883b12d101e65e18e37190e01dc1d2800080ef307c57d86ab183e01e4049825d00ee2f0c9c28b9080f3307c03b8bc3007a2d4c5c88079011f4e1403dc25d074101e62208fdc80ef307c01e8b5300eb3cfc1e789871aa500f603a803d08262f9a01ec03d00eb2f0c3658afb1722010638e82f0807b2bec01e833f00822e44039c6cb0e3a098c408407185a61ae461f866d22ba3ad436782bb0d81010634e86ad00062ffa01ec6cb192a307a01dc3d3238500b619f833b1571005e00b90c90cda002c001847106ea04a4000937900e201cc0ae8e7d075a19d4020803d005a35ac6278d75214a01d485e80390f3200ec03c402d802e19b49bc800b219201cc0ae800300020eb433a802d00ee33b2016c073002e000400190c902ba0eb433a866d26f20dd4238802d1e6601de0b480758e6e094c922903e80e701c400b800106ea002c2388cf7007a01046bf802d1e7901c600580170cda4de4094873700a627c484c826f126a40fc1cc85870b1a47042564041802e4324336937904a205a201ec165002e002c65f866d26f204a439b8399072627c41b1826f2486015c0c9402da3b23c6a00bd379002e19b4127856b2101005e940866c801719b49bc800b1012005c012c2510d81005e005880904a201dc8648017065601c200bc017088210dc0058cdb1012111424685bf00ee432412e806f0006419401281790b3200b430786cf0e4200f44ad8aab09b209ec157403d9c22455a016c5990c1e1b3c70883ad26621c9c8ab4025802e002c4048077088a000c21b8e110102110466d9367091a127c2df90c9004a4cc41d682510d9e01c439394d3082a05cc2cc860f22ad009612886cf00e2038ca698c55082a418c0b985990c1e27fc76c8f392109005e03b8081088210dc0058cdb26ce20241288247088a123424f85bf2192013400193c3292e142c4a191e3074e0104016875f0ec2005c15b8cca802f0d442cc865f02da05cc012803d075a498400b40259b9e4cf46bf8f3d1ea64a6c012403d97b23b64a5c402d8a16478c4d040178cea3d2a005c00300ee4324220844500161234251803502be323c8198ed1056e137438985092812540c8be828d0eee4adc629400b888a110403b90c9091a00b40af8081191e002c0a08c53078a3b4428494090c4e263c07282c305f9002e24684a302be40cc3898c8f0ab600d409782b71da1000e2de872f0006002c00ac15f2065002e00592c91f0d002e001872f0b7a432400585990b3a155c22095671da1002e2de905102f2000c2de929d0e5e002c22084ad0a0614f40648aef1012162c009d03f0cd9002e00185bd095a432494e8441181a4994732855720221afa001c5bd234e1d7439780030016482c95d85570bde0c4c092903f137500466678ce51a31002e234846708823182001c46508ce16f4397929d0b22162433680030c52034c27d8205091a0652001d1a70eba1624a93872f0cda0c5423284491349000600080151e1500060008003090e3c1c0088f05002613246af8055098e002c73b85291c96010466280f5002e17540764013808233140018471002636dc01f8001090e3c1c07a80750f4621e40088f0509d6122c78680171e12002c73b852b0c5a3c2c10280ee802f000c2448000802b010400080130b2215f40cc4003802636dc0208cc500be00040058e7700223c140468003002e31f478784f7007a3c1c07a80150afa16147858e0902d6045c0fd87cb21a247ec93a8ff70f4e0c0c1858f011de23bd4200834f05a60bb49638d5e802b01ec039803d1e0e00447828001002e31f478784f7085201046628f090902023c785862d17f2005483d8104811f01040008013018d01ee0398041198a00f478380f500223c14000801718fa3c3c27b80131b6e00fc263807b1e12120403a87a310f214ac31680c71e1501ee0208cc51e0e03d40088f0509ee004c6db805f0002002c73b808d000615f42c28f0b1c1205ac08b81fb21a247ec93a8ff706060c2c7808ef11dea10043c7834f27763be2039c073007a004481c801300e6180c315803d1e0e00447828001002e31f478784f7001639dc6db805500f606dc0ee81cb0c9e392c7bd8f0a80f718ac0208cc5001639dc7fc8015078a12043b1865b1e1101ce0398001085211b490640738002005c008923b24be4dfa01ec0010006140429d8003000201ec6af850100223c1400b8c7d1e1e) (ReplayFast.packedGroup 6 0x4de40d940e9aa0203a2177c841193d0b861d1834c83b7180c0ed42d7878e3872165c6cd09a504860908c5a801f1b7400742c38e660f8a15ec40f06950ade2d4912a855f03546c142918d923192144c6c9279d099e36695ee848b1b2c9584031aa2204b49d08daf06c200c210dc6cb2159058619688fe8097058402583cf1bea01b20b0c16104ce2b620b0d22700970a24576806d19c22b640258acb15761c744a38945266a2aa40b086c9147a2b9a0b0c71d115e46e43499463107223c410d81fe80970a240368ce1048a170439783a302ca0584a858757009608549658eab09322bba025cabb0e3a2b6499a8aa9048a251c025928b0466032a144c06d0512338456c428980da09143158abb036e54d483d895d15962ba4307861b06ba50d4a1c8cff15d6145c07b88f10a8a230c44890c70bb10a1e3ae83dc848b0a1c036829115961cc41338ad9148e0a24576821906c20e8c0b2816125b6425c828804b048a0f3c577868925150a461488ae904ce2b64523828915da0864036872f0b66153c65493d50c1e21242cd883b02a24b9455d429184ce2b64523828915da08649ea8847105a27cc55d428984ce2b64523806d2a6a2b2c9138abb06ba0a2457489f31b460a36415882d1fe6211c84442899576099c56c806d2a6a489c56585cf0ee218041448e712756085441586631fe64e42144c60100da173c89942878b8201b2133cce100d90986a23875d2c0508fea2886c080db08fc578806d04ba024a036cabb15e208fc573806d04971b2412c419b86c202bc3da406d95e205745658fab1e2e20ac4168837108e2bc40ae824b15b2489c2d18af115961c9412583a715b20dfc1f783f102a20cb410a819b19c648b403642598e3238aa125caf1047e024c12e8ae70e32016c1258a47039a2aa413595db19d5092e578824b0d3a08fc5738719080626549e18c6f15d9092e578823f1576024c12e8413270a2b2a11fcaf1047e2aec12583c90806291c2258ae91f2a163c576424b95762bc438c8aa90d96092c34e815d1596579c336424b9a1a2bc211fcaf1047e347c11f8aa915b22bc438c815d244e4cd211fc947147908c6392908b07a60974118423d97ba0cfc5a2423b8d96100c5a24231a73e424a111c3c7077105260a48223175a2b2c364869d136626bc38e93ad115e2ed445f88f10d662ecc3688d2d1c16399c37b85230a2a0c240fe834324e1088e34e8acb136a088c3598bb30da208c458f8ce10ce108c638e915c8447088c539869d176a43ec467882d104a08c412e918f1e5e2eba118ca7306e604e42258bae84472b2c34e8403163e0cec039421f8e42074a0a4cacb0292112c5d78223043e100c58f86cb04c6102474b8bb4843f26d45398139044a087a111c14908962ebc11182311e8229ca118cacb02922e841118343078e100c5d089b508761c74096866d124e448c8b483b882932b2c5d686c9046229cc11d8131029218fc5d7423b975a2b2c1188a730d921c744578847117e4eb45da823b0d462ecc39691091762148411e9363174108f65d686c90686517437c82150d9e50cc74d423b975a1b2445788bf04762844a3683a50a2637c45d0423b975a1b245d885370a42461c7cb8343074a2e82118cbad0d921c744578847046204c409c8baf04764eb45da423b8eb216dc5d09165176108c65d686c90e3a1e248368fcb06e5089638e8cbd04c63952111c9b50d96087e51e8b1e8403057487d41ff86ba3b0467f90a720c213f40f8827c83f32f3c1e98bf283ef006c4cf81dda54a0e841428a3d015e525a0ecc1d52b7a006a0eac1dd03b22e6c5c486c900360f1495282850592495436781d501c22e7439681f706c2426c7e094f283ef07645cd801b03ba07dc14283c5133e1b7c1b485f70856336a0eacb7707a607520fbc4030035077e359911483bb006c4cf8a3c83b307643518ac283b32ddc0ec8d671c1607560ea8b6a83b323d43c8801b133e07645c08c67147a2e220ecc1d9007a3fcc38d8441239a2e220eccb7703b22dac6b381dd088a2e020eec8f50f22319c2258b8883b32ddc561943703ab006c0e0c3cf1e7d01c639586d103a9006e0ec81c1173641640ee8b8100362e7458b8ac306a21a8c03841dd83b22ddc0e08b9b00362e7458b86a10e4e1b447e681d5079e37d45b541c183b22ddc00d8b9d0e5a2c5c359866d1a4a09740e08441088a2e2401e86cd0e36394c45781cd103e23c45368fe1056a1b1436094090d9e3b045b582e1158507065c081c1162e07645bb833f00362e74359872d133e2b0c33683511d6a4a2461f82bf29121b3c8ae41d9803633845ce41d587a63f320e9c73f119e235440d8791039f3f8487a904083930974059401b962e1c6400d8a6d03922e24049825d0399072658b87390882112c6cc81c880372c5c00d8b8908823a540e4d21322dd006e39084c7039e1b0436781c917023a5400d41c9898e024c02d866b162e1b340e441cf902e024a0e6c2f321be0bda0e4cac304de093c98986a7173507063568ac2837b1d7c3ae8efe836b1c7436588e0836702bc1d041a38cd648fa0ccc2d107ed01b60368ad8832f10ec14841939b9a1d3c6f0418da272463a0bfc6d12ba505de3638d9680071ae400141738c2245420b8c6b3154105ae3ad92ef109e144c1fa8215240505a6a69919c82b31bd49c788c10e02)) (q (ReplayFast.packedGroup 6 0x1f9c207812700a606d44b64053824e014c499838b024e014c06e81cb12fd03760de877100a6049ca9a85cf12d624cc1a181bd17a605c425b40538716021c045838f03520a9c10a821912ae014c22d87e480a724f41c58089010e014c4a892af126d014e0de85cf0ee20e2c0298089010e1804331860f126e0f3487480dc879b30dc0988410854f0cfc1c5916b0112021c3f081c2835306f41c781a904ba098c4c4954b0cda12dc34e8070835306a419c808701160b7c40f884b071e0a9c4c4438f8716049c0de80870116091441087e7252e06a4a9a801a8717014c4888053081e245c38e812708ba243a0e5d29704321f9c426945c824f072c21181bd081e0224046838b071e27945138427007a049c3f187df107641cc2ed85dd1946183c382870d0e5e16cc886859b138a0544971412783960e3c211838b084e00f40de8089010e289c2e481c50262014c042808d0862176c651860f241e1cbc2cb81270b36167c2148e85079a1b62218c1cb071e0e2c21181f70e3a109c01e9073089647345074427944e02240468087252222643f492af03ed0e3e0de877100a602141e2900105920e84952929d1efa066c3408d268717014c0e58923084e225c1c7838a884f06f43b8842300a62474044808d2522246c204c601256d0e2e0298915081e245c47b838a871f54d40de41cb884606f4029840f011618ac1c78917123a0f1430881cb122a0d841648e170d8612321e6c05507990e3e2118089011a0e3c94b87df20e64b344cc87e320da108c02980851aa202142fb825d1f56066c4e0438f878a108c0de8053081e0214044808d010e262c4ee92cd112a226443587e9255e27642e484870c0e00cc1c7929886cb17e476b41d7811a021c96041bd837a103c4f6805312560224043808b03ae260c36582451042207c3f381c5252e04c451b93d31ca6288a0ebc423037b014c495840f13da02240438a2d037a4a5c51b81c50262075c97c8a2283af014c4958089010e10c40dec40f13da0224046808701161f943ef881f20e6091494889831446119c1fb8a3681bb18049d285c52a5a3b3c80886630bd21b62029c05301ba28b420789ed0806260c0de881920e60224046845d0e0617720dec0530806260c207846113d903762078053037a03744c141bd80a6269c029840f13da06a638e845c80a7103c23180530936100c0d4897f138a07dc1e9835d1d06255a0d4c403093606a402981d712f627044cc81bd06ba3a0c4a941d783960224046896b092a26220e5c3d30112023496690f91c3506f61e989c080a7014c1b283b5037a19241d185c11f7d06f6046808708ea014c1b283b508120b3c24d8403078e02340eb81cb0ec606f41d18f791d220fb47a643658112021c1b283a31a890d961b283610e6246cc02982d1010a00e42048049200d0d9620481ab06c9102602982d1010a0d8439891b3295a11a2029c40303520e8c1b083c7077e06ac046808701163cd46b58e8903963cec029805501163b240468f35010e35ac23f848312fe10240fb405381160d8439891b3010e35ac04280530072093ca8541a983521cc41d1849e8353100c403849b010a06a4213803d12fe271438d93b3067e4272213c4a112ce25c438e8426835306bc94683c7097206a44fb44a1811a021c04584a10d960914410886d25863f3c4c944a1810e022c22d449b880625b44f2849b13ba201c4e986cd1972262a24dc9e50806126c4b6449f86c20f1c0428089011a021c2ff8caf035e0f9c1f28e5b1a8a0efc260863705a2014463d449b931602240468495836a225c966448f8116206c122448d87463cea244c2631281121e97a89d2890738f479b447f89b64ab223ac3a31aed11a60a38038884f109c97a4467811202349664463878e52c2230c0870116091222ec08701160914365900288b7207c122442584c62542207c40f084a10e62dc8a2a884b269c1e184251256103c3ba8089011a021c3b18edf0c0228b45119291111e4aba218d2af134d10964ca840f881e109467089a7145a022404692cd0c22224c44b906d11ee104c4e587290ed21b3c95289832306258a212cce1146d103e670840f1256100c207892b134e260c2128962884f21b49c34425810e0884ae189ca881f269c04480870e3a108c4c1842511c2369c436840f144510963658982884748c40d9440f811a0b2c2258a148813098c4ab44018cee0d7a1fcd29712210fde1e2907b25f2564c225843d02860fce9bc8cdb263e00e21f1c5992436166a102c2051ce50f76893830087ab0f4c75043d1a6f200e215ec2bd08350f3601c89272b490e9604a8ebe87331b048a786c48727112421b893508d21ad47018dae87233444791829f1ed50e3e129825126a6416a1c6c0cf22510dfe7f28c891a664a3a1bec5571fe10d8e2a7859d2302166a093c55b0b36049c38b4359a28603ba1aac5550aa6336c8c74227844e317c152829f1b590d4e3fd88ea869f4cec558434d86ba50941e9943905320df21a5d22313423fb436043498a4a510a19ac72d28c90cce94c803886631c1c0ae873e865f1c9418a431d868612ea18ad06d10fa3eac4f7873e86271c6426392f701260c468368f62861f41b443e917906d90c16365804085f71acc01842f78c224c9217acde9241907fe45788f1108e1e2441d83d3213a0fc41a381fe8367) (ReplayFast.packedGroup 6 0x2dca0b3cb73166212945f58ba30e4a12845eb86a90e7e233c4168166894b2b74359872d09422f5c4ed812d09460bbc34c929d23e600f45b9830b147a2cc2251cd010d291286250800317d51286059825d17462b74355938516e5127e56e866f17d61aec8b988cf105a3f2c1b6449ba0ee1c344344011a26e2d8a004c009002112565d98a89170630046048e2d17b5006621e80190cd9123e0969122891b0f141649255050a28f47e084c4891316ac01e448784da109e2278092883b1074213448384ba1b2c23fc15d04b10c3e0ae8c9d061e1b3c40e81c483ff300c5c28bfd02721b2498584130291014e02981fe88eb014c8ff446980a6477a233c05323d5119602987c482a7014c0a9446180a6561213ec05304f9117602990b088b7014c8c6443180a6438a213c0530f7110960298784881f132c207851d0823012c1318b84881f14745a240178d6a005a0e2c1c50d810fe693992650a0a34dc885409f990e027a11fc5210d9639343de808d0d9e207c12e823e86231e24188808c852f14c4925857484af0a5c7f2825714310dc609c919b06e10f3639785590b390e3e2ac84651cc90e2e8a18d4c86630f0c94483b886171c74356852505cf0cecabd42df895e4f0a162cb5114be0a9e09c9118848b09748b14223811a30920eac33f0ac5072e2209408838b0ad492741b3964a297c9c28919027209745a8843f0125060e3518e8682f74e0c9ae8b3282db04e47234111a3ba3dc205cc3c5035101f63658219285d007e19d911b2b150026004829f05563ca2004cefb1ee100166718d7f2bf60334073810b0212041c7cb8f53017201f4088818702da072c0298e991c3e07b40308f9d0c6635fc00281b702461e1c00f85d31f2213ac26480090fda1ecc19b8dda801321843d384b1001242aa002c1ed1b0e230c0029112822357ec03e80b9020e3a64084810b19c635fc6e781d5253634f43d490d10222194c70f41119afe373c69e87ab0fe23e5c0bd8f9d1d4607c42c88fa081733e24afd810b1f2e13b40838e9902123d4c0738ce300fa06cc7ce863308e6012c05c816d1c3e40940f68111030502e674c86331ea635fc6e781d5253634f43d587f1068602e20d9c0532bf601f40858f9709da01940838e9902123d4c0738ce31afe05ec0c38e1f1b9e07b40e28fa103aa06cc93d8d3d07d60fb41ba87a51efe217c67d830b1f4507567a98d7f03970b4c16e93c722463b720e2c1ed0c6230ba0d9cce3030e35fc99e899d1b9d049e5e68b031a3a2d72071ca39158d02be3989328811b1484364866d0d3a178c879938e81170d6c11140899b46334c8d440878e361d6a042c33b102101d65c68a7101322c6a029c053010a233c100807501120214045808711e23b0436792a51265022e03a8089010a211c69a4089927a021e0298085119e4ba2042c12700a60804042825d010e014c049807507d60b12042c82d010a0224045808d010e06cc21e8caa8117265c7d589bc8113049c1008052810b022c0438085011202bc046c2df010d0226046808911224a442b08127105a014c0718fab04022702045c1270489021e40d8075010e022c0e281d5039625dc212899683970974029809303960a9a122d39f21f6014a0eac81b00ea014c043808b231e09740e2c245024e20b402989671f560db4198896a824f0b9c0e281270fc201d41f583f703aa41ec1fc42e7838a206c03a8087011609144b342e5924e4c7401c41c585ce0b940298127012620b440d825d1f5644344dc81c512d50b9e225812685cb20b409382e1874209741b6835b089606f60d987b4824f021409381bd05c228f450342e1824e02340448891252206f416f81b314110b7e0428a3c837b06f412e82df03960b8216fc81b00ea021c045897705be0ce44a842e192e20a9e4b3808d01122244948897b0fc2021c9578807121d06f644887e100a602240468087012606f40e5c087091e01d2093c8d9109e014c26381cb024e024c046808911224a44416881b0fc201d4043825d038a25ec4b38fab255e0dcc4b58e27121d049e26382a704ba049a153c09300a5049e263882d0fc20a9c1708fab0806049a170c891010a02bc07142a7898e02140cd41d782ba092a0e5c4c7105a206c0298085012609740e28977132e3eac0cd89bc838b021c04595fe81bb00a4773407580a603740e293a30e7e1aa403a869d025a19b40258e7d08820e646559122838b1c84029407580a61c84029807501ba4e8c83a873f0d52012c22289510b4e0f0c76f8956824f02240438915255e26f2071c089011a038a06ec0dd024e233c4338085038a28f41d095db1326336c0eb84371321071609388cf105a021451e83a1015e09748eb87b483530b2451e8f7c824f022402988cf11221f840468087024e25ac0d48093231e06f64b38977255e4a44487880712f506a6467882d04ba3eac4b341278d960b9c02940e3932e4a444cc40dd882601d64c5807512da1b2c043808b01c6233c40d848905c901d606e807500a5038e029820101bb262c4d68053010a02240468087011603744b686cb065e1f8c40e889305ca0974049918f13b24abc948891701c6277206ec9ad00a60214338831313a5014e029840f1282014c207898b01ba26b4093896d010e088206ec1bd0716022404380dd038a04c40e1821505c1037620780531316))))) (q (q (q (ReplayFast.packedGroup 6 0x4f0a029c66f12ca014c36491ad147a2be2029cad702a6014a0c1c6cf02d734143604053958e014c57241538e3a2b1a070c6a10d520eb2025c6eb0dde038201dc3cf033e1e32015c02b007610e4143802b0076060c5ed804b07a6054a025c183007600ac0258153aa6a2eca025c18317b6012c600832913f600ec315802b0e721ca40b58a89027227cc738882b106620b410b8ff31106211c888876d0ed60fbc6028617273a054c44485ae82d70ca401d802b12ba183c199404b80561cbc015803b0b86560434e86010652060c38e804b068605ac364844b17f50ca60c18b83050f00ec6df802a807700ec0c1832914020dec01582871a5d12562e480ae86f7060c1948c0100762e0c5bf804b06f62d0c3658263067640148d482b515120f1c8668ec286f700ac01d83a3065212541bd83c5116e542a24ac26b005600ec1d1832906c253b2194c02b007605263598c30807700ac670802b0652552c12e803b029229fc4e8849503be2dc48d486cb0d922cb43388bd4892b1cb4358414980762dc438e8ba1065200acaa5825d10de1b2c2018b2c80770524194804b0e5200ac396834300761b3c243c6b30945104683c86e721150f2e8e186cf09450cce1a6804a865300ac0c18bb306521dcc5ed833300561dcc0c18bb317b60f4c600871b266a2d0c201804b06861252194c02b19c2060c5d98bdb06520cce2258bfb0d9208ec5c1432983062ecc5ed83d31812300438d93351686012c1a18c9b092a0d345198f66852f180414b418383060c4633782b9a6f20f1420181a881734de405c41838cde00ac15c87270da2012c89a81831bee22f47f987690c1e3ab45bf42b98572012c01586d107d619bc1a1943706a20f3c1e98b1f0e620e8c64b8f5526da0ca4761430f8da24d4215cc2b916e22cb438e913500950ae6670802a83ff0d6c8de406da1ba0ae2015c1ff005601b416cc20105b2233a17bce8721ea32b216cc71927690b1e131830e80db07fc015937900da09740f3c093084e02fc1c2819918d501b60ff806d0056079c390804b0402236442788cf105a0db41ad8413165a1a4446882710de101b601581e703fe121c10088cd1fe6233c4169379078a52fc036825d04d6136a036c48726f201b20f3c1ff0056080443e8719062101b60498457058e0cca015c02b03fe05249c986ab00d900ae0ff802b02921c9438c81e7273e1cfc46688d910fa3fcc188823d9ace03da0f3c3eb04ba012c355958b270a236472882d8805701b40ff81490d56562c11e81e716e22cb49c2891904ba04c4049918f005615ec17b41e7919e2094416887d03fe4de438c8311270a246412e81310126463c1d08b3d14b20f2c4ca860b046a2d040f3840b014a137c59f8cb1129d0c465879379147a4bdc5be423d8d964e9a0ffc1ff170908ee38e946300a507fe1888a8b080607fc11e8b4508220c44545823b03fe2f7438e875b266a401441a83cf056a022c1b6441184c601b2188c3110e3a07fc5ee804b082213b44738c0a882310441d08b4489db10445a28311140a0974136826b23521cec601441186221c740ff8bdd067e10448d48c6909ea300a188c4ed0d962d120ffc1ff168a1b2c5c28fcf103e0c442798bb4862307fc5a28b8514760ad4927804a83ff13bc1888c0b15164f9c8c8860103fd0c462778a8b170a0c446018139170a13b4209930b17690c468868bb5170a1c7418884f588962ff2277c995181608ec5c2871d0826100c5da8b4506222ff44038c07036a1ca444b8c2709dd13ce020806c89df112c60144ed940a1b2451e8bfc891f1ce405f86bb091d13ae1b3931c89c302441e38093069610ec16883b512c1136e1b6835b18d512262d4848889a728f40de44c9997a2c4a263ccbd1645131656b8af906231b2418844b9a412012a25bc6c9188512d602181ed13390c7e8f98c74833b3fec0ce4255863e0952258c0051f01103e50192fe851319b434e833f0d960b4c14484b1265a22bc3de92ef117e207c0e7840f0da20eb2207d163081d12c638e8e11088a2e12144c66d0d3a1b2c9bc84b10dfe1c747088b8d087a114428e8fe7117e219c1448267095e29c435f86cf18b20f3c0b344b18cda1a7419f86cb05a622bc3de9495117e207c26581ce895317242e8908e894f4264336445d83f61172252d39b238512860088ab8829305245b2427dabb60b2436289f1211d03de7608cff09fa0f4c1ae884f106a1e541f783f11f56418407b81f104f9123635691f4883b1b340204341a306350c88b430985ee2f7c364808f03be32545f542f7894a07120efc08f07460c245f4808f05ee0a2c047836106122fa44ed81de85ef542c04741c59662023c17b8beb0402057446788d510361e4456e8e870d9e07145b942f7811e0c245f486b313b62cc485486cb0e6a0d8433693c3025a3ad415f91230d2a544c367961b02e21d7c3b883b91f8200f41e782f717c90c26368830916622b7485491348613023c1b0830917d61cc44ed848c8613023c1ba89d50402354c46a83cf0f220d841848e1716610c2674e81fd0d9605fc8db8309068213bc20e83da811f023c5f484a117ae129c5ef86c9239e1e447e78b72894f023c5f484a516622e8c56e8d1d16e512964ed8a3c893f2e8c5b9835d0942023c5f48739093d059e1e38d68811f12945f58ba309422f5c3548167011e) (q (ReplayFast.packedGroup 6 0x4cc38e80fd031a2b4445788bf02e2287c5e5418d81e601e4a9a914702db03cc09980fd047504ce079806b00f22e643b895350b9e2da4560834302e22f4c5cb40f381e62b7c079807900d62fc4a9a8ba516ea173c3b8817117de3474599835d150203f46d18409061103f603c80fd0266173ca9a877101e605c40bd86cb164a2ccc5e98b5a826701ac3658b5c81fb01ac03c80fd0ee228bc3648a3d182903f6035807901f603f43648c1481fb01e42e783c501e605c48a681a880d7063403581b304020b6452f81c1026501ae100887d01fa1c640358a1706c2134c65e8b5080d705740b6806a8367057403580fd01e62a04184816d977605b42d4825d016600aa0c6c06b01fa03cc0c68a81093e2e9409c93891231063603580fd031a06cc53b8bc1164a3e342d486cb005607248d441b380d603f411d835d0d961b8c162418d81e64de403580fd0e4206341e98f1d14ee3e342d48671005639f4655418d82664e8c39f939f02a609747d58ad082671c6446788cd11b222bc7f9884f19a23b8a035c72101e62dd40998b6907a601ac56041339336325436586c9162a28f45c340fd88961c8407e82670e7e21f438c92f7170d03f622580fd012609741358133026b099c125413380f2282c2e2829681fb112c049825d04ce0dec12c40978d721cc47b2408f91f622c203cc1b3011e01e458081f7012e3eac8c1825d07422d6204bc0f317da20b4423930d11a101e6111808f00f206cc079818d012e2b7c1828b33017203cc4ef82fa812f0d7438e872901e608641e9905700fa42cc11d8d231e3e311c41781350266212442588450c261854031824904ba20ec7f992e51d8211d436b86e70dca1174b4180e7053603f404b823f078a0bfc18082c106ad08feaa58b5a831b1ca40798b7515820f4c1a1891323862e5c367872f090d023e11181b301e62da45d28bc915a24594423884b105a20943c8808f1e5e2f02047c44505c200ac2468b2480f3088c0d980f300f2023c5b48ba517922f347ca91651782211c674882d0d960b84592408f80f2088c0d9830f01e6023c5f6823f03ed023eac588d9109e03cc047916516e9023e35580f31f2a08fc0c6808e861f01e4079822317e22e646128219068645941a08e2d108e2d7460d882d05c101e611181b301e601e45ba8bf1174a2fb47ca808f05e3099c0c6407995a22c0c6d58b0107a6086403c8f60847f1c9418a88491a81088e0798a81036629dc5358a99149a353c11f825d0742297a0d9c1b31532088c79f8a5f149a08fe535871d01e62a0411f8a8f08820c2c0154223879e06cc535871d01e62a04111933514bd088e48f8222836703cc0d9836105e20c3c4ef84d316650c3e0d982f1061e2d645148222861f0c3c38e81b305e20d8419995e909a50cce10c80f316ba37d41e78f1f1ec22d6c1bd84410d662abc1a8817b278600ac35690110a4a3db2187c1b305e20d844cd84d316290bc607982f1173207dc5ba821900fa381438d884b171e1e44222802b23ea1a7424a42f181e61c7419986cb115e22fc178830f17da1ae4015830b15bd0c3e34e86cb00fa0c3c8e2433397e201f461242f18d961c7424a82f100fa00f409c80af0b46126a178c0f31e82077a0d9c1b32bd2088e1b084d2836703cc38c81b314d607dc58a807d16e906ce16c8b5914be3e548868b5081e7104c67080f317322f346d581b316ba1b2c1788b028367338407981b3182a1b245cc8bcd06ba2a6c6d5878920da0ccc09c8c1b06da09748cf82228667338407981b3182a1b245cc930b179906ce67080f3145e28f2079c0f30e420ccc4cd8a3d264206ca199c72119c236ac19981b30d562bd4568831525ed0cce14380f286531aa4153c44100550a1e9bc8a3c84cf1aa419441b3812609744eb86c9170e4e145dc40f383661b2c079872119c236ac45787890f7a233c836886b054e00ac199939f088210dc12e8399056a0a1c8028fab0de629ac1338b86866706cc3658ce11b563802153c6a91d1a16a44fc8bc0836733846d580f303662c545928a5f16a20d746d182a706f61aa482f802a83671c840d9802b0d520ccc2449293164a297c7798b5083671c840d9939f088210dc12e8399056a0a1c1bd878920da3eac5358b1505e62e1a1bdc6cb0d922d220d9c37b03661b2c4fc8bc118562f221bdc1f7162a2e3c2d3929281e703cc19487210d520ccc0c68bc9164a16ac949433383ee434c58a40f381e600ac354833314d6063453b40f3887e463c22384970a5e03ca199cce11b560dec592844b0d961aa4049833317710dee3548ce11b56063458a86cb0896024c5c3833384ba14748df82f286531114015428794ee2c941798bb8842f00cc168836709d60a0c78c418386de054e415882d1fe6211c6ea876a81c31a7c68d4053956a03845728ac715ae014c9308b6117a609748b183ac81c3104c5638ad706ba1c749bc8153147a2be426286c901c22c1a0a9cac715ae0d7438e8053235a03845838441098903864ca957114a218046d18afe80a703848d68ad7158e1c740a986032ae22b94029926117a60eb20a9c02b160e14940a98b0722a2112ca724153960e183c30888ef1605038657c802b156a1b34563871d01c21ef443587910b410386015851d0d921a740708183158e1c7445787bd27ba22fc43580970df2133419684af245a) (ReplayFast.packedGroup 6 0x2c4c4b980531c2504be00f840b2b3200f200bc02b0b46010c00b411181462c3207ecac903a62a92075c51f0849014e3088e1b2b3239649808b4707b20f5ca4d852708c2116c43290c523564b342ec854b0965010e01580430b46014c244918f232603442a7800502f2061497f905307c5014e02980430e7201ae1d3800480a7168c336917b202e464c068812d00861dd48318497000a358c2fc817925c247cc63b8c6080871aa4015403582f206140c586a91bd63ae471d8d95008606fc07581ed022e242c10e87ef0fda1f0c3d3813d056e32da00bd17f1eee11e42428cec8017007c00b866d00161b0409682b92245002e005832b0eba40ac370400b806a10dc3af812d0016143c19289a0801700d4029875d01fa01ac3ba800b098214442f9400b8cda49cc29e8445086e002c2df81f480d703f403595030eed03f601a84370ebe1d7409680fd1d8e1af44d040fd8cda4de438887150bda2e7c9e14035806a3a9c360866d1bee00ac1fc927323263e0201ac053025e00d43ae812d12923b1a01ac05320ba00cc01a875d26f23bf2029c12d0cda4de425f947905060944639930f25a9005e00f8017084601ac3af866d025a4de491f812f01fa10f451080c31d6a00e48918f15059a522496892590eea14dc01584b10d5a1aa402940fd8eba04bc84786c50bea1ccc9824017802e03ce86480c385de3402035d2290ebe0d943ae806b206e03cc096866d018602ea079c72d1a4a19b49bc84bf034651e45848cb1032e0bbcabf855f0afa4b52035c02b0cda37dc07e806b232615dc2e480f3097e210c9dd93c281e74b84079406b825a19b406780d124e63b0c62e94e928f20944035845281fb14dc1fc947881e7423c76340bb80560c7c29b91f324dd01ae26193790952103a00fc1110176007c07e8ba501e600ac035813317da1dc42e7895d28da05c430785130e522fbcaa6912d0d962cca099c111017601ac0798403166600ac56f830b16e90446670801e81fb007c67080bb003e54d45f683a302222fbc39880f3005601ac29280fd20f605942e081df0b4a0d243688f930c1e055c7cf41118292007a05dc0f3005602ec00f813316d20fac03583d320f617045c78ac1068650dc3568b971b7e1acc0fb85250b4a04447eb4133803e0e8c25e80bb026600ac00f953503ee14941d183eb00d61a74560834308062c541a886cb187a4bba099d15f003d02ee05d83d30e3a007c035823b266a104412e954b08060fac5ad817b17a502ee05d806b0266100c5924133803e01ac36581330ee2173ca36895d02e2144c3078ad117961a8c8334133803e2f24001802b06162b42093c6a1005503de1ae83d3105d02ee00f9535017603dc00f83a3003e03f435982b881fb12f400f40f787d62d6400f806b074641ec2e084bd02f60d4413b8f5081bb1c7489a40bb81760372079c003003d037606e8c31003d0376365833f0e3a007c34e86b90d6600ac06e83cf003e1ae401586b30d3a01ac033909b17ea1d2ca018c1325dd0376365833f27fa127429286d1184502eea9a801e80f3098c19c871d1b69007e00f8079017603745688adf0e4a2b0419788f30462359c76080f70dd64dc206ec0790176007c06e8ba52b16233c416801f00d62dd48c184031665037603c86ab017601ac87d88cf11aa206c3c880dd08062c940e7826316d103761a18cd900f102ee035840300f2080446c884f119e20b400f806b02f64de406e8b33155e0fbc1e780f3017601ac58a937906da0d6c1e383b905a239ba079c07904022364427801f16660fbca2e81ef12f223543c8880d02ba01ac0db809316920dec12e831d0dfa1bdc1598515062e11a206ec07904022364427801f02f603cc1f783cf01ba01aa079c01f00f22dd41638ade81bb4de410088d50f22233c40d815d039e02ee12e842708ae059a00fc41301ba01ac4ca80bb00f203cc87d801f11aa2c945688bc90f220a442208bb881e701e43558126803f03f4079807901ba02cc12e80bb024e2c545cb801f04e24322093c0f3158103f60798ac100f21b4407980bb0e42369458a40f381e601e406e80b30d96120c03c87210e3243fc3c4832f15a103ce03c80dd016602ec12e8aaf0826356459240dd80d626549bc80bb00f203740798aaf08262c946ac825d012619b421391cb08ae47f44938c41243d03ce03c802b0d52343206ec02b00f201ac74a801b158223f458a407980f202ee201806a80f32d7405d8dab00f23054015851d16061ab417340bb80f2527405d91630892448a05dc079293a0ad45ae83ad0da236ac5cc81d517e2104c0934079888201e2042c3c706c239e41dc8a35059e069c0724079805601e43568b0280f301ac2278a2f0876059c1e7844b010a01e41d6408580d6113c517843b02ce0f3c1e3802b08062d74365800f010a163c209893b20d230945e683b50a4a1ca4a788c58810b112c035808508062d749888b9900d6100c5ae8bf1067e19ac2278a2f0876059c1e786cb211612745e686cf01b90216035840316ba4c4460d871b0d964e7c0428b0280f3306c38d806b08062d74365879680d701ac03c8a9b026603f40c6807900d603cc54d813301fa1c740d9878920da30541708b5d067e02ec14441c18a3a00aa0d9c06b00f22a6c09980fd089606367a08c1a82db1d7c10b407980f254d40b685cf0ee2))) (q (ReplayFast.packedGroup 6 0x1b3c14381a3025d002e9558de0800b03cc02980c301ea19ac1218775002e04b40029123094e4f0c360845309ae1b3c3018d630cca168c1ff4005802e2654121812d000a002c3ba804b00561abc8c883c9211e106c35f83cf0d9e342a005c4070b1e423c17493c2800b012c01586af002e001474c8cbf033a43942d1800b1afe010c5348123037e37446e740f5809603cc01586af01861ce41d380f501f2001465f8cf7233212047cb40f98cd6014a07ac739074e012c079802b0d5e014c33585bb1f39014e8b1805281e702cc06cd081049e4322025c0d908460364025801f0c224a9492a82850d9e0ddc2d581cb00550366025862b01e603d407c801f01b228fc1948d0c81f303d4025813502fe012c30880f501e64b1472c8e1506ee233c46b84f1079e1b3c18b8891115a4c0407c81ef0d7e12bc04a85d70bb615340d090c508b62534226890882ff012c30885a71d4a43cc1bb40f5809605fc2d392c5119e209407a840b003d03d6025817f0b4e4b1443e809301e61c640cd8a3f01ea29220bfc0931d6a05fc0e2819b057652720e2c0f3088a292a0cdc5ff035e03b20bfc04b0e3200ac2d592c510fa05fc00f819b15e603d4556419b8126005c39b918882ff20f402540f382fe2aac153804b0b5603ca0bfc04b0e4205fc9e482a682ff024c12e804b0e421c646cf93c90b4e00ac2228aad039a2bca09ac5ab054d03ce3548525290a396430780a991de007a025c0a9089602a4025820110fa1c6407992f7157903ce049825d00960804467882d10fa1c641b9813125ee2bdc4a5952d06aa2aac45740a98152012c100887d0e3203cc09a890d0f121b2c51e8a3e826b02a4520804b0126292412e81d681e7012c0ae80f301264de40cd938a81e703cc025815d26f228f40c1825d026a05fa0c1d37903cd04d60258201119e20b412e848306e604e455640a9826a265420180a882ff2ae410f8aa2815302a45558c95009503b61e387cf23cd02a6220804b026a0d841e3801d01da4fa4a5f950702fe08dc0b285bb01521edc01c828b073a39e483583b50cd6096a0bfc36127d21cd4a0183c7003a1ce4336911504a2093c70181d5242e1624a5d40ed803a1ce435d91cb00960f1c1b0911504a203b476141358e7203cc93584031562012c0fb809315ee0974366847e81e7104c025c04b01e606dc0e240f3809603cc38c813503ee2564569832f25ee28f457b4135a322024c0bf825d233e060c56686c90269060e189938512961a7413e404b81e607740c183c30e32163c0498aab04ba077c0f88aa314820bcc6348f75056a012c1e7833083e309740ef813583e2290c8d48135159d07c638c832f0f11077e55e8a49159a0bc48d48af283071c640c141dd81e61c644ca818383ee2ac45698725062a32f20bfcabd156e1c9449c8183292205fc55f41c5880603cc4868a4f0e4246440c18a49149605fe95280b904fa1b3c35a9167005503ce07980fda6f20772079c0fd01e605fc55b8aa514861b2c7a08acf0307111400b417f8e3205fc551802d0d9642720bfc2f102fe41f4118417f86ba05fc51f83d30272060a0bfc33f046103f60798ab915922a9c522835d05e21b2c6d181c481e703f455c8ac901e600ac02986a9227103ce059825d270a03cc5ec40fd83be2a94365833f0e4205fc56a80c3219200ac02986a904ba03f20efc1df154600b436587192139077e0db832f11e621241e9823119fe3b048f083f1068e0cdc27e81f1125e119a0b4c2f902d20bfa0eac3611476433495a85330eed074e36781d283071c840c1890683a751e400f41c99eda0a7c79241b38b9628aa0c6c037019e0aba043c84f010d062ea19801e8293211c42288911fe6421a085c71d11bd02d6888801e80d70d0c035409b8e3a3b92035d41711a101a61b081bc808701a4021805280d3014c034866b1f3901a600b805304ba00ac03485bb007a3c5c72b86c90d9610b45db8b232462007a034c0530cd6002e00b8053005604b40a4801f001601ac7c0806920ba4a7c29b922f0bf202d2034d37900d20a0c1d7825118e64a1a035d1f30afa17f403484bf01360a0a01ac6ed19f1005e0298017009a338c8d78035245a09ba021c66b000900d60298251006e1b0401a844b073100d600b8053009a020c08580d119c600ac3548253006e1ce42a88e7f2096062c021806b09620fac0c880348317587c35d40178896005a0bdc15f0b2a397a0abd09f25925524147826f019e0f2417e40178b6a4de400b853700a619ac21e8451005615dc6fb813d0a9e30d209ed04b0d16340a00bc0530cd610f4228873900561714aaf9379027a1cec2a8860d207e1aa41d3904b002e3e7209ed3790732094439d4053827a007c8c7805308064e7c38c802b029243ec43e84c7273e463c015813d003e052487d88cd1fe6014c0ab8489085a00f20abc7210126109c8c7860b273e265424f8ec107a633fc36792b30c1e1afc10a84d709be19943af84e103c505262d4879326c104f6049880700a700ac9cf918f01264de438c8a3d00a616a424490fb0c0655c446688d910fa127c7f984c7047a1322029c09326f219b4213918f0876249c09e801f147a4e7c3a188cf119a235c46c882511223fcc456884f0436102c9088b2300a60cf401e8133061104f6421828328f20b44639961e8267180cab840539646) (q (ReplayFast.packedGroup 6 0x4a9416486cf0d8a1bd425788bf10ce13321a2c99502b610e409880e3045e0d141cf811501be0c14133434584861dd482683450ec2554a1a2c7752bfa107a117c243026208bc9e0904d19c636740488125040e0ade1e19595056d08be0ad899508720e7c08a8347045e0e840ad89950872038c1898e1104ce08c419d815504420d12117c24302621dd43018d6326f208bc26b8cb10a650d1e335899502b610e41cf81151c223f2c1a39191054e04e47d5949303e90d1e7e5834702b642640999218868b0d14977434782b6265421c80e30626090c0988e75037206fc7248d5d19c64fc410381252b2a5584051c2f10145038e07181d6868b07040f34341834605fc1318092867b150403a4337a7be05aa165d4831dda14fa0a9d3ab07a6054a13ec1a3033605fc20e81f4838724141978cba82db04a40e2816d0c06028a0b6c2a702da01d40f38513047e4f720b6c129038a1dd4153816d0386180c121866483871dd4666807503ce03dc06f81a30eea090c33086650b460b342058881110a21ac3f482cb038617549e88d5682db0a9c0b681e7042a03dc06f93df0a26199c0e0416d825204cc0e24129854e03dc99a82a701ee0cfc11f812900ea0cdc64c82b503ce037c1e7833d042a0f4c0d6836107721d7c3b086650a264f7a094c2a701ee0cfc094819f066e180c06f823f0eb6237c4278ff302da53c415a8c99037638120b6cec11c9a06b42898361266a38141e7821525a60eea094c337054e03dc11f81290eb6213c702821503a63934289953082530cdc19e821504360d040d1827d02da04a21a0c2a701ee0cdc19e8215047e237c8399291095e16ec330851321d6393219ec2a7047e22bc4238e0501ed0cde0fb80df054e01f407b41fd88e207f2015c45900550cce239802a866311dc015432f88f600aa194c47d00550c9623c802a863f1494015431d890200aa18bc48500550c562d2802a86271ab4015430f8ba618a200fc5f1003d0c362f9801e861717d400f4301897e007a17fc4c1003d06c60d8801e85f7130c00f42f98c3a007a17bc627003d0bc630d801e835f06bc00f42ef8aba007a174c55f003d0b862ff801e85b317ec00f42cd8bf2007a163c557003d095e1938256827b04f490642c5a6f2134a065d37901950636010818c85830a64adc42bb8e661a32138c3c704e10556169815480c3018423a42b78eea1062159d3791b710a9e15382c90846526414242af872640ea153c21b147908fe10d823f0d9228f40f3429f81be0a5e201823e8097183c0254291867602fa147c52103cd0a261c9825285071c7403a8c3284fb17143034279a6f209f2138c3691da50016002932a80eb001403a4115800a0452071c00501c505560028154829f00140a74267800a3b2a12cc00520dd094e00283ac849f001476a424b800a132a123c005268908fe00291ba847b00142964237800a3f7a118c0052661088e0029260843f00141fd421d800a584a10dc0051351085e002892c8403001451241fd800a16ba0fac005182107c60028bbe83df00145a741e7800a2e320efc00517c507760028c1683af001452841d5800a2a4a0e6c005153d072e0028a62838b00145bd41ad800a2dba0d1c005172906860028baa833700145e34183800a2c1a0bfc00516ad05ae0028b5e82bb001459c4135800a2612097c00517a1048e0028b2a8223001454240f9800a2be207bc005163503860028ab481bf001453840bf800a2b1a05cc00515c902ce0028ad6813b001453e4093800a2bfa03bc005152d006e8398ff32392420a00bc0f70c5e5092002c005088201dc00280b30036100c9bc949d05a2005a03bc0050166006c201819a802f3ad4404400580360f1c00287390806005c24786bb1d861b04096832b1341006e00280b90035012e30880a8803701dc04980df07d6012c355800521f623543c888cf103621f438c80bf1086112c12e801f09920bdc04e8b1900363a74301860f022101de04980df07d6012c355800521f623543c888b3101a233c416881b017e210c12e801f05ee4e141b6870b00ee104c59440778d56038474e86d11ae607f430b807700ca09e41ed883f08b60d141598d6f0df5024e39080df00961aac87d88d50f22233c40d809304ba048c17b9385192203e2091c04b0d5620c207cc4131641037e02586ab000a43ec467881b11aa1e4405f825d05ee2364427882d01f21b2406f8b110daa136452d837328ba0d0c74e86d122ca04e410a860f0df62d2c9a385130b8a198206fc0051086110439c8005017e3ad435d848f1e2a4f0c3608ec32b9e037c22f40f9a75a012a07ac33b06862cda079c343163902ee221843502cd014e9bc80cf01be0b3c59d40438e2e495414294f3078a0a141648fc0800b4de400283930086024c02995f92a0e4862029c3610009010e0028043030619ac00794bf0e6a4de4096843b032e3b9c1c289b127860a2c0148e03242e38fc32e84d70b1238643304043a6f200141c9802b0402233c44894bf0e6a05741ba866f008619b409681ad0912014c21d81971dce0e144d889432786448c123828b242e150c71f801f095e38ec7a38f290bba0c341cd40538e6a02ec9268383063d010e33581830009005e84c8456800b03cc00b80c301f204b418f8005009603cc01586af002e12243a188cd1fe6233c412805302d6) (ReplayFast.packedGroup 6 0x104c1118085015a003c06b80c9052d035e38d900f079e113c0b340d58356067c0288085015a1c6c9bc800f00760394096869d0f7a3aa43c884af0d7e1b3c82084af0d8a0ad404280ad0e36104c07287bd103e003c05dc1c5249e02e2042c44b01762654304800d00a206ac9bc8451010902ee22582810eee4be49bc8145029a0144042c43d0075020e01980370075014e19f8db4807700e416886c10d8a142c0c7400f880603540f783c70076020c328844f2016196c05d8351026a03dc06b843b124e03640078053010a029413a81870225014e20180bb02ba00ec1e38223079e0fbc423882d0c0a048c02993ab0262330a041c0bb080600ec1e380d503de0d44111815d0c0a04d421d8083124e0d8498b8123074e0ecc0744083880600ec1e380d503de038405d80d708820d4430280d9021603340d383e701da4c5c1d380c301063b32085c40301aa07bc01d83c70176003c302813500a60f949f48533089e08ac0428ffd0cc2029442b82b280a7014c1f440d9880602ec1a8822302ba036409183a701d30f4c7a440d9880603540f780d7026a447c1458e6e81af100c1e380bb02ba088c0708253286e2f4c1e78d210245035620180bb02ba1b2406a8123047603da06ac3610d92100c05d815d01c20d0c01d8605078e03dc38e93e90a860144085875b0d2641cc42783cf07ea0eec1dc8215033e0b442ef8ddf273e3b9205dc9950077035c201805120f605fc06a8413024605ac09a821f063e182c05d803b0019035e201805120f605fc0b591a501aa100c83d841302d604d47db82770cda04b421b816712aa0f7c75380d91d8503563bb840302ba05aca01805105021844056871b01ca0354873812281ab100c09a940301ca014414080ad0a8a1c6c1b080d70d9e035425786c505a2445434e80e881af500c06b80e5880608c206bc051050202b42a2871b0806287406ac16b0c224022064c3c700a20d8438d81b5067e4cd444b83cf07760ee40cf82b5252212bc35f86cf0ac502b604980ad0626100c0bf833b00e6068a056c0ad132a0c24201817f0d96024c9bc83c7086e11244938079034502b60d18051007a1844201817f0d960f1c38e88df1fe602b425786bf0d9e1da43b7943f0e520f3c0cf8e5d033502b6201817f0d961c74028875b106a00f430890090e1a46f40494051835e02b2006c403078e13ac9bc800d01a208d402893e108762552006c40302ee0f1c056937902aa078c064800d014a10ac0c740c9878e100c9bc817702aa014405680c9061e0f84107816718ba0aec950838a819305dc1e3937902aa078402884eb01921eec36283b10e2e1ccc62e40c9878e4de40bb815503c6078402880c9020613ac1dd841506d205bc1618c5c81934de40bb80e5127608b2056c2e1015a025406480d301aa035c00e8099132a26aa056c3c705c21d8c0ad80ad09d604940b6871505d20eec1df8039064645da0b6c3c705c20494275801f0c9e05b2056c2e105f202b20adc3c705c21d8c0bb815b05fe480404c4177878e0b3cae883bc82b70b8409283c709d6056c0b6c05105ae00e20adc77702ab08a411c412585de0bec18540e9843e4e3a056c2c7003d02660d782e106190206118833c80eb08c406f8075038d01fe0e9915680ef056c11781b300fe024c10087750486173471780e9015a04941e1807726860f7c15e827c80ef056c098822f036601fc100824301d2173403b93f1010202643108176813308bc09885cd00ee4fc4040815b036603a403f87750486080433381550cc501de0ad822f036603a403f82430402026403b84910cce0556297817680ef026426e8285013219044ca8243045e04940bc81b302b601fc03b822103f9026603f815b045e06cc0d18775048638bc0fa8093132a01dc04c904f04cd0496074822f0eea090c71785cd02b606cc03f899500ee080409893c1209a31146ce8125056d03be16693e681d3265411781b302b601fc09881a31c221dd41218e2f03ea17340498ca501de0454196835d0d921e24836834506da0914129407f82b6265411781b301c61dd41218ca5022a085c133807f01be460c8368e2f03aa1b341a3407f845e06cc4ca82430e3604e410d816d00fe083c074831920e21884040817680ff2654117871b042e06cc09c816d0436090c1e185cd02624fc4040807f02aa41c431081770416479c235417781ca0f0c3ba83df0691055611781b302b6265403f80810272086c10b82670eea090c7178155044232941e180e30a5e40c4249835901ca063412a8eb70d2e094c351817682db06cc0b64349a57a041218cc22f036604e410d8217132a088412180e920e207f610785cd026218ac2c8815f2b2a240ca338d4b1a8e07f44458d6e81d3083c1e187750a5e14d42a3893b08360c6407483bd06d23e3a110c775048638bc4ca93d0842f08bc0d982a7079208bc0d9899502b61dd409c80e3048608841968397083604541e782170366244c1294221844208bc0d98995232204e40ea86c9068f1c6c3c44217932a08bc0d98217055d0d163518344844341b411781b302b6265407185cd048604c43ba822104ba0dac8b182530d460d140568114868b20ec405827b0e560ac41c0806f02a24fc2110cfab0689026604c8221068b329408a422f8b76265421c815b045e55c430181d503821b240718313068a)))) (q (q (ReplayFast.packedGroup 6 0x407c18082fc80770b249478369078a0ef414280cd0142558400dc2fb124d003e1538019078a0b24143816900d20974007801b03361044184401b854e1c743c4906d050e06f43898042801f003c9bc856108060a9c38e83c505920a1c0d486c102d209e4028867f0d9e0974021907920da4bdc0f8400f88061c6c4578847054e006c09c930b01120682002c00d00ae00ec3658005001e0064111805d01c618fc049405da6f21c7489a807305120c4a02bc413000900ee00c814f0032003c11e8135000a08c44f4854300760dcc12e89fd0332472a01dc019289a05fa002c00f0032001401d81cb02fe048c0ae89f304760f4c146403b8032003c00286cb0e3a1e24836803b022a02b41b9403b8d961c743c4906d003208ec10e93aa8037027411d8110800b00ec007801900361b2c0da8883000a15042b38340800b017400d80050076003c38e86cb11be3fcc2a080ad03ae060c3948d930082092a00dc0e1000b00ec1e1800f003208940bf812327564c2c394882b106608c47f98883026605ac02085450c224e7400d80051e290106054830125cd00ee0078019047a0454365804101c5009e0fa813903a9003e007803b0032068c06f823f01ee384447088df115a3fcc02b81f7082606b439480751cce455c12986cf224a0c54013863480eb08fc70887bd0f2218c43088075047e0a4437c4075847e38440e9808503cd015e00c803b00ae017616680a280af01dc11f8e110f1221fc2b381a2801f00ec1e180191c22003c3ba8077200201d2007c03b01ee015c0fb805d047e006470888e1115a01f431e804b001d01f630782c7003238440d185a3062a3ef41299135017d017600c823f1c2212dc0f3807f08261ca40d6405783ee08fc00c8e1111c222b40d19301206a0c54220800e8077006470881c50252183c0d180df047e03dc3ad9583109e208c4788cff035a01f419f93351c0a07641e782f104fe067c0dd805d2119009e18f81f68033015c3368091011a009c21e845106420b642da907b00ae006422292f9089608dc29b910d01660b4c13580b702c6057cab0803b129239b47ed85d51fa502de5aa8e35074e055c79280b7188a31c40ca40b787d6364405b84b51d6502de8bd840d07fa344c7b68fb31ae23772059c02708a20c8416c876120f602e413740918122015c2228019024e094c78a95f881234de4013843d06420b642da92f9088a00642a78cdb024e057c129873318ee11b42cd830f019a0812046c027003241ec2da8057088a4be422582370a6e44346f280811bc20c946eb8fef1b7602348d78dc50542024415380f911a602ca048cc45048e001a046c0570cd902066368de1062e379203ccc6d1bca0ca46eb4057804e0c84335869d00ae0064222802725f2112c11b81e70e3a01e40f782e701f101e622586090bed015e040869d00ae0064222802725f2112c11b86c9011a07dc38e807925de0cb4616408d80321114013860925f2112c11b8537011a0a9c616871d02c10236141808c81030064013860925f2112c06f81d5039a1c7404640578c12112c2fb93d080770e24821830e804f009c02b907b0896050c21e803b078a0fca01dc54f088a009c02b866b1e2a448c01d9193019e3c44761403b804e19ac2a78019088a41ec225843d1e2a02dc2da825d02623c4412981270102315c6ca831d065e36449238d88804f112c01d80c90ae602442da814b2296009c21e80d2812300ec1ad801901220324098910d0b620fdc8a582310c1e41dc0d680f7283e071201dc0c920f616d421e81430296153c22295f92a4644349bc813d00721664768803b18820b4406082f704ae0f02048c0190a9e02ec2b9843d029616d422280c92296009c286809120c62fdc29d4091819216d48a580270a1a15cc21e814b0121034e28680918122249a064c11d221a052c21e937926d600e205dcf11266d02e6019836720b6094495a9560815b048c13180b2812b07dc53383d514c9024604880950159006639785b3145602e40b886b30ebe098400c866d229a4e5205cc54f088a1cbc2d98451087a0d8c0af915b07a102b60698814810b1ef4046886b04ba134486f82f280f30cdc0ee404380863cc41d040518d92077a007c28f03ed003605c844100f226540428051001e06dc006829f017e36640fb83130676184418f88c6801b003c365800f00f2265405c860b001a021405d8051015a4de4064831f01b102e603c89950176014404280ad001e100c11880b9046e035406b80d9825e0c140c140d78e360c540b940d59b3246940fb40c9833e1c6c75484af0d8a1afc16883b70d9e4e3c34e8127025a36bc12940b9880608c403c89950176014404280ad0e36030c05c80b303061ca430890c904a61b448ab40b98176003c06480b903e20c140f340c988064de4028869d0cda04b4041826e8173100c1188085015a1c6c9ba800f067601e44ca80bb097604bc18281f680f301e405c800f00f21b2c05d81a10082071203cc00f0d9602ec04280ad0e36003c1e3875b106a032405981ad03fe01e2064c40304460214056871b213902ee00786cb010a02b438d8361078e03241dd83cf001e100c7d483bf056a02ec111900e81771b2c3de881f017503261b095070806104c111819f00a20214056871b001e03240e280b90d9601cc754869d05bd0326201937901aa) (q (ReplayFast.packedGroup 6 0x170404e8d3f1bf6145c719934b06b63a4c82a8a52813b001439783cf00e639a43c68315058e568c05b409984320fc47208df9109a02ac456903480930014013807307460f3c4c68ab916c6299c2e08d4b032a338c024878b078a244c5bc861f057627da00fc005004e06dc00e807f0c5601cc1d18eed003e184402180b0803f009c00283a3078e3bb4a4182e11986079435292b904e21c541b380bd06150076002802700fe18ac039809d02de0e8c0c480ad016602840a08147078e007417080b50132007c21982e4816b00140138eed0422205439782c70b3a10bc4fb40a1816602b4050809d00e606040c4816f00fe01dc18a80bb042202d43178dfb0156390205dc005004e01cc1d183cf07d20c9c05bc027058e1c7c05b8a4114de50dc53340b7800a009c03983a3017602ac72080b71c9d02ee0138df91c1a02de10c84a0815707cc05540b3800a009c056809d00e60e8c776818102de01fc31586110166010c05ac0051c663ac47358d3f0376363c39794ad2c1102ce013800500fe184404e807307463bb4a4181b7016a02cc35240b5800a009c04e807307460f1c0db807f0c2202b4776818102de18ac1df87150e26568c05983e9061e0c0c7198e451cd63c8c7a2811b049a1f6a059c0ad013a01cc0b78211016338cc69f8e6a815b0014013809d00e60e8c7769483030a01fc31583ab07660ed4104869b262a0c9c05681b7035e0744308830f1a22363c7b5839124fa3d12056c11f2c0d02860028027013a01cc1d18eed290606040c2818902de04c403f80a11c62343c75781ed015639a41d583b3023e0ed410481af0d36316cb048f43262a0c9c7748d8d05b63da41a98f208157474408d81a48153009c8988308814341fc5b3807d0e5234a204ec005004e04c403f8073074606240c2816f0302027403e80a30142343c718907f01522d8c1bc8f212a923d0c05580ad07824a3c08f8c53161a582477482db1b1902b638a871302420c6c77482a51ed102ae1e381af077902a60138eaf07a60fb410c8f6914ca0f1c0d782e1077a078c16782ed2241028e0138feb1571028600280730746027403e807f062a06140c486b9004e12b402c8429014200740b340a1804e12b421480591ba224043af885a813b0014039818102de06140c483a300fe3ebc67e8e231d3e02740488fb30e96027c18a832f00ee3e9c0a3940323e5027e35c8004813b00140138073074601fc55c8abf156e08645208d3f1cc61e340d7409380060c52048ccfd062e0aac15180911eb2427c789409199fa02360028ee1054a0a6c1548f591e263ecc35b8c8c80ff0014039807f03ed022694e800480ff0e8c00285cf0ee205c400280270b9e51b403b807f01121c6c0488ac516f202349b98b8a8123009c03f80890122244c55c4091800a173ca36807700fe022438d808d240e50dc55e408d800a1dc43018d632276197a044c02716c62adca1b8b6c80ff0014a3680770e36173c3b883cf00fe2adc044833516da44d458583c50ec6408c1648dc902090226002946d156e1c6c2e7808d16da44d45858089254902366df800480ff00142e7877107a605c403f4089a0463fd203fc005004e2de4a36807715721c6c03f8027000a01cc3b8885b28da03ec33585f6810b009c5bc8ab906fe01fe89a8b0c80fb009c18483d316cd01de02e8a6880e7001425e80050d7201ca03ac027116e027a039c0050b8200147478df71f263e0c1978cf119c63e4c192832f19e235e4afd8f9724c63d3c06792731f3226dc2009365000101a62e08004801f0c4c364800e80bb01a402e4061863e1eb202ec027000a01743978309068601cc8da8bd30d9e01842438b9280c3009c002830907a62344424883b108e20b41a194390c1e000c6a795d525ca0974132825f02a207ec030954b084248342e0859880e70014013800306260c240638073007a1dc46df8bc5226a1b445918ee501f61b245db4073804e0c4c18483430432459418f88ff109a2edc456804b0c71017602e8acf00d3001400183a30b82059474789e71c71017601380050612017401e87710b724a740b8869d15fa1b445e98071157e41e4196959f04ba0baa02ec02706120f4c1ba821921663c7c4228ff31d821b3c002872f000a121c57e4057816a0012028cce70009009e67080048047049c1898ac480370c7ca21400f838237c2006cfc31faa0cbc688400580320014153800f08260144006871d00361d6c41a8023007a07344f9812e8047003438e801b115e22fc007800508260b2402b825929e21ca48ab88ed00960f3c01380230a424ddc91640578e3a006c3ad8835000a0dbc1ad82c480a3003c002877500ee006c07d907706b606f2021c211061d006e00282870036001402193790d9207d402b831480370014021862b26f21b2402881f5003618449b7840b046e21ec7f982af049d015e15782b8803700149bc801b0742001200dc26d0035014614380048087003411f8005050e003c00293790d9207d402881d501de0ae43998043037a0e849528285006220ac38a835b04ba1a04257907306e249042d195ba801f003c002401b858a006c14240518d92077201dc2c71e21008e164928f06ce0da495282850a160f141de9379007601440d8802301560e92011c0b10046063a028c2c9251e0da495282850a160f141de80cb2ac2) (ReplayFast.packedGroup 6 0x252200ed4eb0cbd000e0398003008606040c4801d01be358c02a93a52181007603980030312007200bc019002d007600c801d0006010c039816f020a03641ca940300b247cc09f9532803b0074021800300e6017c07080d700321d7c3ae95f1062601cc0c28d131fae0cbc7e2842900b254cca568039032e4b2404c81c8803b006403980e50086017c0708003003a005c0158fd7062a025c569863f1f961042015c01700060074039816f01ca035c02f804300560c5483f8569104a22a431a860f058e166a015c09700562b4a013c027269d050e01382ca81e7009c07940f5804e03d20a0c027254d001623180048023009c00840af815e001209fc3cd000904f6013834e8277009c1a5413785ea001209ac02703f100b6013802c8267009c98a4131804e23e2097c02722a904a68288004824f009c36a4125804e44ba091ce8f0009048601391dc823f49fc002411d804e42a208dc027229904660138eec822b48a400241119a4e0012085c02710b504167e4800481f3009ca5540f7aa9a0012078d203000903be01392b881db3b5c00240e9a6f60012073d037000903961d1800481c71d4400240e18e96001206fc771000903663a3800481af1d1400240d58e620012069c72f0009032e39680048193009c56440c3804e2fca060c027150502fe0138308817b009c56d40bb804e2f8205bc027148902d60138a568167009c5bc40b1804e2ae2056c6b3000902ae35b80048143009c5d4409d804e2c7204cc02706a1025e0138ae0812b009c57140938e9e0012048c0271619023e0138aa6811b009c59b4085804e2cd203cc027165d01960138ba680bf1d340024045a07a0012003c411214d000e0028003000d00ae3948152800f001403980791bca064c02f8dd7065e31b40bc8d9b19ea36a40f6902901ce338c00383a324c6371403280811b760c1c3358db3008a0a6416e824906be00ac3fc84308103001481480cf0d660a5202fc027000a10a404094eb1bc601cc03c8de500fe31b402f8c7d1bce1d9c6e983a31dd9020600280790d66379203fc00520520344359923a80f3001434e807901023714afe807e80f31a740398dd700f20c940464081810a001401389ef1b66016c21493790d3a01cc8ea866f0d1e36ec150808f01021d342bc89b110b5023e002802700e657ec1d18179019a366c8ba82131ba502360c88de0810b1bac6f3407f8b82020202fc00503260cbc91d8dd6807f05c40024017800a00fc00b803d003e1c74a368027000a01b402e87710612000c00786cb151a03ec52e403f800a005c01e946d007d0156a368004807f009c0028017007a007c184871d00da00fc04b8054807f0014013806d00ba0c2401f8dbf07a6244c54a403f800a51b402f4017804e001401f801f06121c7400b823b159e000c02ac3131be1005e01f86cb002e0126024805e802f0014013803f01861b2c00b8309003e01cc1e9841104ba552c336874f1f5e520c15c9029155a0d4487e4017804e00fc315801f0612015400b825d004e0c241e9871d266a19b41d091da80db01745254055959e009c002805f137e0c2438e834300aa211c47883f507de18bc1e78e67078e2f14359866d1a4e04b421489a104a2258202fc05d14e9015645786cb0093100c591403f800a0e8c039401f800a01cc1d1800b80fe002c00f807d012600fc002802707a6170405183431ed21eb41a8840314c900fe049802716c600142e08e3106f2030c790401f80fe007c00e8dd30016388c01f811700860c5403b8b67036e04fc3df87c90ca637cc31c89812105010e0018004807f00142e08fae801701cc0ba800b036e007c00e807f0c56010c01f807d0086062c049936e807f01cc6e98e9f1f62083c0bc8cfd00be03c401f80551cc607ac08c804902760c3c3df87c309d21434288850910a610c47d38fb51f5a1b6caf040558b023ebc2c886491f4e4cbc7d6404982320b8c67740438c22062a005c027003e007403f862b00e605d403b817d02f2002c06681e9041e081c04a8ea100aa184c021806d009101567588de3037239aa005c00b011a024405180550432023c31c4055804e0014039817d0e3605d44c680991d62378c7ea81b9037e0c547358d8f00aa0df43978597071e3ef40bd848b010a0a7204cc02716c61ca4039817d02ea024c31a8eaf1bc2229c0dc8ff31cd21da466a90ea8127024c0024091800a01cc0be80931f5d02360138a6714ca290439483d3287a33f418a8091011a19ac7d9400b804e184c30a860f0c5601cc0ba817d012a3a84021804900da040c6a5837d00160c546ff8fbd24e501b6013876700da1f347ec406d804e1f346ff40438ece010c18a8dff2876210420b4043800a18443078fd90e5e0b1cb0b8596803f010c00f4049804e0124317821921fa2ae2024ce8b1b5239ec653813708c9010e0138073070e520c202832b1dda083435286c0803f001400e807f00e6007c024806d0746009c002819f079e18ac7768b67035e1ca430880431c3650f447885a311221cbc2cd85430bb101b6002802704120ed40cf83cf0c5601cc1d18eed07d206bc18183270c22010c3c681491bc638cc7918f4516c62adcae49269049a01b43e54049803e00141d982090e5e0df438b401f803a01fc00f8077004e001431580730746520c1018eed079e012404c8a651482))) (q (q (ReplayFast.packedGroup 6 0x2a92011c01921420d7439483d300460fc4a1a8f1f188e211c424884500c620b441d8ff327564b94760804703f6045c36b968300bd008e1e9835d0d3a4cd411d8023004a34c483086e7246500961e98249004a1b9ca0983ef0ffe211c3fb882d04d2011c9d5402587a61ca43b591b511e223cc160882d1076200c9d5812b25c9008e1e982731c16092447888f3105a20ec9d592e5008e09a48ac87f4800f008c012800700460094005869d015a2b1403882b9154500960588019017e008c1ae80291b4600c436480248053008c0188403016d009614380bc8047006407e800b0d3a008c05f8aad0d964284457875b117e208c0e7402381fa002c38d803b0d3a0324552932d015a1b4456a400d80762ada005c03b0cda09740058009004600a401286cb0066003455240338cda097400580090066008a014c0230012002c336825d005200ce003800d00631c7404782d51f5500a61e3800900161c74336825d0076032403f8aa50d964a240294025803201b438e875b0a8220d47d58028804719b415c8eb521324f0c09689bb22460094ae7803313410026044800b0cda00ec018800d0132008c01c8009079e00fc025805480134e5475a80cb04ba4a2415f86950d9e002446891c301b6211a004c019007602fc004806480470064018800d01320224005866d04ba00ec0038023017d00361e2800c8063002c336825d006201241828007122600f2024c03100161c7401d804901424cd415c8b28809300c401d86a30da2382ca1b88f50f223a1c15c809c8063002c38e803b006201a402482b9226a0272024c06900620ae400c86d101121a8c005871d265a00ec024866d013200245934069803200c41e7800b0e3a19b412e803b01422f141a182b916521b2c11290052796009c15a808a8063002c1e98305006200f615c808c8063006405f803b0cda321c044800b0d461b4413d8f2d01f20ae4011c0090079002e0398019007601d4005871b0dfe428408e80a90686032c1e5400b8046002c021831e8047006403a80bf00ee02a499a83c7001a2c4a005c0190076002c021807500d218ac01d8315028604847ad8fb9005a4de4189802300622a8a03ac0690cda00ec03a871b00fa01fe1e2800d057101f605183cf007e01f489a9459012100fe01f875f251204b489183b8801b046c0184009a5124e5475a80d300d2010c0068315057e002203ecb6d07a602ca03ac01900f901ce04481f680cf00641e98bd307de021c5c9405f849203aa02dc0d325ca33fc0a890f680b3037c07d4001a6b2000202ac10b000101460708000809f0364000404d81260002025c05f0001011602e8a5c807b019404b8305010900ee072800180d2000201cc33b01e500d600c80be8053573455b402796da04e453d4021869a009a00dc0f515660cfc04a400da3264e5484c8eb5009a003401c4013824a04ca000c013000255248e3812880270004009805900cd004e009801b26ca0002009c0210026000409480510d0600a40398165007500a604c926d06663e2c3768f4a804303a4000875f025219ac09180748037004c0b290d8802704a4000868900cd000608a80510252034c000807f2bf6013c068800d15de057c4a4812318b900060948051004219ac766801300aa01cc27184ab000200a47a88edb1af604f41af804b003500a60108019025219ac766805100aa004c03984e30956428434e80290d9e4e3c3658277156100a60288021025219ac766801300e6015426b86be802704a42898029007a0c74022801318fa00d201ecf8518fa49b2010c0e900a204bc08a812100e600f40918020807b04bc01e40598156039a02ac4b90a6e01ca01ec109235e338c098403b81a62bbc8168598806f0c7c09a402f863e030a014c333066233ca010c02119e60cc48e98f8480430c7419991d319d9005605f805d152a50dc036401380e60c7466e400d801a0054010801301ca00dc01789350052126484b4029823e035401d4015801a004c33580811881004e094800d004203940c280ff002a033401b802f124e004c06580e30e2e1d7c062802901dd004e067801280671d7c0824027817e04e4060400d80320032012c2d10d81004e1688ec2801b004c068929f001a135c62e400d807a19ac94f805501a200dc009846f002a033c01980210226029c013960909ca03c40ce80d922b6150c0728195052a162c01282c70c22003202ac03d020619ac04c83c5219d011618e833319d900f600980cf0cda0944761403b82ca2bba013c403014a02640894013815a032c0098ea70196006438a802700660054964869904b6163462d8194805303341be4027802a032c01382c70196038c3af802f00420b4404180af0275009e38a80e30ebe1d740f081e3014a424200ac101021a034400a8037004e24c4022875f07ba11bc3368f15007608cc05c4027804e034401b8015015a11ba013c03701a20054825846f0d2a00a46804015804e043c08080d1019e0414057801502221b8200ac0190eba19b494f801509cd009e12080ad0cd6040408680d315de12ac0b28107021e0434067829502ea3b34039831f004e2c1404b8bd315a50036006803d1a0e0ccc68b403d863a0cc47e3402b80ba2a52012c1f7007a00942678a4f153a3474530402595a629e409c8226803b037c923801c802b016c0698015004a) (ReplayFast.packedGroup 5 0x20b45de9183169900060018005002200ec00580ad001a001c0008009005200341e98027044a2ca2000c0030c0600ec006800706860044076800b015a013421d801d0132000408c83a923c61b02000c003001601347ad8f57065e000466f401180b2000e01d800b015a00340038009000600441a18013004a0c545e74013801a002c056804d000e0f4c1a683ef0c1e2124422883b1fe64b9402d81510e2a04dc2cc4011801602b40048035062a030a001c00b015a002400182b90035000e00580ad009a003400380090022000c1c68121244a14dc0a19265005a3d6c7b98029026a1d9c3b28f6f0046140c18788a71fe60102008c00b015a0024006802f006e1a4c008802d08061362008c009001a004400980270dca1292009c6e52369000e00580ad009a005c7b48003013203e4009812f024a04e47ec8faf00561d9c7ea830f05c229ec00c80208023006400a400180220002016c011280500ae00892b680530064015402580322f12004c3110011007e00c81b700ba04e441688251b6100260068007001a037401d801900120114006801f016a04e4005804f009a027413d89f31066220c8fe83951b7a09dc042856700ad007e004801f028200ec5e98a54803f00ec00c801f001600941a18827164e09dc030402580161a740128dcb01e5009600c8011001201140068139003e002c027804d013219bc38e8827001e2c840ed843b0c060e542378dc71b860cbc0008c6280130034003803b00221b44006802900121a74012809b2806256a014c0250da2003438e80090d3a00ec8ae809c804b003468e801100121a7400f800d0da20d7413d897d280601e409381c102b10046028800a801b003407e800b015a004401d88e90076002c05680250032004401d800b0d3a01c40639134804b0044365833900ce2db2008c0b10022007e04f80088023007c04886cb01620cec00480ad01660c4c50f88c11016009400882b0804b007c04886cb0162002405680b30676287c460880b004a097445a86d10e4e013404c831300de0a6c33e803b08aa0a4c0e14025803e0244058833b001202b418982ad002300ec008401f8162002405682b8801b006400f800b00a2001c0068aa3016242840568ac500762adc90383c520022af200fc0190016001c55f804d03ee027c056831f062a2b1400f86d100760e340a180a324ca3eea006c019000e02c485086cb005a427400640078076001a011c3150c69001e00c80070016014434e8023017e03241ae8025011e027c05686cb012a368c36880b7280602f40e084d51ca5009603d80068047001c00580230032428412e869d015a2b5436883a1265a)) (q (ReplayFast.packedGroup 2 0xc000803b014200d4006800701761b241828f41011a03dc06040018006002c056800d000e0024000800f000a03dc00886c915220f4c00f91488023003c11d800c800b003c1e98004801f0004006803b001602b4003871d0012003c5de4005801602b4004800109b2003401d869d000e234403588470382) (ReplayFast.packedGroup 1 0x430076000c00580ad001a001c00480010142001418280590119001600580ad0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45075 : (runProg 6 (evenMask 217) (s45075,get4 s45075 0) p45075).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H4 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h46 h56 h63 h64 h76 h84 h90 h93 h98 h107 h114 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u50 := (R u114 Z2560 114)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have u118 := (R u126 (R u117 (R u114 Z2803 114) 117) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s45075 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3501,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),Z4496,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5667,Z1640,Z1640⟩,⟨(R u126 Z2386 126),Z7208,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u76 Z185 76),Z3712,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z938,Z4983,Z938,Z938⟩,⟨Z1836,Z6753,Z1836,Z1836⟩,⟨Z2645,Z7422,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z362 71),Z3927,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1128 u118 118),(R Z5165 u84 84),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),Z6863,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),(R Z7588 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4235,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1365 u28 28),(R Z5356 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u107 Z2222 107),Z7016,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3322,(R Z7740 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3533,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z781 u12 12),Z4582,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1659,Z5781,Z1659,Z1659⟩,⟨(R u107 Z2432 107),Z7258,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨Z285,Z3754,Z285,Z285⟩,⟨Z977,Z5049,Z977,Z977⟩,⟨(R u98 Z1858 98),(R Z6783 u28 28),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u56 Z2672 56),Z7457,(R u56 Z2672 56),(R u56 Z2672 56)⟩⟩,⟨⟨(R u65 Z421 65),Z4094,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1167 71),Z5211,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u56 Z2044 56),Z6886,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7623,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4294 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1427,Z5431,Z1427,Z1427⟩,⟨(R u107 Z2241 107),Z7063,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3357,(R Z7766 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z802 76),(R (R Z4905 u84 84) u90 90),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u114 (R u98 Z1750 98) 114),Z6713,(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨Z2482,Z7302,Z2482,Z2482⟩⟩,⟨⟨(R u7 Z314 7),Z3828,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u93 Z1051 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u117 Z1911 117),Z6806,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),Z7496,(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4139 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u56 Z1198 56),Z5251,(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2082 u120 120),Z6913,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7668,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),Z4339,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5465,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z7111,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3413,Z7823,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z869,Z4930,Z869,Z869⟩,⟨(R Z1790 u43 43),Z6735,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2502,(R Z7360 u28 28),Z2502,Z2502⟩⟩,⟨⟨(R u71 Z331 71),Z3874,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1098 u30 30),(R Z5120 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u98 Z1961 98),Z6832,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7534,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u76 Z525 76),(R Z4182 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5305,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2136,Z6964,Z2136,Z2136⟩,⟨(R u126 Z3209 126),Z7714,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z701,Z4441,Z701,Z701⟩,⟨(R u93 Z1582 93),Z5603,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2323,Z7163,Z2323,Z2323⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3509,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4523,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1644,Z5688,Z1644,Z1644⟩,⟨(R u126 Z2393 126),(R Z7217 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3727,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z954,Z4997,Z954,Z954⟩,⟨(R u98 Z1846 98),Z6759,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2649,Z7437,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z366 71),(R Z4049 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5185 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),Z6867,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2945 57),(R Z7593 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4255 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1375,(R Z5366 u90 90),Z1375,Z1375⟩,⟨(R u107 Z2226 107),Z7020,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3327,(R Z7752 u28 28),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3550,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,Z4624,Z787,Z787⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5845,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R Z2451 u127 127),Z7274,(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨Z291,Z3759,Z291,Z291⟩,⟨Z986,(R Z5061 u84 84),Z986,Z986⟩,⟨Z1862,Z6789,Z1862,Z1862⟩,⟨(R u56 Z2683 56),Z7472,(R u56 Z2683 56),(R u56 Z2683 56)⟩⟩,⟨⟨(R u65 Z428 65),Z4114,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1174 71),Z5217,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u56 Z2049 56),Z6890,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7628,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z629,(R Z4308 u90 90),Z629,Z629⟩,⟨(R u93 Z1475 93),Z5438,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2256,Z7077,Z2256,Z2256⟩,⟨Z3375,Z7778,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R Z4910 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z6717,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨Z2487,Z7318,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z318 71),Z3833,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 (R u93 Z1058 93) 117),(R Z5089 u84 84),(R u117 (R u93 Z1058 93) 117),(R u117 (R u93 Z1058 93) 117)⟩,⟨Z1928,Z6811,Z1928,Z1928⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7502 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4146 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1203,Z5260,Z1203,Z1203⟩,⟨(R u57 Z2093 57),Z6926,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3114,(R Z7688 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z679,Z4362,Z679,Z679⟩,⟨(R u126 Z1541 126),Z5481,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u76 Z2284 76),Z7126,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3422,Z7828,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3674,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z887 u50 50),(R Z4942 u90 90),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u107 Z1799 107),Z6741,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2506,Z7388,Z2506,Z2506⟩⟩,⟨⟨(R u7 Z335 7),Z3878,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,(R Z5128 u84 84),Z1103,Z1103⟩,⟨Z1977,Z6838,Z1977,Z1977⟩,⟨(R u56 Z2884 56),Z7557,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u107 Z535 107),Z4194,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5319 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2162 u34 34) u46 46),Z6969,(R (R Z2162 u34 34) u46 46),(R (R Z2162 u34 34) u46 46)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7723,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z705,Z4451,Z705,Z705⟩,⟨(R Z1604 u127 127),Z5612,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2334,Z7167,Z2334,Z2334⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1651,Z5715,Z1651,Z1651⟩,⟨(R u63 Z2404 63),Z7241,(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3735,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z966 u84 84),Z5007,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1850,Z6766,Z1850,Z1850⟩,⟨Z2659,(R Z7447 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z370 71),(R Z4059 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R Z5197 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2956 121),Z7598,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4267 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1385,(R Z5375 u90 90),Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z7029,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3335,(R Z7757 u28 28),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3568,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z794,Z4654,Z794,Z794⟩,⟨(R u65 Z1700 65),Z6029,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z7283,Z2463,Z2463⟩⟩,⟨⟨Z295,Z3764,Z295,Z295⟩,⟨(R Z995 u28 28),(R Z5066 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1893,Z6793,Z1893,Z1893⟩,⟨(R Z2690 u50 50),Z7480,(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z440,(R Z4122 u84 84),Z440,Z440⟩,⟨Z1184,Z5237,Z1184,Z1184⟩,⟨Z2067,Z6895,Z2067,Z2067⟩,⟨(R u121 Z3048 121),Z7639,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z641 93),Z4322,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1484 93),Z5447,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2269 107),Z7088,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3382,Z7788,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z843 65),(R Z4919 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z6724,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨Z2491,Z7328,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z322 71),Z3860,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u117 (R u93 Z1067 93) 117),(R Z5094 u84 84),(R u117 (R u93 Z1067 93) 117),(R u117 (R u93 Z1067 93) 117)⟩,⟨(R Z1948 u46 46),Z6815,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 (R u56 Z2830 56) 63),Z7517,(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩⟩,⟨⟨Z493,(R Z4151 u84 84),Z493,Z493⟩,⟨(R (R Z1230 u84 84) u120 120),Z5269,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2115 121),Z6939,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u122 122),(R Z7693 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z683,Z4424,Z683,Z683⟩,⟨Z1558,Z5492,Z1558,Z1558⟩,⟨(R u76 Z2288 76),Z7138,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3428,Z7834,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z160,Z3689,Z160,Z160⟩,⟨Z917,(R Z4950 u90 90),Z917,Z917⟩,⟨Z1818,Z6745,Z1818,Z1818⟩,⟨Z2619,Z7404,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z339 7),Z3882,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1110,(R Z5136 u84 84),Z1110,Z1110⟩,⟨(R u7 Z1987 7),(R Z6843 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u56 Z2894 56),(R Z7568 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨(R u76 Z576 76),Z4211,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1312 u28 28),(R Z5340 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u98 Z2177 98),Z6987,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u126 Z3302 126),Z7728,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4474,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5630,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),Z7181,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3527,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4562,Z774,Z774⟩,⟨Z1655,Z5745,Z1655,Z1655⟩,⟨(R Z2423 u43 43),(R Z7250 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨Z267,Z3741,Z267,Z267⟩,⟨Z971,Z5029,Z971,Z971⟩,⟨Z1854,Z6775,Z1854,Z1854⟩,⟨(R Z2663 u113 113),(R Z7451 u28 28),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u1 Z392 1),Z4074,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1158 71),(R Z5203 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2038 56),Z6879,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7613,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z596 76),(R Z4283 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1391,(R Z5395 u90 90),Z1391,Z1391⟩,⟨(R u107 Z2237 107),Z7046,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3351,(R Z7762 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3574,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,Z4702,Z798,Z798⟩,⟨(R u98 Z1743 98),(R Z6309 u28 28),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7287,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z3800,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1044 u29 29),(R (R Z5075 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u117 Z1900 117),Z6801,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u114 Z2706 114),Z7484,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨Z459,(R (R Z4128 u84 84) u90 90),Z459,Z459⟩,⟨Z1193,Z5245,Z1193,Z1193⟩,⟨Z2078,Z6899,Z2078,Z2078⟩,⟨Z3071,(R Z7648 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z653,Z4327,Z653,Z653⟩,⟨(R (R u93 Z1495 93) u125 125),Z5456,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u107 Z2274 107),Z7100,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3388,Z7792,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3647,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u65 Z854 65),Z4925,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,Z6731,Z1771,Z1771⟩,⟨Z2498,(R Z7355 u28 28),Z2498,Z2498⟩⟩,⟨⟨(R u71 Z327 71),Z3864,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1080,(R Z5115 u84 84),Z1080,Z1080⟩,⟨Z1952,(R Z6819 u28 28),Z1952,Z1952⟩,⟨(R u63 Z2842 63),(R Z7526 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z4164 u84 84),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5285,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6954,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R Z3123 u122 122),Z7700,(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z689,Z4431,Z689,Z689⟩,⟨(R u63 Z1572 63),Z5591,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7154,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3445,Z7845,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3696,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z924,Z4959,Z924,Z924⟩,⟨Z1826,Z6749,Z1826,Z1826⟩,⟨Z2634,Z7416,Z2634,Z2634⟩⟩,⟨⟨(R u7 Z343 7),Z3886,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1124 u118 118),(R Z5146 u84 84),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),(R Z6847 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u56 Z2902 56) u64 64),Z7583,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z4221,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1358,(R Z5347 u90 90),Z1358,Z1358⟩,⟨(R u107 Z2217 107),(R Z6996 u28 28),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3317,(R Z7735 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4487,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1634,Z5656,Z1634,Z1634⟩,⟨(R u126 Z2377 126),Z7197,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3503,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),Z4506,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1641,Z5670,Z1641,Z1641⟩,⟨(R u126 Z2388 126),Z7210,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R Z190 u84 84),Z3713,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z940,Z4986,Z940,Z940⟩,⟨Z1837,(R Z6754 u28 28),Z1837,Z1837⟩,⟨Z2646,(R Z7424 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z363 71),Z3931,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1129,(R Z5170 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2012 71),Z6864,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),(R Z7590 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4247,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1369,(R Z5358 u90 90),Z1369,Z1369⟩,⟨(R u107 Z2223 107),Z7017,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3323,(R Z7749 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3534,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z782,Z4583,Z782,Z782⟩,⟨(R u1 Z1672 1),Z5818,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2434 107),Z7260,(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨Z287,Z3756,Z287,Z287⟩,⟨Z980,(R (R Z5057 u84 84) u90 90),Z980,Z980⟩,⟨(R u98 Z1859 98),Z6786,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u56 Z2673 56),Z7458,(R u56 Z2673 56),(R u56 Z2673 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4095,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1169 71),Z5212,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u56 Z2046 56),Z6887,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u57 Z3020 57),Z7624,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z621,(R Z4295 u90 90),Z621,Z621⟩,⟨(R u76 Z1430 76),Z5433,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2242,Z7064,Z2242,Z2242⟩,⟨Z3359,(R Z7768 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3613,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u76 Z803 76),(R Z4906 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u98 Z1751 98),Z6714,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2484,Z7303,Z2484,Z2484⟩⟩,⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u117 Z1053 117),(R (R Z5081 u84 84) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1914 117),Z6807,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7497,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4142 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u56 Z1200 56),Z5253,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2083,Z6920,Z2083,Z2083⟩,⟨(R (R Z3097 u28 28) u64 64),Z7678,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4342,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5466,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2280,Z7121,Z2280,Z2280⟩,⟨Z3415,Z7824,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z875,Z4935,Z875,Z875⟩,⟨(R Z1791 u43 43),Z6737,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2503,Z7365,Z2503,Z2503⟩⟩,⟨⟨(R u71 Z332 71),Z3875,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1100 u30 30),(R Z5122 u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u98 Z1963 98),Z6834,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u56 Z2879 56),Z7547,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z4183 u84 84),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u121 Z1276 121),(R Z5314 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u34 34) u46 46),Z6965,(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7715,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨Z702,Z4442,Z702,Z702⟩,⟨Z1585,Z5606,Z1585,Z1585⟩,⟨Z2325,Z7164,Z2325,Z2325⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z746 71),Z4524,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1646,Z5691,Z1646,Z1646⟩,⟨(R u126 Z2394 126),Z7220,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3729,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z958,Z5000,Z958,Z958⟩,⟨(R u98 Z1847 98),Z6760,(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2656,Z7439,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z367 71),(R Z4050 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),(R Z5193 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z6869,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2946 57),(R Z7594 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z589 76),(R Z4263 u90 90),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1376,(R Z5368 u90 90),Z1376,Z1376⟩,⟨(R u107 Z2228 107),Z7023,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3328,(R Z7753 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4631,Z788,Z788⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5961,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2454,Z7275,Z2454,Z2454⟩⟩,⟨⟨Z292,Z3760,Z292,Z292⟩,⟨Z989,(R Z5062 u84 84),Z989,Z989⟩,⟨Z1863,Z6790,Z1863,Z1863⟩,⟨(R u56 Z2684 56),Z7473,(R u56 Z2684 56),(R u56 Z2684 56)⟩⟩,⟨⟨(R u65 Z430 65),Z4115,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1175 71),Z5220,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2052,(R Z6891 u28 28),Z2052,Z2052⟩,⟨(R u57 Z3033 57),Z7630,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4318,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1476 93),Z5441,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2259,Z7078,Z2259,Z2259⟩,⟨Z3376,Z7780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R Z4911 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z6718,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨Z2488,(R Z7322 u28 28),Z2488,Z2488⟩⟩,⟨⟨(R u71 Z319 71),Z3854,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1060 93),(R Z5090 u84 84),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1934,Z6812,Z1934,Z1934⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7505,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4148 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1210,Z5261,Z1210,Z1210⟩,⟨(R u57 Z2100 57),Z6927,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3115,(R Z7690 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z680,Z4363,Z680,Z680⟩,⟨(R u126 Z1542 126),Z5483,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2285,(R Z7130 u28 28),Z2285,Z2285⟩,⟨Z3424,Z7829,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u114 Z897 114),(R Z4944 u90 90),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u107 Z1805 107),Z6742,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u114 (R u98 Z2602 98) 114),Z7389,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨(R u7 Z336 7),Z3879,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1104,(R Z5130 u84 84),Z1104,Z1104⟩,⟨(R u7 Z1981 7),(R Z6839 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u56 Z2885 56),Z7559,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u76 Z573 76),Z4195,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1296,(R Z5320 u90 90),Z1296,Z1296⟩,⟨(R u98 Z2164 98),(R Z6972 u28 28),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7724,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨Z2336,Z7168,Z2336,Z2336⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z4546,Z754,Z754⟩,⟨Z1652,Z5725,Z1652,Z1652⟩,⟨(R u63 Z2409 63),Z7243,(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3737,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z967 u84 84),Z5010,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1851,(R Z6769 u28 28),Z1851,Z1851⟩,⟨(R Z2660 u113 113),(R Z7448 u28 28),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨Z386,Z4062,Z386,Z386⟩,⟨(R u7 Z1146 7),(R Z5198 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,Z6876,Z2030,Z2030⟩,⟨(R u121 Z2957 121),Z7600,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4271 u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1388,(R Z5377 u90 90),Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z7031,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3337,(R Z7759 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3569,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4655,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1703 65),Z6081,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z7284,Z2472,Z2472⟩⟩,⟨⟨Z296,Z3784,Z296,Z296⟩,⟨(R Z996 u28 28),(R Z5068 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1894 u53 53),Z6795,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u114 Z2694 114),Z7481,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z446,(R Z4123 u84 84),Z446,Z446⟩,⟨Z1187,Z5239,Z1187,Z1187⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7645 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u93 Z644 93),Z4323,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1485 93),Z5449,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u107 Z2271 107),Z7090,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3384,Z7789,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z845 65),(R Z4921 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1760 98),Z6726,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2493,Z7337,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z324 71),Z3861,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1076,(R Z5095 u84 84),Z1076,Z1076⟩,⟨(R (R Z1949 u34 34) u46 46),Z6816,(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u56 Z2832 56),Z7518,(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4159 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5270,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),Z6941,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3119 u122 122),(R Z7695 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z684,Z4427,Z684,Z684⟩,⟨(R u63 Z1560 63),Z5501,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2295,Z7140,Z2295,Z2295⟩,⟨Z3430,Z7835,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3690,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z918,Z4954,Z918,Z918⟩,⟨Z1823,Z6746,Z1823,Z1823⟩,⟨Z2620,Z7406,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z340 7),Z3883,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1113,(R Z5138 u84 84),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R Z6844 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u56 Z2897 56),Z7571,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u76 Z577 76),Z4213,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5342 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u98 Z2180 98),Z6988,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u126 Z3303 126),Z7729,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4482,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5633,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2345 u125 125),Z7183,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3528,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z4564,Z778,Z778⟩,⟨Z1656,Z5766,Z1656,Z1656⟩,⟨(R u107 Z2428 107),(R Z7252 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨Z268,Z3750,Z268,Z268⟩,⟨Z973,Z5034,Z973,Z973⟩,⟨(R u98 Z1855 98),Z6779,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2665 u113 113),(R Z7452 u28 28),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u1 Z398 1),Z4083,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1161 71),(R Z5206 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2041,Z6881,Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7614,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z597 76),(R Z4284 u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1392,(R Z5398 u90 90),Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z7048,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3352,(R Z7763 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3575,Z35,Z35⟩,⟨Z799,Z4703,Z799,Z799⟩,⟨(R u114 (R u98 Z1744 98) 114),(R Z6409 u28 28),(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R Z2479 u64 64),Z7288,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z3823,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1046 u53 53),(R (R Z5076 u84 84) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1902,Z6802,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),Z7490,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4130 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u56 Z1195 56),Z5247,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R Z2079 u120 120),Z6900,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3079,(R Z7649 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z654,Z4330,Z654,Z654⟩,⟨(R (R u93 Z1496 93) u125 125),Z5457,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u107 (R u76 Z2275 76) 107),Z7102,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3390,Z7793,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3649,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z859 u113 113),Z4926,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R Z1787 u43 43),Z6732,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2499,(R Z7356 u28 28),Z2499,Z2499⟩⟩,⟨⟨(R u71 Z328 71),Z3866,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1082,(R Z5116 u84 84),Z1082,Z1082⟩,⟨Z1954,Z6822,Z1954,Z1954⟩,⟨(R u63 Z2843 63),(R Z7527 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4170 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1235,Z5287,Z1235,Z1235⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6955,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7701,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z692,Z4432,Z692,Z692⟩,⟨(R Z1574 u29 29),Z5593,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7155,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3446,Z7846,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3707,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z926,Z4961,Z926,Z926⟩,⟨Z1827,Z6750,Z1827,Z1827⟩,⟨Z2635,Z7418,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z344 7),(R Z3903 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1125 u118 118),(R Z5150 u84 84),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z6849,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u56 Z2903 56) u64 64),Z7584,(R (R u56 Z2903 56) u64 64),(R (R u56 Z2903 56) u64 64)⟩⟩,⟨⟨(R u76 Z581 76),Z4223,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1361,(R Z5350 u90 90),Z1361,Z1361⟩,⟨(R u107 Z2219 107),(R Z6997 u28 28),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3318,(R Z7736 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4493,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5658,Z1637,Z1637⟩,⟨(R u126 Z2380 126),Z7198,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3505,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),Z4508,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1642,Z5682,Z1642,Z1642⟩,⟨(R u126 Z2390 126),Z7211,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z194,Z3715,Z194,Z194⟩,⟨Z942,Z4989,Z942,Z942⟩,⟨Z1838,Z6757,Z1838,Z1838⟩,⟨Z2647,Z7427,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z364 71),Z3947,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1132 7),(R Z5173 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),Z6865,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z7591 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4248,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1372,(R Z5361 u90 90),Z1372,Z1372⟩,⟨(R u107 Z2224 107),Z7018,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3325,(R Z7750 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3545,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z783 u12 12),Z4584,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1674 1),Z5821,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2438 107),Z7272,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z288,Z3757,Z288,Z288⟩,⟨Z982,(R Z5058 u84 84),Z982,Z982⟩,⟨(R u98 Z1860 98),Z6787,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2674,Z7469,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z424 65),Z4102,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1171 71),Z5214,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u56 Z2047 56),Z6888,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3022 57),Z7625,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4306 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u76 Z1439 76),Z5435,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2253,(R Z7072 u28 28),Z2253,Z2253⟩,⟨Z3372,Z7776,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3614,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,(R Z4908 u84 84),Z808,Z808⟩,⟨(R u114 (R u98 Z1752 98) 114),Z6715,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨Z2485,Z7304,Z2485,Z2485⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u93 Z1054 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1919,(R Z6808 u28 28),Z1919,Z1919⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),Z7498,(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨Z473,(R Z4143 u84 84),Z473,Z473⟩,⟨(R u56 Z1201 56),Z5256,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨(R u57 Z2089 57),(R Z6922 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3104,Z7679,Z3104,Z3104⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4343,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5468,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u76 Z2281 76),Z7123,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3418,Z7825,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z878,(R Z4937 u90 90),Z878,Z878⟩,⟨(R u107 Z1793 107),(R Z6738 u28 28),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2504,Z7377,Z2504,Z2504⟩⟩,⟨⟨(R u71 Z333 71),Z3876,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1101 u30 30),(R Z5125 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u98 Z1968 98),Z6835,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u56 Z2881 56),Z7548,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z4184 u84 84),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u121 Z1277 121),(R Z5315 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2159 u46 46),Z6966,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 Z3229 63),Z7716,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z703,Z4443,Z703,Z703⟩,⟨(R u93 Z1590 93),Z5609,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2330,Z7165,Z2330,Z2330⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3512,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),Z4526,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5700,Z1649,Z1649⟩,⟨Z2396,Z7222,Z2396,Z2396⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3732,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z961,Z5002,Z961,Z961⟩,⟨(R u98 Z1848 98),Z6762,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2657,Z7440,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z368 71),(R Z4052 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5195 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2021 71),Z6870,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2947 57),(R Z7595 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z590 76),(R Z4264 u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1379,(R Z5371 u90 90),Z1379,Z1379⟩,⟨(R u107 Z2230 107),Z7027,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3331,(R Z7754 u28 28),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z790 76),Z4643,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5989 u28 28),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2459,Z7276,Z2459,Z2459⟩⟩,⟨⟨Z293,Z3762,Z293,Z293⟩,⟨(R Z992 u28 28),(R Z5063 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1869,Z6791,Z1869,Z1869⟩,⟨(R u56 Z2685 56),Z7474,(R u56 Z2685 56),(R u56 Z2685 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4116,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5235,Z1182,Z1182⟩,⟨Z2058,Z6892,Z2058,Z2058⟩,⟨(R u121 Z3046 121),Z7632,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,Z4319,Z632,Z632⟩,⟨(R u93 Z1479 93),Z5443,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7082,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3378,Z7782,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R Z4913 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1756 98),Z6720,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2489,Z7325,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z320 71),Z3858,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1062 117),(R Z5091 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z1945 u34 34) u46 46),Z6813,(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u62 Z2792 62),(R Z7512 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z484,(R Z4149 u84 84),Z484,Z484⟩,⟨Z1222,Z5263,Z1222,Z1222⟩,⟨(R u57 Z2102 57),Z6928,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3116,(R Z7691 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z681,Z4421,Z681,Z681⟩,⟨(R u126 Z1546 126),Z5486,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u76 Z2286 76),(R Z7132 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3425,Z7830,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3677,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u114 Z909 114),(R Z4945 u90 90),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u107 Z1808 107),Z6743,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),Z7390,(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122),(R (R (R u114 (R Z2608 u113 113) 114) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),Z3880,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1105,(R Z5131 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R Z6841 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u56 Z2888 56),Z7561,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u76 Z574 76),Z4203,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5322 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u98 Z2171 98),(R Z6982 u28 28),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7725,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z4463,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5625,Z1614,Z1614⟩,⟨Z2339,Z7170,Z2339,Z2339⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3522,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z4547,Z758,Z758⟩,⟨Z1653,Z5730,Z1653,Z1653⟩,⟨(R u63 Z2411 63),Z7244,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3738,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z968 u84 84),Z5016,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1852,Z6772,Z1852,Z1852⟩,⟨(R Z2661 u113 113),(R Z7449 u28 28),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨Z387,Z4063,Z387,Z387⟩,⟨(R u7 Z1148 7),(R Z5200 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2033 56),Z6877,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u121 Z2963 121),Z7601,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4274 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1389,(R Z5380 u90 90),Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z7032,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3339,(R Z7760 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3570,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4666,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u98 Z1739 98),Z6269,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7285,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z297,Z3787,Z297,Z297⟩,⟨Z1023,(R Z5071 u84 84),Z1023,Z1023⟩,⟨(R Z1897 u53 53),(R Z6796 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u114 Z2695 114),Z7482,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z457,(R (R Z4126 u84 84) u90 90),Z457,Z457⟩,⟨(R u56 Z1189 56),Z5240,(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨Z2074,Z6897,Z2074,Z2074⟩,⟨(R u121 Z3059 121),(R Z7646 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z647,Z4324,Z647,Z647⟩,⟨(R u93 Z1487 93),Z5452,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u107 (R u76 Z2272 76) 107),Z7096,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3385,Z7790,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3644,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u65 Z849 65),Z4922,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,Z6727,Z1765,Z1765⟩,⟨Z2495,Z7346,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z325 71),Z3862,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1077,(R Z5097 u84 84),Z1077,Z1077⟩,⟨(R (R Z1950 u34 34) u46 46),Z6817,(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7520,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4162 u84 84),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1232 u120 120),Z5272,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2119 121),Z6942,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u122 122),(R Z7696 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z686,Z4429,Z686,Z686⟩,⟨(R u63 Z1562 63),Z5587,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,⟨Z3441,Z7843,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3691,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z919,Z4956,Z919,Z919⟩,⟨Z1824,Z6747,Z1824,Z1824⟩,⟨Z2623,Z7409,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z341 7),Z3884,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1114,(R Z5140 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z6845 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u56 Z2899 56) u64 64),(R Z7578 u28 28),(R (R u56 Z2899 56) u64 64),(R (R u56 Z2899 56) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),Z4214,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1341,(R Z5344 u90 90),Z1341,Z1341⟩,⟨(R Z2185 u122 122),(R Z6994 u28 28),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u126 Z3306 126),Z7732,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4485,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5636,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2346 u125 125),(R Z7192 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3530,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z779 u12 12),Z4570,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1657,Z5769,Z1657,Z1657⟩,⟨Z2429,(R Z7254 u28 28),Z2429,Z2429⟩⟩,⟨⟨Z269,Z3752,Z269,Z269⟩,⟨Z974,Z5037,Z974,Z974⟩,⟨(R u98 Z1856 98),Z6780,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2666,Z7454,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z4091,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1163 71),Z5209,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u56 Z2042 56),Z6884,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7615,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z598 76),(R Z4286 u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1393,(R Z5401 u90 90),Z1393,Z1393⟩,⟨(R u107 Z2239 107),(R Z7058 u28 28),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3353,(R Z7764 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3579,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z4704,Z800,Z800⟩,⟨(R u114 (R u98 Z1746 98) 114),(R Z6493 u28 28),(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7297 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z3826,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1047 u29 29) u53 53),(R (R Z5077 u84 84) u90 90),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨(R u117 Z1903 117),Z6803,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2761 117),(R Z7491 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4131 u84 84),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1196,Z5248,Z1196,Z1196⟩,⟨(R Z2080 u120 120),Z6910,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R Z3092 u64 64),(R Z7650 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z657,Z4331,Z657,Z657⟩,⟨(R (R u93 Z1497 93) u125 125),Z5459,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u107 Z2276 107),Z7103,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3395,Z7819,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z88,Z88⟩,⟨Z864,Z4927,Z864,Z864⟩,⟨Z1788,Z6733,Z1788,Z1788⟩,⟨Z2500,(R Z7357 u28 28),Z2500,Z2500⟩⟩,⟨⟨(R u71 Z329 71),Z3868,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1088,(R Z5117 u84 84),Z1088,Z1088⟩,⟨(R u98 Z1955 98),(R Z6829 u28 28),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u117 Z2863 117),(R Z7529 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4171 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1239 57),Z5290,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z6957,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3202 126),Z7712,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z693,Z4439,Z693,Z693⟩,⟨(R u93 Z1580 93),Z5596,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7156,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3449,Z7849,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3708,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z928,Z4964,Z928,Z928⟩,⟨Z1828,Z6751,Z1828,Z1828⟩,⟨Z2638,Z7419,Z2638,Z2638⟩⟩,⟨⟨Z360,Z3915,Z360,Z360⟩,⟨(R Z1126 u118 118),(R Z5152 u84 84),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z6851,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u56 Z2904 56) u64 64),Z7586,(R (R u56 Z2904 56) u64 64),(R (R u56 Z2904 56) u64 64)⟩⟩,⟨⟨(R u76 Z582 76),Z4226,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R Z1363 u28 28),(R Z5352 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2220 107),(R Z6998 u28 28),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3319,(R Z7737 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4494,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,Z5661,Z1638,Z1638⟩,⟨(R u126 Z2382 126),Z7199,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z4515,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1643,Z5685,Z1643,Z1643⟩,⟨(R u126 Z2391 126),Z7216,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3725,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z943,Z4995,Z943,Z943⟩,⟨(R u98 Z1845 98),Z6758,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2648,(R Z7434 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u71 Z365 71),Z3967,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1135 7),(R Z5176 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),(R Z7592 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4254 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1373,(R Z5365 u90 90),Z1373,Z1373⟩,⟨(R u107 Z2225 107),Z7019,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3326,(R Z7751 u28 28),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3547,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z784 u12 12),Z4623,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u1 Z1675 1),Z5830,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u107 Z2440 107),Z7273,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z289,Z3758,Z289,Z289⟩,⟨Z983,(R Z5060 u84 84),Z983,Z983⟩,⟨Z1861,Z6788,Z1861,Z1861⟩,⟨Z2675,Z7470,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z427 65),Z4103,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1172 71),Z5215,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6889,Z2048,Z2048⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7627,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z628 93),(R Z4307 u90 90),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5436,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2254,Z7075,Z2254,Z2254⟩,⟨Z3373,Z7777,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3615,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R Z4909 u84 84),Z811,Z811⟩,⟨(R u98 Z1753 98),Z6716,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2486,Z7313,Z2486,Z2486⟩⟩,⟨⟨(R u7 Z317 7),Z3831,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1056 117),(R (R Z5086 u84 84) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7499,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4144 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u56 Z1202 56),Z5258,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2091 57),Z6925,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3106,Z7683,Z3106,Z3106⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4350,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5471,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u76 Z2283 76),Z7124,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3420,Z7827,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3672,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z885,(R Z4939 u90 90),Z885,Z885⟩,⟨(R u107 Z1796 107),Z6739,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2505,Z7378,Z2505,Z2505⟩⟩,⟨⟨Z334,Z3877,Z334,Z334⟩,⟨(R Z1102 u30 30),(R Z5127 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z1974 u118 118),Z6837,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u56 Z2882 56),Z7550,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z531,(R Z4191 u90 90),Z531,Z531⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5317 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2161 u34 34) u46 46),Z6967,(R (R Z2161 u34 34) u46 46),(R (R Z2161 u34 34) u46 46)⟩,⟨(R u63 Z3231 63),Z7717,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z704,Z4450,Z704,Z704⟩,⟨(R u93 Z1591 93),Z5610,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2332,Z7166,Z2332,Z2332⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4527,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1650,Z5710,Z1650,Z1650⟩,⟨Z2401,Z7223,Z2401,Z2401⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3733,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z964 u84 84),Z5004,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1849,Z6764,Z1849,Z1849⟩,⟨Z2658,(R Z7446 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z369 71),Z4055,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),(R Z5196 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2022 71),Z6874,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7596 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4266 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1381,(R Z5374 u90 90),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z7028,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3333,(R Z7756 u28 28),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3566,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),Z4644,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1698 65),Z6001,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z7278,Z2461,Z2461⟩⟩,⟨⟨Z294,Z3763,Z294,Z294⟩,⟨(R Z994 u28 28),(R Z5065 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1871,Z6792,Z1871,Z1871⟩,⟨Z2686,Z7479,Z2686,Z2686⟩⟩,⟨⟨Z436,(R Z4121 u84 84),Z436,Z436⟩,⟨Z1183,Z5236,Z1183,Z1183⟩,⟨Z2061,Z6894,Z2061,Z2061⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7636,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u93 Z635 93),Z4321,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1481 93),Z5444,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2267 u12 12) u43 43),Z7084,(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨Z3380,Z7787,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3619,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u65 Z840 65),(R Z4914 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z6721 u28 28),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨Z2490,Z7327,Z2490,Z2490⟩⟩,⟨⟨(R u71 Z321 71),Z3859,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 (R u93 Z1064 93) 117),(R Z5092 u84 84),(R u117 (R u93 Z1064 93) 117),(R u117 (R u93 Z1064 93) 117)⟩,⟨(R (R Z1946 u34 34) u46 46),Z6814,(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨Z2825,Z7515,Z2825,Z2825⟩⟩,⟨⟨(R Z491 u90 90),(R Z4150 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1229 u84 84),Z5266,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6936 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3117,(R Z7692 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z682,Z4422,Z682,Z682⟩,⟨Z1553,Z5489,Z1553,Z1553⟩,⟨(R u76 Z2287 76),(R Z7135 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3427,Z7833,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z141,Z3679,Z141,Z141⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4947 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1814,Z6744,Z1814,Z1814⟩,⟨Z2613,Z7398,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z338 7),Z3881,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,(R Z5133 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z6842 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u56 Z2891 56),Z7564,(R u56 Z2891 56),(R u56 Z2891 56)⟩⟩,⟨⟨(R u76 Z575 76),Z4206,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5325 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u98 Z2173 98),Z6985,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7727,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z4470,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5627,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2342 u125 125),(R Z7178 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3524,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z761,Z4560,Z761,Z761⟩,⟨Z1654,Z5736,Z1654,Z1654⟩,⟨(R u63 Z2415 63),Z7247,(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z247,Z3739,Z247,Z247⟩,⟨Z969,Z5019,Z969,Z969⟩,⟨Z1853,Z6774,Z1853,Z1853⟩,⟨(R Z2662 u113 113),(R Z7450 u28 28),(R Z2662 u113 113),(R Z2662 u113 113)⟩⟩,⟨⟨(R u1 Z389 1),Z4071,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1149 7),(R Z5201 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2036 56),Z6878,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),Z7612,(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4275 u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1390,(R Z5392 u90 90),Z1390,Z1390⟩,⟨(R u107 Z2236 107),Z7036,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3341,(R Z7761 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3572,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4667,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u114 (R u98 Z1741 98) 114),Z6273,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7286,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z298,Z3789,Z298,Z298⟩,⟨Z1024,(R (R Z5073 u84 84) u90 90),Z1024,Z1024⟩,⟨Z1899,Z6799,Z1899,Z1899⟩,⟨Z2700,Z7483,Z2700,Z2700⟩⟩,⟨⟨Z458,(R (R Z4127 u84 84) u90 90),Z458,Z458⟩,⟨(R u56 Z1191 56),Z5242,(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2077 u120 120),Z6898,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7647 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z652,Z4326,Z652,Z652⟩,⟨(R u93 Z1490 93),Z5454,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u107 Z2273 107),(R Z7097 u28 28),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3386,Z7791,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3645,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z851 65),Z4924,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,Z6729,Z1768,Z1768⟩,⟨Z2497,Z7349,Z2497,Z2497⟩⟩,⟨⟨(R u71 Z326 71),Z3863,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1079,(R Z5100 u84 84),Z1079,Z1079⟩,⟨(R u98 Z1951 98),Z6818,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u63 (R u56 Z2834 56) 63),(R Z7524 u28 28),(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R Z4163 u84 84),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5275,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6943,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R Z3121 u122 122),Z7698,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z687,Z4430,Z687,Z687⟩,⟨(R u63 Z1571 63),Z5588,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7153,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3443,Z7844,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z164,Z3692,Z164,Z164⟩,⟨Z922,Z4958,Z922,Z922⟩,⟨Z1825,Z6748,Z1825,Z1825⟩,⟨Z2632,(R Z7413 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z342 7),Z3885,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1116,(R Z5141 u84 84),Z1116,Z1116⟩,⟨(R u7 Z1993 7),(R Z6846 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u56 Z2900 56) u64 64),Z7581,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z4215,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1355,(R Z5345 u90 90),Z1355,Z1355⟩,⟨(R u107 Z2216 107),(R Z6995 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7734 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4486,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5645,Z1633,Z1633⟩,⟨(R Z2347 u125 125),Z7195,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3531,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z4571,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1658,Z5772,Z1658,Z1658⟩,⟨Z2431,(R Z7255 u28 28),Z2431,Z2431⟩⟩,⟨⟨Z270,Z3753,Z270,Z270⟩,⟨Z976,Z5040,Z976,Z976⟩,⟨(R u98 Z1857 98),Z6782,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u56 Z2671 56),Z7456,(R u56 Z2671 56),(R u56 Z2671 56)⟩⟩,⟨⟨(R u65 Z418 65),Z4092,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1165 71),Z5210,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2043,Z6885,Z2043,Z2043⟩,⟨Z3018,Z7616,Z3018,Z3018⟩⟩,⟨⟨Z599,(R Z4288 u90 90),Z599,Z599⟩,⟨(R u76 Z1426 76),(R Z5410 u90 90),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u107 Z2240 107),Z7061,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3355,(R Z7765 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z801 76),(R Z4904 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u98 Z1749 98),Z6525,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2481,Z7300,Z2481,Z2481⟩⟩,⟨⟨(R u7 Z309 7),Z3827,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1049 u29 29) u53 53),(R (R Z5078 u84 84) u90 90),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u117 Z1905 117),Z6804,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),Z7494,(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z463 u12 12),(R Z4138 u84 84),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u56 Z1197 56),Z5250,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2081 u120 120),Z6912,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7667,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z663,Z4332,Z663,Z663⟩,⟨(R (R u93 Z1498 93) u125 125),Z5462,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z7105,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z3412,Z7821,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z866,Z4929,Z866,Z866⟩,⟨(R Z1789 u43 43),Z6734,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2501,(R Z7359 u28 28),Z2501,Z2501⟩⟩,⟨⟨(R u71 Z330 71),Z3873,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1097 u30 30),(R Z5119 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u98 Z1957 98),Z6830,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u117 Z2864 117),Z7532,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4172 u84 84),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R u57 Z1245 57),Z5296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2128 121),(R Z6961 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3203 126),Z7713,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z695,Z4440,Z695,Z695⟩,⟨(R u93 Z1581 93),Z5598,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2321 u61 61),Z7158,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3451⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3710,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z935,Z4979,Z935,Z935⟩,⟨Z1835,Z6752,Z1835,Z1835⟩,⟨Z2644,Z7421,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z361 71),Z3923,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1127 u118 118),(R Z5155 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),Z6852,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2933 57),Z7587,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4227,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R Z1364 u28 28),(R Z5353 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2221 107),(R Z6999 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3321,(R Z7739 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z733 71),Z4495,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1639,Z5665,Z1639,Z1639⟩,⟨(R u126 Z2384 126),Z7201,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45075 ok45075)
