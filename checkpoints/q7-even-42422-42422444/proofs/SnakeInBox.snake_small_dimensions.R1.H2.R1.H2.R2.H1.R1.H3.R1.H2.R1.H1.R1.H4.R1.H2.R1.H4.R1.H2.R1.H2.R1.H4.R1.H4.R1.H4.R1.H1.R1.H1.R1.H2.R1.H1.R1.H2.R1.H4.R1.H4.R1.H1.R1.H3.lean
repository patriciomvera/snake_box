import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s21013 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1026932871938015272) (lf 57349) (lf 57349)) (node (lf 792728653582860428) (lf 5903624713299868942348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 936857586492899398) (lf 1777753) (lf 1777753)) (lf 3522841)) (node (node (lf 95118293082253) (lf 15704342586) (lf 95118293082253) (lf 95118293082253)) (node (lf 5570617411) (lf 8191327223218675843084) (lf 5570617411) (lf 5570617411)) (lf 14967038111) (lf 3490133)) (node (node (lf 5838921751) (lf 8486511192379956658252) (lf 5838921751) (lf 5838921751)) (node (lf 12101460469257547055112) (lf 7305658333195195957270) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 136354878750920) (lf 112159246352424)) (node (node (lf 12819095703) (lf 7305631303900850290696) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 7969759141945038684196) (lf 7449731147) (lf 7449731147)) (lf 958549) (lf 774704901707366428))) (node (node (node (lf 1409359877) (lf 112161729380396) (lf 1409359877) (lf 1409359877)) (node (lf 11879702695) (lf 6272568601973985820684) (lf 11879702695) (lf 11879702695)) (node (lf 8120901717) (lf 8191246189211708604484) (lf 8120901717) (lf 8120901717)) (lf 3227943)) (node (node (lf 1302673) (lf 123158724870216) (lf 1302673) (lf 1302673)) (node (lf 125907571876035) (lf 7231844334202947633172) (lf 125907571876035) (lf 125907571876035)) (lf 123710025179297) (lf 3506533)) (node (node (lf 1261056276323008520) (lf 5460866824533992112136) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 7969930299079227113608) (lf 7674737329858134196246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7315742821) (lf 112159514787898)) (node (node (lf 6644097059) (lf 7305658325498614562824) (lf 6644097059) (lf 6644097059)) (node (lf 53331750363153) (lf 828755801064947750) (lf 53331750363153) (lf 53331750363153)) (lf 17249018073) (lf 117658213859356))) (node (node (node (lf 1105927) (lf 14227767350) (lf 1105927) (lf 1105927)) (node (lf 11879686289) (lf 828750301761896460) (lf 11879686289) (lf 11879686289)) (lf 1117015867454570696) (lf 3424567)) (node (node (lf 5435957261) (lf 128657088397396) (lf 5435957261) (lf 5435957261)) (node (lf 8412634141899923931268) (lf 7305703368091958116372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6913040483) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 828743704423596040) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 42336231399437) (lf 8191120065332397817882) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 15435874315)) (node (node (lf 126455515504774) (lf 882806691161735176) (lf 126455515504774) (lf 126455515504774)) (node (lf 5704933395) (lf 7674737338654227218470) (lf 5704933395) (lf 5704933395)) (lf 210014640521278) (lf 8412724189696705167388))) (node (node (node (lf 900799099506311300) (lf 963886874261880886) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1414164371814563866) (lf 7010555458514021908492) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 1843421) (lf 3195211)) (node (node (lf 14027202705) (lf 136355146301546) (lf 14027202705) (lf 14027202705)) (node (lf 8486430125394151096454) (lf 7674755343157132083220) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 61029808136231) (lf 3539325)) (node (node (lf 2214846487) (lf 7453160220494521352200) (lf 2214846487) (lf 2214846487)) (node (lf 121510062301325) (lf 999900283084193824) (lf 121510062301325) (lf 121510062301325)) (lf 1941713) (lf 1008922873824018516)) (node (node (lf 1053937981860438154) (lf 8191237149027105013768) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 52232775721031) (lf 7674728336952530599984) (lf 52232775721031) (lf 52232775721031)) (lf 3178765) (lf 109955995090984)))) (node (node (node (node (lf 155659) (lf 1117015860944044072) (lf 155659) (lf 155659)) (node (lf 1062946280693858444) (lf 6493920523659648335884) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973401685) (lf 999913478834339920) (lf 5973401685) (lf 5973401685)) (lf 3277083)) (node (node (lf 112711552966797) (lf 1008916274136809530) (lf 112711552966797) (lf 112711552966797)) (node (lf 13624729795) (lf 7231799298206673846292) (lf 13624729795) (lf 13624729795)) (lf 53332690018337) (lf 3211615)) (node (node (lf 14362534022) (lf 9150548947436481200212) (lf 14362534022) (lf 14362534022)) (node (lf 110514274869385) (lf 855785094336987158) (lf 110514274869385) (lf 110514274869385)) (lf 13355938164705535475786) (lf 123154362794024)) (node (node (lf 6509830173) (lf 8781370829800298774536) (lf 6509830173) (lf 6509830173)) (node (lf 14027448523) (lf 7969786163542802956324) (lf 14027448523) (lf 14027448523)) (lf 8121147447) (lf 10469425180))) (node (node (node (lf 4630618117) (lf 125355869110316) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 6125012663782550487052) (lf 12819226795) (lf 12819226795)) (node (lf 8120901705) (lf 8191327254005001420868) (lf 8120901705) (lf 8120901705)) (lf 3457321)) (node (node (lf 1695883) (lf 136352864600136) (lf 1695883) (lf 1695883)) (node (lf 117111747322053) (lf 8191075026037589147668) (lf 117111747322053) (lf 117111747322053)) (lf 123709890961569) (lf 3457383)) (node (node (lf 10404098780955983101962) (lf 6493884492663606050824) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12175328513094792527882) (lf 8191291199919214952470) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7315693613) (lf 13690830859)) (node (node (lf 11611185285) (lf 8191102041038283653128) (lf 11611185285) (lf 11611185285)) (node (lf 12396644407632502259728) (lf 855785095410728998) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140754200232120) (lf 128653330300956))) (node (node (node (lf 581639) (lf 15435874358) (lf 581639) (lf 581639)) (node (lf 1351829) (lf 7453205258689818394636) (lf 1351829) (lf 1351829)) (lf 14966939803) (lf 3391803)) (node (node (lf 3288604689) (lf 126458199326806) (lf 3288604689) (lf 3288604689)) (node (lf 1630279) (lf 891813891221798932) (lf 1630279) (lf 1630279)) (lf 13134604257418382426180) (lf 3449251)) (node (node (lf 88521223397517) (lf 7453151213295266594824) (lf 88521223397517) (lf 88521223397517)) (node (lf 100344827939107644646129676) (lf 7969903251635556663322) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16040943847) (lf 16643981319)) (node (node (lf 26940786663461) (lf 999900281473581064) (lf 26940786663461) (lf 26940786663461)) (node (lf 102762974726248130400632852) (lf 7969786166841337839658) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3195139) (lf 918828887084204072))) (node (node (node (lf 221195) (lf 1117009263874179126) (lf 221195) (lf 221195)) (node (lf 34638576148527) (lf 7674638245168773726220) (lf 34638576148527) (lf 34638576148527)) (lf 15101305045) (lf 3391821)) (node (node (lf 5570224147) (lf 8412670170690432434248) (lf 5570224147) (lf 5570224147)) (node (lf 1646665) (lf 8191327227616722354196) (lf 1646665) (lf 1646665)) (lf 13208400238163494748198) (lf 3441023)) (node (node (lf 4228112411) (lf 8781325793804024987656) (lf 4228112411) (lf 4228112411)) (node (lf 8707854109071898132676) (lf 7305793446681575456800) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2105521) (lf 1035945571099918422)) (node (node (lf 26941055131685) (lf 7969885227341442498568) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 8191327243009885143088) (lf 52232641372183) (lf 52232641372183)) (lf 3293453) (lf 14362001448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053936877918666796) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449485359) (lf 7305577262904345001996) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882121) (lf 7674737351848366751806) (lf 66526426882121) (lf 66526426882121)) (lf 3440925)) (node (node (lf 7527046286980976582794) (lf 1008918473160097850) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 46734412161093) (lf 8191029990041315360788) (lf 46734412161093) (lf 46734412161093)) (lf 12986944728738600517712) (lf 3408225)) (node (node (lf 2214780937) (lf 9150611998930776129622) (lf 2214780937) (lf 2214780937)) (node (lf 13490512009) (lf 972878684648833046) (lf 13490512009) (lf 13490512009)) (lf 131407546245323) (lf 11543085067)) (node (node (lf 1008894837821505680) (lf 7010501413119470108680) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972619) (lf 7969849213937586257956) (lf 14966972619) (lf 14966972619)) (lf 7986798679) (lf 10469457948))) (node (node (node (lf 11074084997) (lf 8265042159511796252716) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651750) (lf 7010456379322219577356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 136904298930391) (lf 8781587036667273412678) (lf 136904298930391) (lf 136904298930391)) (lf 3440941)) (node (node (lf 1433759) (lf 125358016593996) (lf 1433759) (lf 1433759)) (node (lf 117111478853765) (lf 7305649324896429572116) (lf 117111478853765) (lf 117111478853765)) (lf 141302345441441) (lf 3457387)) (node (node (lf 1286173) (lf 7453115184498247565320) (lf 1286173) (lf 1286173)) (node (lf 129206375243971) (lf 7231844337501482516506) (lf 129206375243971) (lf 129206375243971)) (lf 15906726093) (lf 14362402902)) (node (node (lf 30239321546787) (lf 7305676339897124077576) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027432137) (lf 936849888703545382) (lf 14027432137) (lf 14027432137)) (lf 1711431637323710524) (lf 8265060165114212745244))) (node (node (node (lf 1630343) (lf 963880277192015926) (lf 1630343) (lf 1630343)) (node (lf 65424633159703) (lf 828753600296828940) (lf 65424633159703) (lf 65424633159703)) (lf 14765605018) (lf 3547567)) (node (node (lf 10805715085) (lf 126458870415456) (lf 10805715085) (lf 10805715085)) (node (lf 98530627489893313900199942) (lf 7305793440084505690132) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13134604257418382180388) (lf 3187075)) (node (node (lf 121506840682637) (lf 8781316786604770230280) (lf 121506840682637) (lf 121506840682637)) (node (lf 130306155323595) (lf 7010528447911373914144) (lf 130306155323595) (lf 130306155323595)) (lf 1076488969238724782) (lf 963880277192015879)) (node (node (lf 1333088032240467976) (lf 7674701293364533772296) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311307415701) (lf 7674737340853250474026) (lf 119311307415701) (lf 119311307415701)) (lf 3350935) (lf 1116987273641295912))) (node (node (node (lf 1269899) (lf 1117018059967332406) (lf 1269899) (lf 1269899)) (node (lf 1564830) (lf 909828289194442764) (lf 1564830) (lf 1564830)) (lf 14832803997) (lf 3211601)) (node (node (lf 14295474325) (lf 9150548940839411433544) (lf 14295474325) (lf 14295474325)) (node (lf 48933703852103) (lf 7305631311597431685142) (lf 48933703852103) (lf 48933703852103)) (lf 1892581) (lf 9060024331)) (node (node (lf 6375858207) (lf 7231817306008113594376) (lf 6375858207) (lf 6375858207)) (node (lf 8707854107422429315212) (lf 7969885240535582031904) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 974965) (lf 1117018060974129252)) (node (node (lf 26941055082509) (lf 7969903241739952013320) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610110881943) (lf 936853188446388286) (lf 122610110881943) (lf 122610110881943)) (lf 3244303) (lf 15704342568)))) (node (node (node (node (lf 1597575) (lf 918828887084318764) (lf 1597575) (lf 1597575)) (node (lf 4228243495) (lf 8191020978444014092300) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 8191327250706466537534) (lf 66526963769429) (lf 66526963769429)) (lf 3326241)) (node (node (lf 385055) (lf 1117010363385823290) (lf 385055) (lf 385055)) (node (lf 55531042021381) (lf 7453178241490100633620) (lf 55531042021381) (lf 55531042021381)) (lf 123710025212121) (lf 3375461)) (node (node (lf 5972959253) (lf 891787500862357512) (lf 5972959253) (lf 5972959253)) (node (lf 14564335817) (lf 7674728322658879438870) (lf 14564335817) (lf 14564335817)) (lf 130857723322538) (lf 1138742)) (node (node (lf 123156108116112) (lf 6494001586253917896712) (lf 123156108116112) (lf 123156108116112)) (node (lf 16040845519) (lf 7969885242734605287460) (lf 16040845519) (lf 16040845519)) (lf 1693419988264583256) (lf 1116978477548388380))) (node (node (node (lf 13221601413) (lf 9150611975841031946284) (lf 13221601413) (lf 13221601413)) (node (lf 11215841098488869093392) (lf 7674539165976971395084) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 136904298930377) (lf 3244337)) (node (node (lf 1187857) (lf 117661971955796) (lf 1187857) (lf 1187857)) (node (lf 125907840311429) (lf 7674593213570546450452) (lf 125907840311429) (lf 125907840311429)) (lf 9445746397716005191840) (lf 3482023)) (node (node (lf 51129505521691) (lf 5903624711100845686792) (lf 51129505521691) (lf 51129505521691)) (node (lf 8634004080183119200394) (lf 828755800259641370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1941677) (lf 15301640199)) (node (node (lf 88858040197222780681601030) (lf 7305703361494888349704) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15101206729) (lf 7969849215037097885734) (lf 15101206729) (lf 15101206729)) (lf 17181802716) (lf 8265096193911231774748))) (node (node (node (lf 4899282953) (lf 1008918473160097846) (lf 4899282953) (lf 4899282953)) (node (lf 34638576050203) (lf 7305676342096147333132) (lf 34638576050203) (lf 34638576050203)) (lf 6510321693) (lf 3293511)) (node (node (lf 11879456905) (lf 128658162139236) (lf 11879456905) (lf 11879456905)) (node (lf 127007083520195) (lf 7674737328758622568468) (lf 127007083520195) (lf 127007083520195)) (lf 129757741613220) (lf 3416479)) (node (node (lf 990878240020267148) (lf 828744803935240200) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 121509793849485) (lf 891813892027105312) (lf 121509793849485) (lf 121509793849485)) (lf 1958097) (lf 1053952273028038728)) (node (node (lf 90068884478223274941366282) (lf 7305793433487435923464) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 118761551593620) (lf 891813893100847152) (lf 118761551593620) (lf 118761551593620)) (lf 3383707) (lf 125351036895272))) (node (node (node (lf 42334217805837) (lf 14362001466) (lf 42334217805837) (lf 42334217805837)) (node (lf 1597507) (lf 7674728317161321299980) (lf 1597507) (lf 1597507)) (lf 6510338079) (lf 3375445)) (node (node (lf 3691175955) (lf 9150539935839179931724) (lf 3691175955) (lf 3691175955)) (node (lf 44535120437257) (lf 6493992586751244533782) (lf 44535120437257) (lf 44535120437257)) (lf 16711999689) (lf 10469212171)) (node (node (lf 14966595743) (lf 6125039683181291503624) (lf 14966595743) (lf 14966595743)) (node (lf 6376005711) (lf 828753601907441700) (lf 6376005711) (lf 6376005711)) (lf 811091) (lf 954848888546983964)) (node (node (lf 95119232770189) (lf 8191327221019652587528) (lf 95119232770189) (lf 95119232770189)) (node (lf 122060287959190) (lf 909834889216999492) (lf 122060287959190) (lf 122060287959190)) (lf 3227927) (lf 963880277192015912))))) (node (node (node (node (node (lf 286725) (lf 1035940071326973992) (lf 286725) (lf 286725)) (node (lf 1062946280693907620) (lf 6051198665889813790732) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 53332287348821) (lf 972886383511928902) (lf 53332287348821) (lf 53332287348821)) (lf 3162395)) (node (node (lf 112711552868493) (lf 16643981370) (lf 112711552868493) (lf 112711552868493)) (node (lf 6644359235) (lf 8781623033578455236620) (lf 6644359235) (lf 6644359235)) (lf 1008928926440472734) (lf 3359063)) (node (node (lf 84023517546408279781031942) (lf 8486529206778466173004) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 114912455614661) (lf 6494019608349008805910) (lf 114912455614661) (lf 114912455614661)) (lf 1925227) (lf 112155286634507)) (node (node (lf 14966579351) (lf 7453205256490795139080) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 828759099465662500) (lf 6375989319) (lf 6375989319)) (lf 991351) (lf 94568469331996))) (node (node (node (lf 2483101701) (lf 116559775957036) (lf 2483101701) (lf 2483101701)) (node (lf 12819243183) (lf 6493929530858903093260) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 8781541999571487998020) (lf 66526963769417) (lf 66526963769417)) (lf 3260711)) (node (node (lf 1433745) (lf 125357748158536) (lf 1433745) (lf 1433745)) (node (lf 117111747289283) (lf 7305631310497920057364) (lf 117111747289283) (lf 117111747289283)) (lf 141302345490641) (lf 3539301)) (node (node (lf 1269787) (lf 5682227753418909384712) (lf 1269787) (lf 1269787)) (node (lf 1663051) (lf 7969885235038023893014) (lf 1663051) (lf 1663051)) (lf 7315742797) (lf 13422878792)) (node (node (lf 1351717) (lf 7453232278088559411208) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 828759099599880230) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249018041) (lf 123155772080156))) (node (node (node (lf 73735) (lf 14362001462) (lf 73735) (lf 73735)) (node (lf 97318457409680) (lf 7010483400919983849484) (lf 97318457409680) (lf 97318457409680)) (lf 1117015867454554312) (lf 3473719)) (node (node (lf 2214731785) (lf 136353669906516) (lf 2214731785) (lf 2214731785)) (node (lf 8412670170696942895236) (lf 7674638249566820237332) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7181475939) (lf 3375481)) (node (node (lf 85837127663780156267462668) (lf 7010429355525432049672) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 44535388872717) (lf 8781415875692177211418) (lf 44535388872717) (lf 44535388872717)) (lf 7449960551) (lf 15704342535)) (node (node (lf 15436406918) (lf 891813890416492552) (lf 15436406918) (lf 15436406918)) (node (lf 5839151171) (lf 7969885243834116915238) (lf 5839151171) (lf 5839151171)) (lf 2105593) (lf 8486511165991677591580))) (node (node (node (lf 109960357789828) (lf 1008922871206674486) (lf 109960357789828) (lf 109960357789828)) (node (lf 4094124077) (lf 7231916387398939181068) (lf 4094124077) (lf 4094124077)) (lf 1810645) (lf 3244363)) (node (node (lf 1543675923) (lf 9150503904843137646664) (lf 1543675923) (lf 1543675923)) (node (lf 8486466154191170060422) (lf 7969930269934786052116) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 65427854647335) (lf 3359103)) (node (node (lf 4228128799) (lf 7674521149379438624776) (lf 4228128799) (lf 4228128799)) (node (lf 130306155323533) (lf 7674701306558673305632) (lf 130306155323533) (lf 130306155323533)) (lf 1941681) (lf 1117009264881107028)) (node (node (lf 128654404575370) (lf 8781532959386884407304) (lf 128654404575370) (lf 128654404575370)) (node (lf 52232775720983) (lf 7674737344151785357360) (lf 52232775720983) (lf 52232775720983)) (lf 3195149) (lf 13422362664)))) (node (node (node (node (lf 286731) (lf 11543167020) (lf 286731) (lf 286731)) (node (lf 3288719403) (lf 828743704692031500) (lf 3288719403) (lf 3288719403)) (node (lf 53332287348809) (lf 7305793463174249873470) (lf 53332287348809) (lf 53332287348809)) (lf 3293467)) (node (node (lf 6346382602072256233604) (lf 1026930672914726970) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 111063963566275) (lf 7305586274501646270484) (lf 111063963566275) (lf 111063963566275)) (lf 53332689952801) (lf 3277151)) (node (node (lf 2214780949) (lf 9150593983432754987092) (lf 2214780949) (lf 2214780949)) (node (lf 14027399367) (lf 882806692101259286) (lf 14027399367) (lf 14027399367)) (lf 13355938164705535475754) (lf 126452897726504)) (node (node (lf 10625756950164884652048) (lf 6272631650169745866760) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14027448519) (lf 855785095276511268) (lf 14027448519) (lf 14027448519)) (lf 974951) (lf 1008892084880850972))) (node (node (node (lf 4630814725) (lf 126455380754476) (lf 4630814725) (lf 4630814725)) (node (lf 16040452267) (lf 6272586616372495335436) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509781) (lf 7674755370644922777670) (lf 123709622509781) (lf 123709622509781)) (lf 3195179)) (node (node (lf 1302663) (lf 116561923440716) (lf 1302663) (lf 1302663)) (node (lf 125907840344261) (lf 6272631656766815633428) (lf 125907840344261) (lf 125907840344261)) (lf 123709890896033) (lf 3359083)) (node (node (lf 10404224882845061103626) (lf 828739306377019400) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13893214411) (lf 8191327228716233981974) (lf 13893214411) (lf 13893214411)) (lf 7315497005) (lf 13691347020)) (node (node (lf 15369347237) (lf 8781397851398063046664) (lf 15369347237) (lf 15369347237)) (node (lf 123709085573325) (lf 882806693175001126) (lf 123709085573325) (lf 123709085573325)) (lf 893021) (lf 136349911810076))) (node (node (node (lf 1122439) (lf 15704342582) (lf 1122439) (lf 1122439)) (node (lf 12416491669) (lf 7674566187574735667212) (lf 12416491669) (lf 12416491669)) (lf 14899970250) (lf 3440955)) (node (node (lf 5436088337) (lf 128657222615126) (lf 5436088337) (lf 5436088337)) (node (lf 56629748359235) (lf 936849887495585812) (lf 56629748359235) (lf 56629748359235)) (lf 13134604257418382426148) (lf 3473785)) (node (node (lf 86322065875085) (lf 7674512142180183867400) (lf 86322065875085) (lf 86322065875085)) (node (lf 100344827939109294114897932) (lf 828752502127362080) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16040943823) (lf 16644104312)) (node (node (lf 22542605918217) (lf 1071957875511640072) (lf 22542605918217) (lf 22542605918217)) (node (lf 102762974726248130400518164) (lf 855785095679164458) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3219847) (lf 954857684640038952))) (node (node (node (lf 352267) (lf 1008923970718318646) (lf 352267) (lf 352267)) (node (lf 4228341815) (lf 7969786150348663422988) (lf 4228341815) (lf 4228341815)) (lf 15101305037) (lf 3457357)) (node (node (lf 1220629) (lf 9150539933640156676168) (lf 1220629) (lf 1220629)) (node (lf 44535120453701) (lf 7305604289999667413014) (lf 44535120453701) (lf 44535120453701)) (lf 16040911047) (lf 3506559)) (node (node (lf 6375596059) (lf 5903651732698609958920) (lf 6375596059) (lf 6375596059)) (node (lf 8117504253868195217548) (lf 7674728328156437577760) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1712305) (lf 1117010364392734806)) (node (node (lf 26941055131661) (lf 8191246156226359771144) (lf 26941055131661) (lf 26941055131661)) (node (lf 65426780905495) (lf 8781623053369664536624) (lf 65426780905495) (lf 65426780905495)) (lf 3326221) (lf 15033172008)))) (node (node (node (node (lf 1106053) (lf 1116987273641377836) (lf 1106053) (lf 1106053)) (node (lf 3154468903) (lf 7453151215494289850380) (lf 3154468903) (lf 3154468903)) (node (lf 5973401673) (lf 7969885257028256448574) (lf 5973401673) (lf 5973401673)) (lf 3473693)) (node (node (lf 7527046286980775231620) (lf 1026932871938015290) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 55530505183301) (lf 7010456383720266088468) (lf 55530505183301) (lf 55530505183301)) (lf 12986944728738600517664) (lf 3440993)) (node (node (lf 5972959255) (lf 9150639020528540401750) (lf 5972959255) (lf 5972959255)) (node (lf 14564270277) (lf 7305766419586253045782) (lf 14564270277) (lf 14564270277)) (lf 130307900137643) (lf 900814492534374444)) (node (node (lf 123156108132508) (lf 7305649318299359805448) (lf 123156108132508) (lf 123156108132508)) (node (lf 16040714443) (lf 8191210142822503530532) (lf 16040714443) (lf 16040714443)) (lf 7986798647) (lf 918820090991296540))) (node (node (node (lf 13221568645) (lf 9150503889449974857772) (lf 13221568645) (lf 13221568645)) (node (lf 1450033) (lf 7231817308207136849932) (lf 1450033) (lf 1450033)) (node (lf 136903762043081) (lf 8191327255104513048646) (lf 136903762043081) (lf 136903762043081)) (lf 3457325)) (node (node (lf 1695903) (lf 126457528238156) (lf 1695903) (lf 1695903)) (node (lf 125907571875973) (lf 7674584206371291693076) (lf 125907571875973) (lf 125907571875973)) (lf 141302345375905) (lf 3285391)) (node (node (lf 18143888236565) (lf 7674476113383164837896) (lf 18143888236565) (lf 18143888236565)) (node (lf 15772262603) (lf 7305631313796454940698) (lf 15772262603) (lf 15772262603)) (lf 15906726061) (lf 14362001419)) (node (node (lf 30239724216359) (lf 828759097586614280) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206733) (lf 972878685722574886) (lf 15101206733) (lf 15101206733)) (lf 2105581) (lf 8412634117704157593628))) (node (node (node (lf 1122313) (lf 1008916274136809526) (lf 1122313) (lf 1122313)) (node (lf 1396180759832092710) (lf 7453232280287582666764) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1810525) (lf 3195205)) (node (node (lf 11879456909) (lf 128657893703776) (lf 11879456909) (lf 11879456909)) (node (lf 98531217785703672605851654) (lf 7674728321559367811092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 15906676933) (lf 3219847)) (node (node (lf 121506572181645) (lf 5682272789415183171592) (lf 121506572181645) (lf 121506572181645)) (node (lf 114912724082829) (lf 828759099197227040) (lf 114912724082829) (lf 114912724082829)) (lf 1958125) (lf 963880280480464968)) (node (node (lf 1333091880732508168) (lf 7969849198544423469064) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 121510330671253) (lf 8781587021274110623786) (lf 121510330671253) (lf 121510330671253)) (lf 3449251) (lf 442408))) (node (node (node (lf 1400971) (lf 13422362682) (lf 1400971) (lf 1400971)) (node (lf 12819218590) (lf 972878683977744396) (lf 12819218590) (lf 12819218590)) (lf 14832738461) (lf 3244369)) (node (node (lf 14295408773) (lf 8265096220299510841420) (lf 14295408773) (lf 14295408773)) (node (lf 44535120453641) (lf 7969714098252183502870) (lf 44535120453641) (lf 44535120453641)) (lf 15504023753) (lf 1105931)) (node (node (lf 10805829787) (lf 7305604282303086018568) (lf 10805829787) (lf 10805829787)) (node (lf 8707854109071898083468) (lf 8191246169420499304480) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 958563) (lf 774704900767809564)) (node (node (lf 90673421238057828838834188) (lf 7969930263337716285448) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 119311441649815) (lf 972881985465417790) (lf 119311441649815) (lf 119311441649815)) (lf 3260687) (lf 16643981352)))) (node (node (node (node (lf 106661890015364) (lf 1026915279751823404) (lf 106661890015364) (lf 106661890015364)) (node (lf 7449468967) (lf 8781316788803793485836) (lf 7449468967) (lf 7449468967)) (node (lf 6510288981) (lf 7453376426261984362564) (lf 6510288981) (lf 6510288981)) (lf 3195173)) (node (node (lf 81605370723245044590002182) (lf 112163608428616) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97926090784102505085681668) (lf 7674539170375017906196) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 123710025212113) (lf 3391845)) (node (node (lf 5972860937) (lf 720652914045222924) (lf 5972860937) (lf 5972860937)) (node (lf 119311039013001) (lf 7969876227838769135638) (lf 119311039013001) (lf 119311039013001)) (lf 1071986469458493610) (lf 1105978)) (node (node (lf 2617548835) (lf 828753600028393480) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 7969930278730879074340) (lf 1712209) (lf 1712209)) (lf 206716307161204) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 475190) (lf 11074183301) (lf 11074183301)) (node (lf 11215841098488869093392) (lf 7969687071156861091852) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1008925627905638600) (lf 3309873)) (node (node (lf 1140957193) (lf 123159530176596) (lf 1140957193) (lf 1140957193)) (node (lf 125908377182341) (lf 8781397857995132813332) (lf 125908377182341) (lf 125908377182341)) (lf 9445746397716005126304) (lf 3359091)) (node (node (lf 15944730714125) (lf 6051198663690790535176) (lf 15944730714125) (lf 15944730714125)) (node (lf 1679437) (lf 7231889373497756303386) (lf 1679437) (lf 1679437)) (lf 15906676941) (lf 15301640203)) (node (node (lf 88859811084653856798556166) (lf 7674638242969750470664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085524113) (lf 8191210143922015158310) (lf 123709085524113) (lf 123709085524113)) (lf 7449862207) (lf 8412670146501176623132))) (node (node (node (lf 79791760605864921497911300) (lf 1026932871938015286) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1414164371881812010) (lf 7453250294686092181516) (lf 1414164371881812010) (lf 1414164371881812010)) (lf 6241820749) (lf 3342663)) (node (node (lf 14026940553) (lf 136354743648356) (lf 14026940553) (lf 14026940553)) (node (lf 127008023060679) (lf 7969885233938512265236) (lf 127008023060679) (lf 127008023060679)) (lf 1892455) (lf 3441021)) (node (node (lf 990879889489035404) (lf 7010438362724686807048) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 130305886871693) (lf 909828290536620064) (lf 130305886871693) (lf 130305886871693)) (lf 1958065) (lf 1117002667811340360)) (node (node (lf 129204361732267) (lf 7453367386077380771848) (lf 129204361732267) (lf 129204361732267)) (node (lf 120960574849172) (lf 972878686393663536) (lf 120960574849172) (lf 120960574849172)) (lf 3178761) (lf 128649974431784))) (node (node (node (lf 80999653353768227677749252) (lf 15033172026) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4765294659) (lf 7674737324360576057356) (lf 4765294659) (lf 4765294659)) (lf 12913153249393488019486) (lf 3391829)) (node (node (lf 5838659603) (lf 8265105227498765598796) (lf 5838659603) (lf 5838659603)) (node (lf 48933166948361) (lf 7010501420816051503126) (lf 48933166948361) (lf 48933166948361)) (lf 2040037) (lf 918820094950866972)) (node (node (lf 10671579287) (lf 828750301493461000) (lf 10671579287) (lf 10671579287)) (node (lf 7449747535) (lf 7305658340891777351716) (lf 7449747535) (lf 7449747535)) (lf 1666396741098553426) (lf 1008892084880736284)) (node (node (lf 130303739125901) (lf 8781623031379431981064) (lf 130303739125901) (lf 130303739125901)) (node (lf 118761685827734) (lf 936856486981271620) (lf 118761685827734) (lf 118761685827734)) (lf 3277079) (lf 1026930672914726952))))) (node (node (node (node (node (lf 548869) (lf 1026937269984591912) (lf 548869) (lf 548869)) (node (lf 1062946280693907596) (lf 6124985642184786214924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106603593) (lf 1071965575314260038) (lf 48934106603593) (lf 48934106603593)) (lf 3195163)) (node (node (lf 95118293049477) (lf 954873077803057210) (lf 95118293049477) (lf 95118293049477)) (node (lf 13356277955) (lf 828744804740546580) (lf 13356277955) (lf 13356277955)) (lf 1843297) (lf 3490135)) (node (node (lf 10604437638) (lf 9150611993433217990732) (lf 10604437638) (lf 10604437638)) (node (lf 119310502125765) (lf 7010528442413815775254) (lf 119310502125765) (lf 119310502125765)) (lf 61030211084363) (lf 116557292929064)) (node (node (lf 14966841503) (lf 7674566185375712411656) (lf 14966841503) (lf 14966841503)) (node (lf 7449731143) (lf 7010555471708161441828) (lf 7449731143) (lf 7449731143)) (lf 8121147495) (lf 7822194192156302082076))) (node (node (node (lf 1409392645) (lf 117659287601196) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 7305586270103599759372) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 7969930296323065118788) (lf 6510288969) (lf 6510288969)) (lf 3309863)) (node (node (lf 1695889) (lf 126457259802696) (lf 1695889) (lf 1695889)) (node (lf 125907840311491) (lf 7674566191972782178324) (lf 125907840311491) (lf 125907840311491)) (lf 123710025113761) (lf 3359079)) (node (node (lf 32437673631771) (lf 6051162634893771505672) (lf 32437673631771) (lf 32437673631771)) (node (lf 12175202411205714526218) (lf 8191246163922941165590) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 7315742765) (lf 13422362635)) (node (node (lf 55528357437477) (lf 7674593206973476683784) (lf 55528357437477) (lf 55528357437477)) (node (lf 12396576851988690042896) (lf 7305703377987562766374) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 141303956054201) (lf 125354795368476))) (node (node (node (lf 188423) (lf 15033172022) (lf 188423) (lf 188423)) (node (lf 1515685) (lf 7231844329804901122060) (lf 1515685) (lf 1515685)) (lf 14967087307) (lf 3522871)) (node (node (lf 3288473609) (lf 123159664394326) (lf 3288473609) (lf 3288473609)) (node (lf 8412670172895966150788) (lf 855785094202769428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7181492323) (lf 3408249)) (node (node (lf 85837127663781805736230924) (lf 7231790284410349322248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551661581) (lf 909828290133966874) (lf 59928551661581) (lf 59928551661581)) (lf 7449927727) (lf 15704342539)) (node (node (lf 126455515504774) (lf 936849886690279432) (lf 126455515504774) (lf 126455515504774)) (node (lf 46734814781461) (lf 7969930279830390702118) (lf 46734814781461) (lf 46734814781461)) (lf 17249018081) (lf 11543085096))) (node (node (node (lf 109960827576454) (lf 1026937269984591926) (lf 109960827576454) (lf 109960827576454)) (node (lf 4094124061) (lf 7305703363693911605260) (lf 4094124061) (lf 4094124061)) (lf 1810637) (lf 3293515)) (node (node (lf 1812111379) (lf 7896161336625625464904) (lf 1812111379) (lf 1812111379)) (node (lf 8486466157489772093574) (lf 8191291198819703324692) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 13208400242012121219142) (lf 3383707)) (node (node (lf 6375612447) (lf 7969669054559328321544) (lf 6375612447) (lf 6375612447)) (node (lf 121509793800333) (lf 7969849211738563002400) (lf 121509793800333) (lf 121509793800333)) (lf 15906513073) (lf 1008923973335646294)) (node (node (lf 128654538793098) (lf 7453376393276635529224) (lf 128654538793098) (lf 128654538793098)) (node (lf 48934106488855) (lf 7969885249331675054128) (lf 48934106488855) (lf 48934106488855)) (lf 3244301) (lf 13690830888)))) (node (node (node (node (lf 286739) (lf 918828887084285996) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 7010429357724455305228) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769431) (lf 7674728344649111994430) (lf 66526963769431) (lf 66526963769431)) (lf 3326235)) (node (node (lf 7526974222789667537028) (lf 1053952271081603130) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1613893) (lf 7674521155976508391444) (lf 1613893) (lf 1613893)) (lf 53332555735073) (lf 3318163)) (node (node (lf 1543675913) (lf 9150611997831264501844) (lf 1543675913) (lf 1543675913)) (node (lf 14564270279) (lf 891813891356016662) (lf 14564270279) (lf 14564270279)) (lf 13355938164705535279146) (lf 128649974317067)) (node (node (lf 123705863938193) (lf 6493992579054663139336) (lf 123705863938193) (lf 123705863938193)) (node (lf 14966989007) (lf 936849888569327652) (lf 14966989007) (lf 14966989007)) (lf 974935) (lf 1026906483658768412))) (node (node (node (lf 9463472261) (lf 128654404042796) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 6493947545257412608012) (lf 16040452263) (lf 16040452263)) (node (lf 119311441764553) (lf 7969930297422576746566) (lf 119311441764553) (lf 119311441764553)) (lf 3309867)) (node (node (lf 1433735) (lf 117661435084876) (lf 1433735) (lf 1433735)) (node (lf 112713432342661) (lf 6493992585651732906004) (lf 112713432342661) (lf 112713432342661)) (lf 141302345441489) (lf 3391851)) (node (node (lf 10671595675) (lf 7231754255613330292744) (lf 10671595675) (lf 10671595675)) (node (lf 129206509478091) (lf 6272613645666841002010) (lf 129206509478091) (lf 129206509478091)) (lf 1941739) (lf 14227767307)) (node (node (lf 15369281669) (lf 6494019600652427411464) (lf 15369281669) (lf 15369281669)) (node (lf 14027448525) (lf 891813892429758502) (lf 14027448525) (lf 14027448525)) (lf 892989) (lf 8265042150715703230492))) (node (node (node (lf 1237127) (lf 16643981366) (lf 1237127) (lf 1237127)) (node (lf 12349374612) (lf 7010501415318493364236) (lf 12349374612) (lf 12349374612)) (lf 14899970202) (lf 3522875)) (node (node (lf 5436219409) (lf 136353804124246) (lf 5436219409) (lf 5436219409)) (node (lf 56630151028807) (lf 972878684514615316) (lf 56630151028807) (lf 56630151028807)) (lf 13134604253569890156580) (lf 3506553)) (node (node (lf 88521223348365) (lf 7969660047360073564168) (lf 88521223348365) (lf 88521223348365)) (node (lf 114912724082885) (lf 828753601639006240) (lf 114912724082885) (lf 114912724082885)) (lf 16040943791) (lf 16643981323)) (node (node (lf 26940786663433) (lf 7231979435594699227144) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510599237829) (lf 972878685991010346) (lf 121510599237829) (lf 121510599237829)) (lf 3227907) (lf 963864884028997672))) (node (node (node (lf 614411) (lf 1117010363385823286) (lf 614411) (lf 614411)) (node (lf 12819218590) (lf 855785093665898508) (lf 12819218590) (lf 12819218590)) (lf 15101304989) (lf 3490125)) (node (node (lf 5704491029) (lf 8265105225299742343240) (lf 5704491029) (lf 5704491029)) (node (lf 48933166964805) (lf 828750302432985110) (lf 48933166964805) (lf 48933166964805)) (lf 16040911015) (lf 3539327)) (node (node (lf 4228112407) (lf 6272586614173472079880) (lf 4228112407) (lf 4228112407)) (node (lf 8707800064226900869260) (lf 8191237162221244547104) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248690353) (lf 1053965465221333003)) (node (node (lf 24741897609229) (lf 8781541966586139164680) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151174) (lf 882809992917844030) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162383) (lf 15301640232)))) (node (node (node (node (lf 1138821) (lf 11543199788) (lf 1138821) (lf 1138821)) (node (lf 4228243499) (lf 7674512144379207122956) (lf 4228243499) (lf 4228243499)) (node (lf 8120901719) (lf 7969930293024530235454) (lf 8120901719) (lf 8120901719)) (lf 3490077)) (node (node (lf 385035) (lf 1008922871206674490) (lf 385035) (lf 385035)) (node (lf 55531042054213) (lf 7231817312605183361044) (lf 55531042054213) (lf 55531042054213)) (lf 12986944728738332016672) (lf 3490145)) (node (node (lf 5972877321) (lf 9150621011627589025888) (lf 5972877321) (lf 5972877321)) (node (lf 119310502109321) (lf 7969849206241004863510) (lf 119310502109321) (lf 119310502109321)) (lf 131407411765419) (lf 1105974)) (node (node (lf 1008894837821505680) (lf 7674584199774221926408) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14966972615) (lf 7674728330355460833316) (lf 14966972615) (lf 14966972615)) (lf 7986667575) (lf 1008892084880883740))) (node (node (node (lf 10000375941) (lf 9150548925446248644652) (lf 10000375941) (lf 10000375941)) (node (lf 26941189365801) (lf 7305604284502109274124) (lf 26941189365801) (lf 26941189365801)) (lf 123709622493385) (lf 3522861)) (node (node (lf 1695919) (lf 128656551526476) (lf 1695919) (lf 1695919)) (node (lf 125908377247941) (lf 828753600833699860) (lf 125908377247941) (lf 125908377247941)) (lf 9445746397716005191888) (lf 3309935)) (node (node (lf 18143888236557) (lf 5534689829625983565832) (lf 18143888236557) (lf 18143888236557)) (node (lf 15772278987) (lf 7674566195271317061658) (lf 15772278987) (lf 15772278987)) (lf 1941733) (lf 15033491552)) (node (node (lf 56628540153895) (lf 7010555456314998652936) (lf 56628540153895) (lf 56628540153895)) (node (lf 123709085556881) (lf 999900283486847014) (lf 123709085556881) (lf 123709085556881)) (lf 2105565) (lf 8486421093999130017820))) (node (node (node (lf 4899020805) (lf 1117002666804314166) (lf 4899020805) (lf 4899020805)) (node (lf 1396180759832092694) (lf 6494019602851450667020) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 6510321749) (lf 3211591)) (node (node (lf 14026940557) (lf 136354475212896) (lf 14026940557) (lf 14026940557)) (node (lf 98531217821735768226848774) (lf 7969876226739257507860) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15906676901) (lf 3375485)) (node (node (lf 990879889489084564) (lf 5903633718300100444168) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 130305886871749) (lf 855785095008075808) (lf 130305886871749) (lf 130305886871749)) (lf 16040960177) (lf 1008916274136809479)) (node (node (lf 1400875) (lf 8191210127429340741640) (lf 1400875) (lf 1400875)) (node (lf 120960776315076) (lf 855785096081817648) (lf 120960776315076) (lf 120960776315076)) (lf 3514795) (lf 109955995058216))) (node (node (node (lf 1663115) (lf 13690830906) (lf 1663115) (lf 1663115)) (node (lf 12819218590) (lf 7969849200743446724620) (lf 12819218590) (lf 12819218590)) (lf 1826911) (lf 3260753)) (node (node (lf 116558702747780) (lf 8412670172889455689804) (lf 116558702747780) (lf 116558702747780)) (node (lf 48933166964745) (lf 8191075027137100775446) (lf 48933166964745) (lf 48933166964745)) (lf 2040039) (lf 117656804573195)) (node (node (lf 10805829783) (lf 7453178234893030866952) (lf 10805829783) (lf 10805829783)) (node (lf 5436465227) (lf 8191291205416773091360) (lf 5436465227) (lf 5436465227)) (lf 974947) (lf 10469310492)) (node (node (lf 97318390292645) (lf 8191291192222633558024) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 1071961177267748926) (lf 122609976533143) (lf 122609976533143)) (lf 3293455) (lf 918844280247222312)))) (node (node (node (node (lf 1089541) (lf 1116987273641410604) (lf 1089541) (lf 1089541)) (node (lf 7449600047) (lf 5682272791614206427148) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 7674737355146901635140) (lf 66526426865737) (lf 66526426865737)) (lf 3227941)) (node (node (lf 1187979) (lf 116561655005256) (lf 1187979) (lf 1187979)) (node (lf 112713432342723) (lf 828750302298767380) (lf 112713432342723) (lf 112713432342723)) (lf 123710025179345) (lf 3424613)) (node (node (lf 5972959241) (lf 720660610626617370) (lf 5972959241) (lf 5972959241)) (node (lf 14027399305) (lf 8191237156723686408214) (lf 14027399305) (lf 14027399305)) (lf 129758144315562) (lf 475147)) (node (node (lf 2885984291) (lf 7010510420318724866056) (lf 2885984291) (lf 2885984291)) (node (lf 53331750412361) (lf 8191327236412815376420) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583256) (lf 112160655638556))) (node (node (node (lf 13221666949) (lf 13422362678) (lf 13221666949) (lf 13221666949)) (node (lf 1369121227842879504) (lf 8191048000041778364428) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 1117015867454570708) (lf 3359031)) (node (node (lf 2214731789) (lf 125358553464916) (lf 2214731789) (lf 2214731789)) (node (lf 8412670172896167502018) (lf 6494019607249497178132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9445746397715736690848) (lf 3391859)) (node (node (lf 18143888187405) (lf 6124985639985762959368) (lf 18143888187405) (lf 18143888187405)) (node (lf 44535388921925) (lf 7674611231267590848538) (lf 44535388921925) (lf 44535388921925)) (lf 15906676909) (lf 15301959780)) (node (node (lf 88859811120685952352403462) (lf 7969786148149640167432) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8265082710607389065360) (lf 7305793449980110340134) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 210014640652382) (lf 8486457122796149047324))) (node (node (node (lf 79174032212100) (lf 1053954470104891446) (lf 79174032212100) (lf 79174032212100)) (node (lf 1414164371881811994) (lf 7674611223571009454092) (lf 1414164371881811994) (lf 1414164371881811994)) (lf 6241820701) (lf 3457353)) (node (node (lf 11879587985) (lf 128658296356966) (lf 11879587985) (lf 11879587985)) (node (lf 127008023044291) (lf 8191246162823429537812) (lf 127008023044291) (lf 127008023044291)) (lf 61029808365607) (lf 3473789)) (node (node (lf 1302559) (lf 7231799291609604079624) (lf 1302559) (lf 1302559)) (node (lf 121510062301381) (lf 936849888300892192) (lf 121510062301381) (lf 121510062301381)) (lf 17248936145) (lf 963882479503720524)) (node (node (lf 95669055742090) (lf 7674728314962298044424) (lf 95669055742090) (lf 95669055742090)) (node (lf 990910679573102740) (lf 7969849220534656024624) (lf 990910679573102740) (lf 990910679573102740)) (lf 3227913) (lf 136347495350312))) (node (node (node (lf 81000833945388945089052676) (lf 15301640250) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 5033730115) (lf 7969885229540465754124) (lf 5033730115) (lf 5033730115)) (lf 15101321431) (lf 3424597)) (node (node (lf 3691241495) (lf 9150548943038434689100) (lf 3691241495) (lf 3691241495)) (node (lf 48933703852041) (lf 7305649325995941199894) (lf 48933703852041) (lf 48933703852041)) (lf 1876169) (lf 1105960)) (node (node (lf 12819095707) (lf 7010483398720960593928) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 7969741127546529169444) (lf 5302214727) (lf 5302214727)) (lf 991349) (lf 1026906483658653724)) (node (node (lf 130304007577741) (lf 5534689831825006821388) (lf 130304007577741) (lf 130304007577741)) (node (lf 999917878962077846) (lf 972885284000301124) (lf 999917878962077846) (lf 999917878962077846)) (lf 3424537) (lf 954875276826345512))))) (node (node (node (node (node (lf 548871) (lf 1117010363385823272) (lf 548871) (lf 548871)) (node (lf 1062944631225090188) (lf 6272559594774731063308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882133) (lf 972891881070067792) (lf 66526426882133) (lf 66526426882133)) (lf 3244315)) (node (node (lf 112710479093893) (lf 963880277192015930) (lf 112710479093893) (lf 112710479093893)) (node (lf 13624713411) (lf 7010438369321756573716) (lf 13624713411) (lf 13624713411)) (lf 53332690018385) (lf 3162463)) (node (node (lf 117658348609670) (lf 8265105231896812109908) (lf 117658348609670) (lf 117658348609670)) (node (lf 13490512069) (lf 7305703369191469744150) (lf 13490512069) (lf 13490512069)) (lf 61030076604459) (lf 117656804573224)) (node (node (lf 1318945) (lf 7969714090555602108424) (lf 1318945) (lf 1318945)) (node (lf 7449862223) (lf 7305703376888051138596) (lf 7449862223) (lf 7449862223)) (lf 8121147479) (lf 9150359765465805717532))) (node (node (node (lf 2483134469) (lf 123156845821996) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 5903651734897633214476) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 8191291225207982391364) (lf 8120967257) (lf 8120967257)) (lf 3326247)) (node (node (lf 1302667) (lf 128656283091016) (lf 1302667) (lf 1302667)) (node (lf 125908377182403) (lf 7969714097152671875092) (lf 125908377182403) (lf 125908377182403)) (lf 123709890961617) (lf 3408231)) (node (node (lf 85231410240267290920763402) (lf 6272523563778688778248) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 99740291179273090748661770) (lf 7969930271034297679894) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7315693645) (lf 13691314252)) (node (node (lf 10773096719422698307588) (lf 7969741112153366380552) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12396644407632502292496) (lf 7969786164642314584102) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 16711884985) (lf 126454307012636))) (node (node (node (lf 319495) (lf 15301640246) (lf 319495) (lf 319495)) (node (lf 1515669) (lf 7305631306099873546252) (lf 1515669) (lf 1515669)) (lf 14832722075) (lf 3359035)) (node (node (lf 5435957257) (lf 125358687682646) (lf 5435957257) (lf 5435957257)) (node (lf 8412670172896167501956) (lf 882806691967041556) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1876069) (lf 3424633)) (node (node (lf 88521223397525) (lf 7305577260705321746440) (lf 88521223397525) (lf 88521223397525)) (node (lf 100344827939109294114947140) (lf 7674728324857902694426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13503516619794991923246) (lf 15704612970)) (node (node (lf 126455515504774) (lf 972878683709308936) (lf 126455515504774) (lf 126455515504774)) (node (lf 102762974726248130400632900) (lf 7010555475006696325162) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2105569) (lf 900814488306286632))) (node (node (node (lf 106507) (lf 1035944469373550646) (lf 106507) (lf 106507)) (node (lf 4094009373) (lf 7453277316283856453644) (lf 4094009373) (lf 4094009373)) (lf 1810589) (lf 3342667)) (node (node (lf 1812127763) (lf 8265096218100487585864) (lf 1812127763) (lf 1812127763)) (node (lf 8486466157489704943750) (lf 8781587009179482718228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13208400242012121219110) (lf 3408255)) (node (node (lf 2080595991) (lf 8191029983444245594120) (lf 2080595991) (lf 2080595991)) (node (lf 130305886822541) (lf 8191210140623480274976) (lf 130305886822541) (lf 130305886822541)) (lf 2105553) (lf 1026938371845161046)) (node (node (lf 1417261) (lf 7674737322161552801800) (lf 1417261) (lf 1417261)) (node (lf 47834326425623) (lf 7969930285327948841008) (lf 47834326425623) (lf 47834326425623)) (lf 3260685) (lf 14227767336)))) (node (node (node (node (lf 548883) (lf 954857684640120876) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 7231790286609372577804) (lf 4228259887) (lf 4228259887)) (node (lf 6510288983) (lf 7969876249829001691198) (lf 6510288983) (lf 6510288983)) (lf 3391773)) (node (node (lf 7527046280383705464964) (lf 1117002666804314170) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 55531042021443) (lf 7969669061156398088212) (lf 55531042021443) (lf 55531042021443)) (lf 53332287299617) (lf 3342687)) (node (node (lf 5972877333) (lf 9150593984532266614870) (lf 5972877333) (lf 5972877333)) (node (lf 119310502125705) (lf 936849887629803542) (lf 119310502125705) (lf 119310502125705)) (lf 13355929156955920744490) (lf 136348502523944)) (node (node (lf 88521290514576) (lf 828752500516749320) (lf 88521290514576) (lf 88521290514576)) (node (lf 13893198023) (lf 972878685588357156) (lf 13893198023) (lf 13893198023)) (lf 974903) (lf 1116978477548355612))) (node (node (node (lf 10000343173) (lf 136350985551916) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 828747003226963980) (lf 16040583343) (lf 16040583343)) (node (lf 136903762043093) (lf 8191291226307494019142) (lf 136903762043093) (lf 136903762043093)) (lf 3326251)) (node (node (lf 1695879) (lf 123158993305676) (lf 1695879) (lf 1695879)) (node (lf 125908377215173) (lf 7010501419716539875348) (lf 125908377215173) (lf 125908377215173)) (lf 123709622460577) (lf 3441003)) (node (node (lf 86871888846986) (lf 7305541231908302716936) (lf 86871888846986) (lf 86871888846986)) (node (lf 13758980291) (lf 7010483408616565243930) (lf 13758980291) (lf 13758980291)) (lf 15906726117) (lf 14228217940)) (node (node (lf 125355869642884) (lf 7231889363602151653384) (lf 125355869642884) (lf 125355869642884)) (node (lf 123709085556937) (lf 909828290939273254) (lf 123709085556937) (lf 123709085556937)) (lf 761917) (lf 7822338307344378200092))) (node (node (node (lf 1368199) (lf 954873077803057206) (lf 1368199) (lf 1368199)) (node (lf 34638307581975) (lf 7969732107153134878732) (lf 34638307581975) (lf 34638307581975)) (lf 122060556288154) (lf 3350935)) (node (node (lf 9731940489) (lf 125359358771296) (lf 9731940489) (lf 9731940489)) (node (lf 56630687899719) (lf 7969849205141493235732) (lf 56630687899719) (lf 56630687899719)) (lf 107598678076771388835266596) (lf 3539321)) (node (node (lf 121506840682645) (lf 8191020976244990836744) (lf 121506840682645) (lf 121506840682645)) (node (lf 121510062301387) (lf 7231871362397781671968) (lf 121510062301387) (lf 121510062301387)) (lf 131407411994831) (lf 16644137080)) (node (node (lf 26940786647049) (lf 7305766411889671651336) (lf 26940786647049) (lf 26940786647049)) (node (lf 121510599237781) (lf 7305793452179133595690) (lf 121510599237781) (lf 121510599237781)) (lf 3318163) (lf 1026915279751708712))) (node (node (node (lf 1155211) (lf 1117015860944044086) (lf 1155211) (lf 1155211)) (node (lf 1564846) (lf 882806691430170636) (lf 1564846) (lf 1564846)) (lf 14832804045) (lf 3178833)) (node (node (lf 10537312389) (lf 8412679177889687191624) (lf 10537312389) (lf 10537312389)) (node (lf 40136939708425) (lf 7010483406417541988374) (lf 40136939708425) (lf 40136939708425)) (lf 130857387475110) (lf 85770966892555)) (node (node (lf 6375596055) (lf 7010456377123196321800) (lf 6375596055) (lf 6375596055)) (node (lf 8707854109071898132620) (lf 7674737335355692335136) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1153052362329948336) (lf 1117015861950873696)) (node (node (lf 33538393350181) (lf 7674755336560062316552) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881991) (lf 891817192172601406) (lf 122610110881991) (lf 122610110881991)) (lf 3211535) (lf 15435874344)))) (node (node (node (node (lf 1597573) (lf 900814488306401324) (lf 1597573) (lf 1597573)) (node (lf 7449468971) (lf 7969660049559096819724) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 8191291221909447508030) (lf 53332287332425) (lf 53332287332425)) (lf 3522845)) (node (node (lf 647179) (lf 1117009263874179130) (lf 647179) (lf 647179)) (node (lf 55531042086981) (lf 7305604288900155785236) (lf 55531042086981) (lf 55531042086981)) (lf 12986944727638820388896) (lf 3514795)) (node (node (lf 2214764553) (lf 666607519493423112) (lf 2214764553) (lf 2214764553)) (node (lf 13490495625) (lf 7305793441184017317910) (lf 13490495625) (lf 13490495625)) (lf 130857723322570) (lf 442379)) (node (node (lf 123156108132496) (lf 7969732104954111623176) (lf 123156108132496) (lf 123156108132496)) (node (lf 16040714439) (lf 7674737337554715590692) (lf 16040714439) (lf 16040714439)) (lf 2039929) (lf 1026906483658801180))) (node (node (node (lf 11074117765) (lf 8486511174787770613804) (lf 11074117765) (lf 11074117765)) (node (lf 26941055115281) (lf 7453178237092054122508) (lf 26941055115281) (lf 26941055115281)) (lf 136904298930389) (lf 3178801)) (node (node (lf 7600842271574581133446) (lf 136353133035596) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 117111747289221) (lf 7305658332095684329492) (lf 117111747289221) (lf 117111747289221)) (lf 8302034753247350751392) (lf 3342703)) (node (node (lf 33537319477275) (lf 5682263782215928414216) (lf 33537319477275) (lf 33537319477275)) (node (lf 15772246211) (lf 828753601236353050) (lf 15772246211) (lf 15772246211)) (lf 1941709) (lf 15033171979)) (node (node (lf 56628540137507) (lf 7231916385199915925512) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027432081) (lf 1071957877524906022) (lf 14027432081) (lf 14027432081)) (lf 1941725) (lf 9150503880653881835548))) (node (node (node (lf 4899086345) (lf 954875276826345526) (lf 4899086345) (lf 4899086345)) (node (lf 2031801) (lf 7010528436916257636364) (lf 2031801) (lf 2031801)) (lf 6510321741) (lf 3227975)) (node (node (lf 10805715081) (lf 126459138850916) (lf 10805715081) (lf 10805715081)) (node (lf 98531217821735768159698950) (lf 7453376399873705295892) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369543845) (lf 3391869)) (node (node (lf 990879889489084556) (lf 6124994647185017716744) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 112713566560397) (lf 882806692772347936) (lf 112713566560397) (lf 112713566560397)) (lf 2105583) (lf 1008916276754251848)) (node (node (lf 58827831877675) (lf 8781505937789120135176) (lf 58827831877675) (lf 58827831877675)) (node (lf 120960776315028) (lf 882806693846089776) (lf 120960776315028) (lf 120960776315028)) (lf 3547567) (lf 116553870131240))) (node (node (node (lf 1155085) (lf 14227767354) (lf 1155085) (lf 1155085)) (node (lf 12819218590) (lf 7305793435686459179020) (lf 12819218590) (lf 12819218590)) (lf 6510338135) (lf 3342673)) (node (node (lf 1237015) (lf 8486457149184428113996) (lf 1237015) (lf 1237015)) (node (lf 48933703852101) (lf 6272631657866327261206) (lf 48933703852101) (lf 48933703852101)) (lf 1892553) (lf 123154362793995)) (node (node (lf 12819112095) (lf 7674539163777948139528) (lf 12819112095) (lf 12819112095)) (node (lf 5436465223) (lf 8191327234213792120864) (lf 5436465223) (lf 5436465223)) (lf 974931) (lf 918820090991149084)) (node (node (lf 130304007577771) (lf 8781587002582412951560) (lf 130304007577771) (lf 130304007577771)) (node (lf 122060287959238) (lf 891820490707484740) (lf 122060287959238) (lf 122060287959238)) (lf 3326223) (lf 954873077803057192)))) (node (node (node (node (lf 872488965) (lf 109962706092076) (lf 872488965) (lf 872488965)) (node (lf 11879702699) (lf 6051207673089068548108) (lf 11879702699) (lf 11879702699)) (node (lf 5973385289) (lf 7969885260326791331908) (lf 5973385289) (lf 5973385289)) (lf 3211559)) (node (node (lf 1187975) (lf 117661166649416) (lf 1187975) (lf 1187975)) (node (lf 117111478853827) (lf 7010483405318030360596) (lf 117111478853827) (lf 117111478853827)) (lf 141302345490649) (lf 3457381)) (node (node (lf 1261056276323024916) (lf 909815093511405600) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 14564270217) (lf 7453376400973216923670) (lf 14564270217) (lf 14564270217)) (lf 1941613) (lf 1138746)) (node (node (lf 2886000675) (lf 7231871349203642138632) (lf 2886000675) (lf 2886000675)) (node (lf 53331750395977) (lf 8781623046772594769956) (lf 53331750395977) (lf 53331750395977)) (lf 206716307144792) (lf 116558702215196))) (node (node (node (lf 13221798021) (lf 13690830902) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 8781343810401557757964) (lf 11879702701) (lf 11879702701)) (lf 1117012018962530504) (lf 3408183)) (node (node (lf 3288473613) (lf 126458065109076) (lf 3288473613) (lf 3288473613)) (node (lf 7822338331541218279556) (lf 7010528441314304147476) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9445746396616225063072) (lf 3424627)) (node (node (lf 85837127663781805736280084) (lf 6493920521460625080328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 44535388921869) (lf 7969759136447480545306) (lf 44535388921869) (lf 44535388921869)) (lf 15906480301) (lf 15436144742)) (node (node (lf 11678310534) (lf 855785093397463048) (lf 11678310534) (lf 11678310534)) (node (lf 5839167571) (lf 7674728331454972461094) (lf 5839167571) (lf 5839167571)) (lf 210014640652350) (lf 9150539909450900865052))) (node (node (node (lf 900799099506311300) (lf 1117004865827602486) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1414163272302936090) (lf 7969759128750899150860) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 6241755165) (lf 3162443)) (node (node (lf 14027071633) (lf 136354877866086) (lf 14027071633) (lf 14027071633)) (node (lf 7896134315035445444742) (lf 8781541973183208931348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 56631493189671) (lf 3506557)) (node (node (lf 2214846491) (lf 7305586267904576503816) (lf 2214846491) (lf 2214846491)) (node (lf 114912724033677) (lf 972878685319921696) (lf 114912724033677) (lf 114912724033677)) (lf 17248936113) (lf 963886877550231636)) (node (node (lf 1053937981860438154) (lf 7969876220142187741192) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1761367) (lf 7305793455477668479024) (lf 1761367) (lf 1761367)) (lf 3326217) (lf 475176))) (node (node (node (lf 81000834017446539126980612) (lf 15435874362) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 5033746499) (lf 7969903243938975268876) (lf 5033746499) (lf 5033746499)) (lf 14967038159) (lf 3473749)) (node (node (lf 5838725143) (lf 8412724216084984234060) (lf 5838725143) (lf 5838725143)) (node (lf 12101460473106039095364) (lf 828753600967917590) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 2040009) (lf 327691)) (node (node (lf 14966579355) (lf 7231844327605877866504) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 7010528450110397169700) (lf 6375989323) (lf 6375989323)) (lf 958565) (lf 1035913683047612444)) (node (node (lf 130303739076749) (lf 5682263784414951669772) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060220711062) (lf 1071964475802632260) (lf 122060220711062) (lf 122060220711062)) (lf 3490073) (lf 1008918473160097832))))))
set_option maxRecDepth 524288 in
private def p21013 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x37c1de46d7829a3392276c06709d91b4e0238c9c8da3031c66d46c986f23332360c21919b11afe2398c6a8d7330dc61a46b780ce335a02dc04300b513362bf84cc899f15fc26741b9808e06e203fc06700fd076603581d8825301a4094412b80d204aa169c04905a501ee033807a864f01b419342d180920b4216bc04905ad0b5602482d4837b011c0de41bb808e06ea081c04502050c96036832480fb019c03e43cb8b020f2a1e4c58107910ca603683288b3715f42cd459f8afa167a1e3c581078d13462bf84d0899315fc26444cb8afe132a35ac04d19491ace36486be8c831b2432045fd8d9217f234ec6c90d391a5e36c86d68cd31b64334460f8db2183a008c6c100211876360861c8cbf1b4466746518da2197a326c6510c9918d632886348c2f194430b46018ca2180234ac6970d291a1634b86848d031a5c340466d8d2e19b230ac6970c291ac635c86b08d531ae4354466b8d7219aa32ec6b90cb91a7e35c869e8af71b942bd46ab8dca1aaa352c6e50d49193e32786b68d1f193c34746778c9e19da346c68d0d691a2e359868a8b931b4c2e446538da6194a30dc6d30c3516c637085b08db71b7c2d846d78dae16c236ac6d50b611aee36e85b08b9b1b6c2d8457b8d7615ea008c5cd002117262e4801083bf01cc0ef4c7b80e631ea049c06f0125023e037808e867301d419c41c3809e070a0e2c04f0389078603981e083bb01cc0ee41e380e6078a170c05105c101960258064811b01bc046408b80de022a048c06f01210426026810880c3012c030412f80e204ba171c05105c50b9602882e485bf014416f4c638512318a62cc03318b1071e02781c6820b01340824d018aae16e2672c0d1031d18b60ec862d0d1a17a4672807a99db01346764cff8a7e0da267ec66f074d33ee257819299f307a40d34cf7896216e267ac1790942064211ec20f04790b9e02882e699e714cc10246678c9e199a678c3b106d1180e368860299df019c05f81f1004e01ea676c1750209070602781c099d705d405b4ce985b60fea673c22b0aa117ce025803100c1026e2f9809a80bb00b4025805c99ab00c462e4c71806231c2276cca900fd041e0268106838313b40e045ed813633542f64ce58262063a2f7c09b0cc217ba671c57d04e1338632a86618da619822edc073043e02da001c043013617b436885db00b6000c64e4cdf848202da66ec04f044202da66dc2f9074533660b4806901ce093c6514cd7803e01fa2f8c5f101353356368866f0749334e654807a8be317c42ee805a8bef17dc04d4cd187a2110a667c5ed0135327664e81ba8d7b1b6435e857a8c73177431c4ccd89160ea2665c26b0e39327e008809b193e1722664c68d0c59079603981e498a7122c6294cc7809a060c1f881068cb7193c32d4ca99952026a650c5ef0135049e12c809b1942049a629c37901360ea462985ec998b034c1214cb98afa32e2661c6e70c931b643244c3f809600bc61f4cc18cee193c2f54cbf8b3632f62d886c50db21b5a314c6b90c5132ee05080ab194917562ea86809973160c2cd46c78d921b1a2fac5f5013519ee36c867a996f0ecc2b74cb58b1a11dc2e04cb382fa09da658c26b04b932660688c98995f01340c0810498df00c46374cad8096036c18e80648c431b0431045dd8d821772636c04b005e31b202ec0cf00b9328e022809b1946040a323c6e50c8d32ae06f84af032d178e36985e298931704371c5b118921b8a315c6d30c5532a62f686d10bc1174632d809b0ba217da653c5f10135195e3608656994b00bc02e45f98d8217e2651c5f90d8217c231dc09b0bea08f42e7c5cf0c753266037814d193106fe02781be8c131acc304430386060b02302c6d30c0932863028c9f8da617ba311c0a10485172e04d85ef0b96181409445fb8bf61acc31146258b9e1892356c6d90d593276312809b0b9e17d264dc31500c508e611c8637813618dc36885ec993300d404540638096018a64bc5830b7e30f42cc4c3f81ae0172138c583187d09be13880b104dd3256154864588de0f522ebc5d70c89324e21785a88bab17543664c9188b2062424945d98d86176437185830b8132260c28c8904e5323e2c785c0991b11c4645c0f107ad18f6372863c991302d42414c878cf61b643484c8588ca16e2641c10104a91afe35f857a8cfb1b2433e45ff8baa17fa640c03b035d31fe06e82428ba7174c32082548d071b943414c7d8aa616e263dc22903b9077e11381de98f314c4232833306d131de2488c758d8e1b243494c738b0210141df83c698e3012c06c805c98df012c636c31f00c531ae235819298d30294059819080bf012c06b805e815302a4633c0af003531962d8869d0d921b6a631c051071e0b7a630c5a70885317e235836e98bb035c62dc04b00b9316606b804b062a017a343c6d10d0d0666235837283270664050819298af012c18e806098ab012c18b806098a71b443374c51896612ac2dc44a38946126c2dc4c4f87160144181828505c131360d6801a989711cc2dc4c498dca1b52623c57d0b36132c622c6c50d371b6434d46338b6218cc35c86dc988714fc620c46b0b7130fe2cd85bf187b1b0c61dc6e50dc530e62be84230b3d16762be85890b39071e11381c6986f30dc2068411114130de44f8423118930d646688d5081622a22ccc57d0b31) (ReplayFast.packedGroup 6 0x1441fe87309c6b02bc0558051009a0fec2414e2f938e044c4ac4433886638ba54ec5fb153a2504026804b1c67042c4ac4a9d809a17ec025897a8bf717ec0888117150917ee54e810d15d9040e0de85fb020538be71685a71c5d38c6057809f077a38a46424e2f815e027c71083bd08ca3392716c0ab1c57027c0cb4b0f821a2c3a714c0af013e14dc1de4c09813e02bc1de86bf19c92aa60868111155110ce05780ab0866120c2d383191811389e0888117151907d60fa82429c4b119c2dc4b0d80a201340258b0d138604445ac4b83839a072c5c14e238a7a06ac26c4e21809a012c58789c502222d7270fc31f00c91b4e10686d29c3b0fcc0834e1b84f60bb41684e198336086c0dd4627805a189a64dc0331935385e05482e0872f0e5c1704e15816602940cb468d814a028c2a84665842202fc6534547864e151c34686649c27312c0474de982ce039c081464f808a05bc2fa462f88ca0cac6a24627819e018211bc04909c201b4283819f046e189c0dd4237846e07660ec862f0c9e151a11bc2371bd2151a708c6c50d361322704c5271c11383e01780629c1b0a54705c4c30991382614984c89c0f1294257844d1a6e34ea267c2951af50f162bc83c5099d381619983708567076c28c42058a7e022410242a185420acc00d4e038072024a602c0eb04992ffe5ff89cb05de3012700c99b17560bbc5d64dff8a86139a6eec45d01da37726fec46506dd37d622a85811be937ee0d284d09b5b36b42494df9886216a26f3c46b1bcd37de296807500e614722dfcc3b0b7d37d61358a429be71a041e34df188e60dba6f7c5410b7d379e29b8de6889f01d4038844e9b9f01bc039853d1b9d37b6037807108e203c40ac4deb88d210ac1eb4de98d1a17d25c2c57d04d609c2530c1ed03d22982526ca4d03d62e126f3c07500de0ecc1b74de58986132a6f1c5cd1bc31b1c2cf450d83ae14326efc07500e2118c2284c838b2a320a6eec3bf08120f226edc01501e9376635d869f0991373e0d582069b9309546eb859a8dc71b8c2df4a4384c63722518ca4314612cbe2c48dd89487373c54f813b1485174e2e986e8946328c45974dd984aa16646ebc5d70d9d375603a807108a1374e2ea83c89ba304f40998a388d671acc3744d619ac217326c1cd83078d2a4e2be8cbc94632a4c09e8a309b9f04cc09a8a0c9b9b08840e24dcb8072023a402c8050ffa0a4c3fb4dc98a4a075c36a864704b50ca61be827f05ae33841944dc78942120a691c2851a450e061c0827f09c20b5a6e2c21902e2329a6e1c489091e27d20d3c1cb0336069a6e0c17d025d362e2358d8a9b7f03740bc80b69b7b0e5c1724dbb843e07d40ee4daf809a36ba6dcc46d0856322a6dbc4c3099d36d619f833d141d36ce50b811513f936c62368ce49b5f01441fe4abb841a084455d4dad8d2a1b6a6d5c20b033a07a40ec4da987e6369e0bd81069b4b0e541724d8f871e363a6d1ca8f15220fbc5454d5b88aa356c24841fd83fa034c0474c3d84d6167461e85c09b4311cc044815a9b3f30ec2de4d9d8982132a6cdc3bf08060f22352c6a50d31366624986eb8d2a1baa6cbc4690b71365623483d49b27183c3484d918a5a16e26c7c28905c1363629c85b88d5f1a743574d8b86aa16e2163cd8307950af615e8017058d36262e185b89b0f03540474d8580720d5c14382be9b071a0436d4d818b8a16e26bfc0ed079535f63628cb89aab14846aa4d7b8cf61a6c2648579078d35e629a85b89aef156428b4d7388ca160c199844b1ae6145a6bac5c7077212fa6b9c54108ea16f26b8c6bb0d62143a6b7c6c50b3d35b615a84d89ad711d42264d6988c2359e2e385b89acb1194199844a9aa335443494d638d021b342cc4d618cfa0f226afc6530ce1357636285989ab71a44349867b0d8e0f242bb85989ab310641e483c701d60a340ad8373030e0e6c24b4cdf847e337a6abc0dd031d32f665e85989aab01b40358cb29aa71b1c3574d518d8e1662659c4c30a1d08a61148cb29a9f01bc06880b69a9b11942284305850a0c1416f4d4b807202326a4c5e30ca929a606380bb018a29a26a3c02d0119351623f844a9a8705ec0974d418a7e0dc225ec4bd0b6a12da69fc0d918ab00cc62a4d3d82f60412162c4d705820b141898d3b88c60f5a69cc46108fa112a69bc173028e04ba684c28507ea342269ac0c100520d0c03f4d338aaa16e2698c4ad0b7134be18d80649a5b01bc0ac4d2988e216e210acc99029a07f4694412780d608540934d2b88d60da2694cc510325349e1c582e09a4b0c740324d23860e0b82690c3790cbd347e25281969a3b177c33b83a89a37060c0824d198ad216e268bc5310a393456073812899d70134675456d8162063a2b2c56d0aca16e2689c0b5077934462168c949a1f09ec168454b8a9602da686c3df020d189e2a3864f0c4d342e22d85b086c30d846724d09872a0b7a683c34300f9315e06d8c569a0b0c5c0314d038b4e095a67ec38b077933962b38cdb8ac216e266cc0a3014209ca0ffc1ff0b710d8606a815306c20232316c0c5041601ac0f5801f0c59335e1cb8ccf850a0b82666c65f19f9329614283070585327663284ce98d7135c1614c3781aa0d7c047419588d6065261ac03703fe0d9c04746e582d6197a370c537011d1b7e0178c5a8dbb1b6c34a84908db3)) (q (ReplayFast.packedGroup 6 0x108c20b87628de3013c02589a7137a0724379461f85d202bc04f83bd08de159c71485b8812f057c219804b012e1c044f940978096057c4fa82e9086633444ee844304f600ac1e7861f012e26ec377c5631a31025e026804b12c6058402789a50336072406480970b91187e025806700d224cc4bb818902961bba2e4c20d008217d43128e3f0371025e027804b134a083402689630082025c166837d037627bc30f85c901ce11244bb463782be0ba4219804d0c6e1bc46688443079e1c3c177898919ca044458c49898866110c1e78cd119ca260e7168b6a8e1f10cc22183cf0e1e01444c18e2d16dd260e219895588860f3c672470f99ca0144026811116411bc60af86f105ea1c3c2cf86cd0d2a1254248845319ca25524bcc4c1099125560268111164d1c3e37882f50c6e25540af8433009e092c38789790396073c5e2856b174d25e65be8b9b039a15ac5c446f1884a057c2198051009e30b45e1856b17ca073438780510de230b2380c423081638dc3b5463782be0ba421980af013e014431b8ad9077a1c042008423082e1d8c4b5c46f07ad1c060278051156e2b642b58ac1039a1c3c378c59f0d9a1a54248845319c918de0af82e9009e0134020801900260bbc17a8961151a2ae45698ae312d60f3438082c112f22acc0d781e70a7e16e42b485571c5a2b0c5738aa5018a0734106823b070a0584378863692f3013c55c81cb009a10cc387859f0d9a1a54713849492e3389c5524701809e2ae421982b509ae2acc0e5870f0e02167c22b8c7692d70bd417482ef12c22b4c0278ab908661c1455981cb0de525862b38e3092ab057c17480af013e01444aa8acb15920ef41778ac706ba33924aac15f12aa25840af82e9015e027c028896b1806301c17783bd1c5225a45fe496b80a2057c17480af013e0bd417d8c0117ee0ef4714896986ba159c2dc496185d210cc028844307a230244a9495585d210cc0268425161a0bbc4aa844307a22c2c4abc11116ad2556588811116bd254e600872785de2fea382c019002631aa379c70f1ab61c121cec39d166604ec523439d827a04cc51a415f82be0e7417e82e9086602bc055844109062e920afc39d05f20bf40af82e90866014402686f31c5a2dec6688b170df704445b446f3873a0bf40af80ab013e013437981970c751bce08b81111b4518ee028804d15e2043455145cb8b0616f2282c3330a2d0e76212805102be012c055809f073a0e860cb8980873b012c0af8051009a257c21989e905d211041ef8443073a0e7c1d0839b0a0a042c4a3450580a2012c4f483d1079e14140c480f10df514160258051009a257c0c3804f134227ac29b83690b72155c4f68449043632844b9448d8a7e02241b9415f85e60bc41748433015e02ac025815f090611044fc415f87420e7c1ce82f105e631f42ab856905d216cc2da815f0a0a12342e545058156027c027804d009601044d48957135626642248211134601b413f83250cce17dc0b0819712f112361ef804d0096151c224863b091a25a428289608c7727ec28289f08a8f014402683fe891b0f7c21980ab013e012c221819707a212344c489830a0b09fc1c08ce10649123624681610096010408586f30e96245c4a8893f1292160c10d84e10c7609fc2a38505197a098c38d45cb85d60bcc1cf839b0096278422483690e4d057e17483a1073a0bcc1758c7d0b6a155c21980af0156027c027804d0096113424183df1c6a057c4cf895d13c625c410d81971941057e1ef80ab013e0134025804108860f440cb8e4d1ca2086c4b58955126a254c072813300d2057c2e5496b9c9a012c650896b021624da650c0ad0156012c020806901ce059c3608ca10c0a04a413a818912f93946026804b12d2254408589889c9b013c026804b12ae24f4085897898fb0bac17982f1073a0e7c1748433009639344ef8e5100962784219846308820f7c63e84510b721d5e05780190ead31f6025804f133e11244ed827f064a198c32b838118fa278a728c04b05d60bcc17889df05d2110a727c27f0649393600c801305d2393415f8e45190939361748e451c93118c2dc4e458032004c29b84d305812dde055809f032e2a723abc5370a5a0ce2219c0ab013e012c21987570b4e39245bb81971c8a0bcc17589c107a22a72722c5a716192dde1748051009600640098b771c8a270a5bbc2e90096006400982f305d62ddc4e04e4b9c7a270a724c4ff0e4537ee2948dfa9c8f0be458b4e4585e60be427d82c317ed390e02589c09c83014472082f305f22b42720c0510096251c1758944953b01340258a9c9c7f03f407c8c9e9c7b0bcc17c8bf696ef13ec1614b2b8032004c26982c28eaf38d4055809f032e38f43ab804d16ee2caa71ec757009638d44fc4ba580a2012c4fc82f318652dee028804d05e62c8c57ac11116e11d5e27f8af48ea70144027804b13422dec0e78ba4880b0144027804b05e20bf44d04403880a100c20b8752880b1d5c20287649c7707240e589bc8c7318e411d4af59c6e38e2219caf5086638d271cce390eca10943a94e39881e104c3ab4e3780a201341fd4af588662bd40268b2b1c6e38e4055809f032e2dde0888b768e170b3c3854af5886638dc71d8e39009a02ac04f8197023a2bd271dce370866045471cc051009a012c4fc896707ca27aa71bc04d0866) (q (ReplayFast.packedGroup 6 0x8dc23a8daf009e01341c182f505e62f145938be7049605bc1f480c5039a2e6c37a805503361b4c16585c88b7b02b4055827489c7073438342818096013c49e8051128e006400983b30ab20b044a884f10501127e1748e388937014424d849f15b60bf456c449f85ea0bcc571449b80a2012c31b894689330fa4383428189c21da211bc051093e08dc17a82f3180d08de60182fd1801025e23a8daf009a012c4c389f312ca122c1f48764805711d46d78051009a012c4c089e91b86257c1f18764801f0ba40078097005608dc14082f305de0bd424c84e31852126c6124499846e0a0404b802b0b8e339417a82ef05e60ba42de8c248503003c04b802b046e171c028804d0502126417e81151641126602882e9185a0be42fa8c1e850308dc04b800f00560a0424c4233846607343a9449985d2014461982fb05fa3084617849919c908de0158097001e0ba4028804b046e1bc44f489e705ee1af44ec46f180960ba437889f305d61af44ef46f78b8e16f2378c04b05d20bc417689dd0d7b171c2fa46838bb232e22fac4e30b7b39142dc44e38032004c1e984dd88d60afa24fc0510096270c4e382f1138908de04b800f00560a0411b42cd83e208e20ddc20d033607c4276807f059a179431081ba893b0724369423785d2014402589f913d60bc417689f513c208dc24cc01900260d741e982be846f012c02889eb13f20bc467289f48057025c26f802a81f7158c2dc40e987a21372015c49d012e003c174804b0032004c01580e913ea0bac4f083d1057e03ec2e386f081d3003c04b849d00560ba42508499093e03a41758237009e012c00c801309c6267a26ec0fb0de108de2dc8377009a012c07d895d12fe058411b43c386ee012c11bc3c3135e084c2a987570ac6278c4ed8237136d0f0e05685390a5a078207dc3d1165503a624e804b001e091c4e2402b893a014402589e7093a012c02889c30b4e025c4f584a11302032c026895f02c2013c4d08919008211f42fa802b0ed6160c65c86c50d8630ec2e085bd0432093c1bd8ca3194e003407486210d7a13740de402b8096127402889c30b4e1d2c025849d00a2100400789c3012e27ac25089810b4e11f4174843f07a227642c385990d8630ec34183ed0786012c028804f134200ac10d85bc8057012c028804d12be03ec007804b00a227ac2fa80cb0b7a0dec01545f580a2012c036806913ca11244b9402b80960144026895f02c2013c4d089c30082329c12589930056066c008449d812e17d424e46f384962e5a349c4ad19b517d617782f909be01440268c2f164212842e8c11116dd1276007849d012d15ee5b482f316d5138e1e882c3057e14ec37844df894e339224ec2e900a2013400c8013093a0f4416182bf01ea14ec62584b1095a127c26f8111164a0bcc59444df96ea0bcc5b9449d80a2013424e82f318422c5c25086fa893b12746138b19094204445b5449d893a12bc58e811116d910160e58b8c87d716646cf86c2812f025c39a41a1849606840af427180a2013c5e184051781057e5cc82fd172d003e0af800f00a2012c4a3809704e1057e00780510096251c0af8ad905fa2b6c56e804d151612841f3c1111545057e028800f15ba057c140c49b19c9057e04b800f009601444a3804f156e15ac1408ac0801f003c04b815f04e10a060e6870884e3016438441a183961c220afc00f05ea0bcc026815f03422b8c25089708343013424e84a5151e0444553415f809a2ba45728a91095e2aa2007c04b129e003c0af847d0865057e007804b129e025c0af847d08521dba0afc3df00960ba44a681a11bd6126424e849f02bd0686025894d009e24f40268935122e0ba402086f70ede17444a58e4106ee09c41f3828112a2068426d855b127e012c027893d0e1214040e484d71275068637b81a087cf02ac04f804b01960942138c04d009624d4055809f02c209460cb89388343012c141804f127a013449a891700820942007c04b129e0ba400784331c7211044a6400f8096013c49e804d126a2504020869312720584089894d093a252c720837705d6032c2d3800f059e0f9c1f581a1050609c403680691292112449b42838096013c49e821b041a25442ad893e84e305842fa862505050686025894d1282169c027893d122e066c0d0827112761a6436184d7099a16643b84283820206f2138c1a10af5003e025804f127a013449a891700821bd43b5828104e208641278ca71946195c00780e905ae138c26f86f284e3012c48b82708503138410d8251994e195c16b800f05060a0465182510de716642bd86c28d2712842528637929a0bc44a5415f9296390459585b8812f012c242815f0c6e10cc3498097129625342e8c2e9015e027c1de804b009e24f4026893500a2251c0208443088211bc1ef8e2d07b624e41a6835f02c22524490806d06fa02f42b58559127e254455d85d10701025e3498485086618dc0af82e900a2012c04b89e712aa27a2349c485086610043804097884a1a4c0af8637012e0ba402586f304962652379c0af013e0ef471485670de51a4e219815f0c6e0ba402589c512aa271a24ac4c30a42132a04bc63702be025c21284950d2617f4090461f88de1bc204bc2e90c6e025c21989550c3d1bce378846f19c91bc60098c4b01e9187e31b80970ad6057c219861f0de2) (ReplayFast.packedGroup 6 0xa0612882e9012e00ac0c38b0d00a201340db8111151509460af80e905f2025c015805104a22b62138c013079e03d4236844284a301340288b2102222dbc11b84a9096d08de6b38e2c82bf03a417c809700a208dc128815f03361584379425180a2158456c423781d20be402a80510ac2254a0afc0e905f2025c02885630ac22f8c0af8051009a174459041bb83e201fa0afc0ad0156027c02880130ac214b429b85390aa61d5c0f0808f185630c45e8823714f503a604b805500560144074815f03762da425484b10b7201440278bbd015a02ac04f80130ac614b429b85390aa61d5c5ef81e1011e308c60d8bcf14ee067c11bc5070c5906ee028804d02222c5a0afc051009a2c5c71681110af503a60288055012e2fdc0158ad105d206dc02a809700a2013458b802b095e1bea04bc15f00b20bcc177800f00aa013404b8b1915a60fa40748706812f057c1d9809682bf0bcc177805500560ba402681bb02be08dc08881b7163108de0db898283770ba4028804d12a62c2c6048956836f169c4aa415f92c22b4a04bc2e90056015417782f302be025c0db85a7087e0f3c02681bb19ca2c620ddc059012e126400741b785e60bbc02a802b05d202bc04f8051009a254c58583bd022212bc5ab409785e60bbc02a802b05d2025c0afc04d15a62a244b084af02222a8204bc2f305de015401582e9009a025c58c80e90222260a074c00f05e60bbc02a804d163205bc0278bbf17f60e0c01584750082004c21580f504962e540e5846d0b8e12ec2dc8147029a158c5a38a7914d22f8403481f1041a08e204bc0af013e137c1de405585d2006400980550582057c074809709e201643858706812f00ac04b85a705d203a422080130032015402582bf07a20f340af800f08ea013449a83e90b8e0a0413884ba81d3003c23a854680ab0ba404b802b01d209440db804b00aa0ecc4a540558056003c0af8251036e08dc1f4816f08d60e0c02786ef03760a0c1af835715722b0c570806d04fe0152141ca15095e044450041bb87060cec235823702de1bbc1d981bb158508de23582e9009a08dc54641b784a2057c174800f009a06dc1f48961151906de128800f02be0e0c174804f009a0a0c4b08a8d157205bc1628a1506ca0d5c1b38ae104fe3464561806d00ab08340e680c50082329c02a86570b920b5c00681b719450b1617489610676007c05d81bb1586013c55c80ad013e0104121855b03ce2b9c10d84ec837702ec00f804f1572010400981cd041a06ec2768ab303ce135c0d7428380960e0c026894b126a0b141a6835f02de2524490804b009e24f402085590ad6254449f83810cae1992128c00f02be0e0c04b802b05d20bcc12882b505061214630428380960b1415a8283009a24d40b7833b05d2010466680c10196248449c836518c212c46bc42c580ce01b44908357129109460af82f3012e012c015800f009a24d41f4833b07060ba400c80130586094402585a7009a24d40b782711272032c1d3866f0d0e11ea138c401030e38b4215876b02421804367859e84a3057c02582f3001e02ac04f8485091609420afc0970056003c055809f00a209c40af8ad9058a1214245819715450b16028804b128e013454583e700a2012c4a3835d0b4e0134545816f06f2031c17484750082100c65385f70c421a3c23d83df087e110423484b10896362c028804b128e0134545804f156e006400982c500b20404558819b0371100e04f80510026019c036806914222b5c54b814906ae02321aec04f00a22adc106821b1582156c56f415f812e00ac174801900260f4415f80e981d2171c0af42cb8baa167a138c02b05d209c4253823684e30ba40078475015e027c1de835d069a112a0afccd10b4a03a204bc09719ca057a11bce451a6106862578c0882bf00ac028804b02be0f444a08ac905e62b2a0afc02b05d2057c56581a11c41057e007823705d2025c025802b08ea014402682f3128206840af84bb0b420ffc21f415f9656057c2dc423780560ba40288ac9161a068600c8013057e03a4258815f8b42110a04bc2e90032004c01583cd08ca0afa015c15f05d20064009802b08d611b423482bf012e03d40d04097802603d4028804b012e251c17d8ad0812f0bd41768944805700ac0af800f08ea36bc17480af013e0ef41ae80971c720686028804b129a2b6c1778ad4812f057c2db82e9005602bc04f83bd0b6a187a015c15f001e11d46d78051046e126c16584b7012e00ac1388403185a2dc424581a088070ba4028804d08060bec17e8c1d16420f4c1f1875e812f11d416584b71b5e0ba4025809708060bd417883e105da1d7c1e989dc812f11d46d7804f009a025c1798bc5164e092c1f48b9b03961c1a25bc0ab013e053c0c842cb802611b423480f482bf003c23a8daf009e013402586ef19ca08dc24d815f096e0e0c16589bd13e625944d380cd041a0fa437a824b0c9e265c312819b039206e412785bd13a50b2e25b84751b5e0ba41f08e391b5e0b2a25bc051009611d46d7804d13ce27a44af848707c61d94165c4b50b4610a43b5415f846e11d46d78051009a0b2c138815f05fa2c845f183e309c5057e028827108ea01346168be51646031c1bc820d02de092c0af8023096e38b457a44b78156027c0288041096e063c098814d14fa019c0f88cd28597)))) (q (q (ReplayFast.packedGroup 6 0xf3e2978516879b17146fc43c3844e07721cbc51306b607ec1cb83a1011d0e9e19c828707b50e8600b81e1016a0ce21cbc0a303c10e061ca83ef06090d9621683d486c310d46ca435d834a14a46ce42c590ee09943cf429b84ca1e82141c46907ad0a0614b82950fe909c60678d46847705fc09742378b060faa119c27d067a0c92109c4eb072d06de06b8e1e834f05d436b41a18a620cc428b419f81ba063c0cb8243032b11b407fc5c71b1903ee17b8343005203041bb827b01f6386c32a86570ca619cc14d841b074503ee17b834300520304204840f0536357c1d140e980d2039c0b38c9e815f102420784151215015606c8e1e809b019403180a50083005c16f402b8a4e132200cc585098238442cd40138a4e311a007c0af013e0134174800f00560064020801305ea0bbc1798b1b164e391402a89690779015602080190056003c026801305ea0154071c11715e50156174801305ea01341798b2705de2c6c7228c508027013402580eb05d2259417882ed12c62574722801300aa128c6d7896707c2038c6c0876a81c70134025842912c902ae328832480af118c1ed40518336127200cc0190083340c020404f80ce01b45294019801e04340274013893e0ba400c801300a2084a027c00f021e013a028c051009a0ff44b58475086603fc20b841d0edd013e025802b001e03ac055809f0216261c02789df05d627cc0cb818f096612ac25283dd1b5e27e41f4875f05220a543ae87670a76312a027c04b001e042c4c380ab013e065c17480550ded0106007804b0082013c086810f138d013e020802b009a012c4ac82f51621010600780eb153a012c015804d0082256417981b7161d010600780eb153a00ac055809f00960434027804107d227242508196809f012c00780eb153a00ac1748e4305d606844e24041801e301400780eb05d21c145bb8deb0e6100ae020800f00560434028804d02362c8a020c2e9032a003c01580e901f6014402681b70466038c086805716422c1c57e85bd16260104512819f047605240728aea80830134028804f021a2c04010809f0082019c0f88237026233d40d38b250c3a0de46e2423783e208dc2f2861d034d08ee0268051009e2c0410681b71642027c0208013033e05241388aeb0c16182403481690b9e026c1ba823b163e079c1ab808e84e30134028813102922bac0b48128846f07c403d42338032004c38284d7079a0b0429b8236832b00ac00780e9032a0434028804d1c8e2c820cac5610ace06520dbc4af1c59065617480af0156027c2dc8c51077a11cc0c840fb8ac603ac0ca856b0ad206dc71684a901f506de17480510032004c0db82139a760afa0dbc1b705fa0bec60e41b7983e0be461641959a3202ac04f8473032903a6007802b01d203ac31d40e9801e045c01540e3846601443a981cb170d00ae028804b001e01344af802b01c603a20afc13d017a01f2071ce2d00960144026895f01c6057c4f4819f08da12bc25884a113ce27ac0db86f5042603ec4dc421380960144026895f02de0de402789a1015a02ac10680cd1946093c13a89ce836f0144025815f13d212bc026895f094227ac0b789e706f212c40cf846d009e268421581b712e603ec4dc80cd0d8209bc4e741b7809601444f38131009e26841748041029224bc2dc8067004a030459589d91a0e158c2f089b9041a197a0cfc0ab013e063a0afc04b00a20134087895e81ff1d8421187628057003c0258051009a257c015810f13d1015600c801308d21372015c04b00a201544f3802b001e01344af89c30202042c07f8981095212c425089eb0b4e16e429c8379009e014402589a1033e057c106821b137215544f6415f836e013c028804b134202b40208ca70c42057c0ee89b0836f02b4028804b00d601b44d889e50a2607820cfc09f00a2012c00980c10dc224ba0afc19f04260ba40de84db0a6a140202ac00f00960144026895f00560154074c10b130101560258051009a257c25284af13d60f8c4f4402b801e012c028804d12be02ac04f810b0741003e015805501d2057c00782e9015e027c1de85a7036e0946221809788de0f6a007c15f012e01540078051009e01340258041002625044e1899b12b227041c1816f07d209ec2ac856b17fe26cc27082d70cb60b141b0892a82bf025c02a80510096057c4e189c105d627120afc02b0b4e0ba4007847500a2013407483ff088103a604b80550056003c0558051009a012c020848501d20a0c140815f13b226044af8947095e33dc0b789e70dae0de4497806701820d0c2b189b9041a33320afc281009a012c0af895d12fe05bc2578cf7078627720afc251095e12b414085b908ea057a128c27b05d60e0c14080ab009601041288271130a05bc1f48cf70dae24cc2b189bb058a196c16b84e10aa627da162c067041a02fc2fb42838056003c23a818700aa025c140815f1acd0a0600984a708d211b407a825084e30134025895d05d6258a128c04b1c82252a0afc5b30b6e158425d40e9812e01540158051009e012c4d0899f05d6137c4d2409780560ba4028804f012e03a417c815f175a2adc5e085a7036e09c4349415f8056057c1288281095a129c2dc428184a2057c04b802b05d20a041418051058a06dc55142c5815e027c2b383bd0156312c0c84283812e0ba40288c0916b1) (ReplayFast.packedGroup 6 0x105c05482b388ce32e411b86c508ea19244c4844d0646048c284893b0c020acc286c2631961142665c86c50d5a143440a887f1102131429285088a1b32e436286ad170a2034425850d101526ae19783689353274c5b281111629263e19b83ce815302a44174853813e388a096c12d08991a3642788530832215204fc4f1013d034e4d48ace815326ac461409f8152079c01c8535013e034c2b48e12813f02a40f389e10a6a027c23685c71a0215ba04fc0a903ce1a3401c806f056a027a346c0a9131e105c26b844304ae1a324dec2851c2d263e6c280a903ce263a3d7c7af0fa526ae42688d5110637d4470498f8a6a26940f149819302263c5c18b78910b108c442468d97b62e3c0f48bcc815302a401c868d01a6023c29a856918951a36054803900de1a346c28357013f372c04f89e28d1b26f426b80a9007201bc29a800f0d1a0a9400d468d93c2372c346856f0b6a26aa4f1c2a70035278601c8c3693b702cc170493b927620b24dec0a9136314d44d2c3cf0a3b14742a681dc930326044d240a9835602a23d7c26b0fbd02a601c806f015226c46c2828718ce1eba4ddc5351a3126de22b89b6932b26543dc49b9910609ac42649b7873e125a4d8c9b1135726bc0a58450901311d44c44237846e1a0c300826b05651806425854310910ace440854310fd02a601c8809079e0acc14380a90c0126060e781c9133518066c28081007201bc2e48600922b03c4126460188e202dc300812d07a2265422648098a6a2454404822b03c923c64788980922b13ec48a85330aae156c2dc89b71355155623a8554936f07e44d8c153135f095c12649ab8356082248cc0891be1245e48c8868882f245c45488c3082e235248bc917083a106445049a9962a04344e948e5883623924d2cba3170626ca4d1c1510b71268643b826b10811ba632086e8933f11b46c049698b0625a24ccc179090526560bc8154932711cc6a0498988ce112a4c2c4671b11245629981ab1013156c10145cb901206d448a45558aaa172a4c1c985083e260a4c2c8b9082622724c0c981118523c621088f09307102444f48f1882a22e2475c8eb083e1024478498188122332208c89d082222e21a8c3510b7123ae484841311d525fe1fd8d1b07ed25de44f810110791c4e2618e08801f003c389497383aa0c8c28742e3850a0b8a4b8c4c30a11253e2c1894e927b11b449e496b97d62a0c0f88b9e876b171c1da49698b1a163c43643b588da16e21d5c3b5075602da4b3c4f718c5258e262850a92c314dc1548cf085470a8c1ed494f8a4206944a746fb8986148437d44e38b06138a332c6650995257e65a8de10dd12576290894e92af10b41eb4955807e06ba4a9ccc1074525466e9859e847303341088238929f16646228de49297026c345847a929310bc1eb49479b3217024a2c473127924fe1468370927b14dc6c4493b8a8620aa351cc651c1518d631a86a2926f035c0ad44e7836a139a49ac0f102b52396212840f11c923b620f840911d919e605284828b7f16fc33c485d87220ce2408c5871ac631ca406c80d0a56148c408480d90ba1494406492b82aa0564068808e895b11cc29d808709592466437841710a9245e45d84231139242e431841d10a50e361c6832b06d123fe22083d491f323e460b848f16cd23e6244848716c523ce5b28c1509163062435c0711a591fd62cc87c18b12161c42147bf832e055a3dcc15502b203440cb47b18b0e162443547af856a1dc614383388edf14d46c4476b885e0f523b4c477081a08da3b3c47719211d9608283fe8ec710bc1fb47619b2605123afc0d301151d7602c81208eb70e7c2484759850e1d5e01e82c08ea7235422c87aa8e6b15f46f146f58a421bd2387c70f08ae11643d947318e6222bc22f87a28e63115c22c879c8e47117c3bd470f91fe117c3e0470b88c600fc01d83da8e1314a434b46a19be61a82383c417052a0f1a382c03f05851c0614b8d7a8df7069462346f787620ff237ac52510511b8623586e08ca7194c350468588b61aea2c2c4c10b0a311a1f6c6950d0a1a042c683bf08ee0fb2379c0dd0ada090a378c5811b051bbe03b814489770ecc25d46e1876612d2369c2db07ed1b3e26285430a1118ce31981f28cdb01e436d866d06911b2626c84fd057d1af635e86c90f5e115c3dc46c988b2117c47946bd88b6115422e87b08d6f1efc22f88f88d2722ac22f879e8d0f03540464665988a167a329c681079518ee6bd8d6e8c6f0e2419c462d8a4e006230fc289071e0ce230ecc1518260bac607460b98ca132a300c07507aa17d6143801a8bb306243d244939aa2124a2eacd3709711746007875a8b93003c39145bd801e1d622d1c2ab07f916862908cb28af711cc36286cd0cf61a546ac4555896e1ba21f6c3c707da0bac248455399ca0dca2a3c0cd0bd9141e058819689db31d42cf44e38bb2166226fc477092513761d784390969132601f8372896f1b1c65c44b382e602da256c2b906e512ae34b8d7c894f15fc29084c31ae112962c78c3c894714c46b9412782d2049a24fc0d700c906ee5308a4c804f009c0dd449d8a42383224dc4651c0912662348e06891b0304683443382f2371a201c0cb0d9108ce1ba823282bf00940af43fd88e61232159c53305650fae0ba810687cf14846db43e188aa366a1eec0bb0d6d)) (q (ReplayFast.packedGroup 6 0x286462c831f094233d454b843a80b7031c02d49ad819a0ea210bc2f305e20bac4908a1718b2283a0ecc21703b11dc61a6877085a72b8c1888a111a7e283c06c806b0436011c270838504f633b45008caf141a0194174831d05a626b450a4b0d8b76286216bc4e104f60e1416b419d833a33e2109c30704252c2e040815a93e727cc4ef82f3184927ce17582ef13e52c1e423826b10f92c06405826b10292be65af897b022a2bb2511c84504d621ea50fc4c109d107a650f81ed03d2288a50fca1f03d62be2096c46702590da6239836895c32c04570834114292c061a1833d14252bf600b82e095eb0e1c32f4af3874a19c4330832695e333041d24aeb969a2bfc088899a95d31fac0c4877495cf375405b4ae581b621aa571c0d900c923de22e845f11ed0f261df840707912b7e07683c895bb171c6cb42af855e0d9256cc43505052b5e037807319e52ab60f681eb15592a0629f8c4a931b2d540888b0893170434562439d873a2a02492c98b131a24940f48928931b07ac0f6898c951b0f4416149ad8cb62a324c5c927131607c44d64ad58a723622569c52308be1a5a568c8bb08b21e7a3cac45708be1e52565c26708b21a5a564c35f1a952b1e06e82088d4714843514ac38a661462273c59309cd2b061f78c629577353411dc23b08952ae66bd8d5c956f00d4049439988de0ad41ea422587320892559c26b0b122a9c6eb8cb895630a4422d8aa98a4e18ea553c1b504a517ee41588dd03ae21fa0c5c48b031500b601685fa954737ac234842b154300f41ea4a9d84d6096a54bc47107b52a561d98d2a9523152428b428b865e0a2a424c87f04d62122547c0bb00b52a360b180cb0bed0e2e1c582e4951712d406f84b8948b160422e8696827b04f409d8133148904f6519813d16612a065408a109513005c0304a83952a04d45504a81954604d454b48959c5e047444a477187121dc253ec183020d23f60358069145523e647e810110bd23ce1bd81f104711f0e06d8d2e8f73171425f478b91f223ca3bdc78b0ef606d43e14227844e06fa1c7ccbb020905563dc817502a90b9e1c7828905cd29ee297851894f316cc1014a778666353253ac421132518e6062863900b5257e22c8dac92a310344af46b388ba35fa344c3bf080e25422e0c6b30b81181623d81290c0a1a22535c46f06e529a619b844a94c315f4132845f0955293e01f80e28ba7163c2e98c8e949b03341d245f1808617c2523c37707ca386a521c073044e02da4fbc37d04fe0b424f8c4630899279622b869693c72fd42708bee9377145419c49b18c92096a4d5cc650055264e22e8a92931f266c27089c289bb11ac26e40ad8a5a02b24b8c089132525ae290897092c311bc4b049178a42382a384c53b1ad9009e05f8026893714c424d42b388c20aca1b6c46307a90dae1b685b706d51bae2bf87088923124437585c0922700f407a486b805e01823dfc1a309a108961128dbe8dbb2b344e3810d162113be28c83c309dd029e038806f014d1b26037807506e11a361fd839507f117ee067808e8beb119c4c484511a8a05fc05b409f8d1a245a007c00f013e14d40d582090ad238922e8c56506dd141e05185068b7b2ea40e589be8aa706d44594509840e082411f81e4895b11dc36e44119486244a007c00f0802119c6458535076a105c00743f78a9a27942b743ed8822101c20e889e856711f422642378bf625ec7198940801f003c29a83b4801f003c233809f01e205640ad81731c56119c07883db01e221ac15d89e2815b152428c400f89e2119c04f85350566154c00780ad105e119c29a81e30b72155c11b42bf8a6a1362159c535013e119c00780ad105e135c0f185b90ad2110c512423791c222a446f888311aa22dc2a181d7073e33945e940ad801e174423385350b7202b426c8557136201d41f640ad88ce027c4178237066602b211bc237057e0a1c4d84237937614d42dc81ad007a26c412681590aae1124630826f0d9102b629a89f0801f003c27880ad101208da0ddc1bb178e295c0f88b7e814f027405387be801f119c04f85350566003c26b8552801f0acc191859f0d8a1ab427880ad08ce14d467284d9095a038c2de800f0a121cfa159c0ad09e20aca056c4f10159038e03a85f4815b119c29a85b90aae0f3c199853508ce16e42ab851900e60f3c2cf89ab013e038c0ee80ad07db263c62640e39b1e14d426c80e3007a31ec1268159089231841fb83ed0d9327dc4b585bb17222f740f88a7487db0fb436640e38a6a038c3644a25944a2f2453581ed1711289651281e903e2297a512ca4f03d62e024fbcb9d150207c45f443ed9046207c413882507da27d64118455104d27c61e7855906dd27be22a849693db115422b88aa93d703740cb4243816a090a4f2c21f044a14624d5c4671375261e10f81dc92cb00cc031493b8886095c5f9490b97aa29b40f88b8a8c4702c4311489582222c42121c0a504851236014848c910b028c05a83bd0add214e4298889083a2252429c4191109038e14384d8815302a4553894d02222a3a054c0a901c62592054c10b021a261a04fc09f0152203623880f107b51a3648584230d1902a629a83b5015118061d98d86815302a404f853509b201bc2e48c4c8a1314943674395872a0b82054c853013e13c429a846719ca16e42ab898f1356) (q (ReplayFast.packedGroup 6 0x17ce2c085f2895715f4255477186da1dc422549638982139a4acc57f0982149c6328e088d13117407686888977171c23584ba9283107455843e587ca30b2490c98d137d246629085291059243e2628dfe8beb17d419a80b7120f120409648ff835626ba476c52b1595239e27e800e91cb239447688e70826241a3fdc03d151907a63fd81e91441225629784d8903b09ac40e43a586ee0e923adc5751bde14622afc4270b3d09ce2a18962845f115c3ad4185845e061413942138abe34ca0fcc3331575022e109853b09b2126c01b81f9011521763c182630f21201613388268f7f099c132881c858f1604163428185021efc40047fb80ee07a457b81f1160515b6051856c8f7f201414082910ff50a06140880481230344048437388ca0dca192c37f06491b7601d803702b11a1e01a86868d830344336c0350119199e2e38d908a0b14c4282465983ba078c11581a08c6f1064549462b8062018a312c5370b8e31022a5c54d0a95188614b802a856f0adc04b461b8aee11746b0460d8b3e047c2ff86cc8be711740768d60815f02bc2f98421084e241a2f9c0af121e02bc20d89088a1b1b742868a8502362562286c115021e2502222c9f913f616ec4e943e593e60be44f443918a5a145a196c89515f10c36133852b0cd90b86133852b00f2117c31942d78a7a1362127c401191908ce1358101082a2cba116c1d704d6098c12d42298a1a09ac0918d6b09c5088e14687be84430a3437b421988e223fa10bc3bf052e116c1e342138666345a045c08b0146035463c81e0841b14fc48c412986f205c432f400586f2030419f81290c1a182433385e7064a001403e41f58b6a056a0dfc3531b0e005c31b41bd81963482005c32d0a62145a001c003001624845058d031b6506de2068419117106762758dbc8307087c0fa409585e6016a00ecd1d00b5002e00e8a01000627f404a800a82fb00cc68240038006041204acd0314150186142821280a314cc104404182ca314a004c6710cc208ca001c0091242000c17482288013000c1118a15045a284405982f9141e348c27581bd1435000e1118a1500060de450c818302f227f4500819d04462854001837514260de450c822d1422002450b830f158100261118a1500060de450c818313fa05e40898a008007088c50a8217037e0884500800312420024506818113fa01841118a15042e08b450881b7140a05740508113142e0c3c2f98ae31406014450440098446285410b81bf000624840308221140206dc502804702ba086400489fd0306314c50c4009836e28141118a15042e08641168a1100120f7c020800a80c3088c50a8217045a28440db8a05016601b40348095142627fc144817b02fa05fc4fe8a0d143200241ef83e305be0c3c50b400384422804001806913fe05ec030400d8cee100a001c1b7140a06f450d8003041a0032001c1bd1436088c50a8217037e06dc502815d0006073400642218446285410b81bf036e28140ae801d02e605dc49089ff141a01a410c8003039a06f4504855b1435085e06380cb042d06fe26d822d142206fc4908311045a284405980a115120b820dfc4db045a28441118a15036e2814023815d016608840df82e11b1e0a14509806d1b6a17b2110c1b7140a086411041bf837e08b41868a10845b088c50a81b7140a011c0ae822d13fa06040bd818302ea28344ff8a191402086403480cb049e24841798c52849f093c11442d385d6343a127c223142a08b44fe817b13fe01a40ae81b7140a011c0ba8a01019606045068219030628641748c52845b093c5008111124208b450b80a11c3d093e1118a1506ee06dc502801d02e605e40bb892113fe286450680c707d21b02116c223142a0ddc0db8a0507ca044c500801d02e605dc49089ff141a031c36042238446248418e822981420192110c2211419088e0de8559143508860bb818100c2280210bca01003a2482030c11113f9010605980a1061e010403041bf942e36cc08e8175140106f60de811113fa06045068183161906f65008177141a05e458641b987d20b520dbc0b1037d040e0c0810681d30374675404b86ea09f4193401d820628440258a1b001a007407441038622127a006c55b1411002e0898a16801305b4022824f0012329c6518621001a06f2004c0090016040a0cec1111241066e0b1820f0cbd03a667689fc803b085c502820d01ae01240db8c55142e283c13d8cd518ba0194501801d063a066c0e48a1506ee033452380e90caa19644ff861b0c4a06e41278a0d033a08a450342178096286c0e0c22d0381012e2a0821713fa08840258a08844334fc5078385161e06dc50b8e1b0cb2189406b8c7100ca280c111822109ee0712111ca05043613840cd81bd049e28340cfc22302ee067a025c0d718b6035c62a8a0f161e0e1402580170062280c1698a05036e019450b82e9063a386c50a86550cae03343158673074a0ea419d8ae1090e28640bc839110ba290c2818dab140d0b4e0e482d709c219643128e18842f035c10b8d251429085e50d80d702ea085c5048c5d002a0b4c05a819e85a7012c66e85db140a0b4c503421794360e1458780d718aa283c13d821705a2195c339839b02ea06dc0668a4d142e0ea45708485090e064450c8449088a0562587c3df161e0fac4fe4b0f87be035c1f283e9142e) (ReplayFast.packedGroup 6 0xa7c00d48ef85b610b44bf48e988b620fa3b2c9070ec912ce259824c8d271a4c22e845b0f391dde3c4845d10811c8e39187ff08b21dda3d9c45d08b61eca446c82310ee08b4460488b90ea08b445a448392321bd446c43b7890611741db48039162117c3d2477f8efe117c4014889854e1672443c49905ba25fa42ec82911b208b443e485384ce20a2427c2670f8920561378b0717e51ff653884bc8fc3020c1b74779806e00ec0ad43bb987e12fc1dd86de89071ff422f8778876f116c3bb41b7836e231420388ba875b0b9c1b5438d871a120a05bc3b7075a02da3dac45b0f691b86414826310f919e629389e48c97217413282671029181622f88f48477118c11d45d5814219e22e9c0350a111676079801a89c7120c0bf8450896f385419c4499954612621ebcaa107ad12661608d948253083c09443ed810a0b02096c0511151027e2158d9480a3014404f883d07da04b421388a087db20f454985c708d204b420083ed08ea174c2ea897687db11a42e384b9093212d2096c5770b3e1b0c3238872813f0144096809f082e10042bb88730f3612dc44e83ed08ba12ac29386e1113512de474840711de214c65884b70c95027e0968051109e101c04f44a58a4e12aa096c051025a2a4c137893a825b04b441e428388d612fa096c5890aee2a4c2cf86c50d86192431e88731962095409182b312ed03e619b851680a320f407c887305060144450855f0c8e1b0a028c28310e620f407c8a691bda03c469d8401094a11d44c4812d056e0142141c83d10e603e41198db9113d0976078828281f320f454984e301f2105c45084a512a211d4446889e81f3138c549883d0fc21214098889d084208cc2ce84a5192e2cbc07e86c5070e03e4324860504b9214e09182b28fc311b42e38d8d14d1138e549883d11161f84429888909c6254423a8887111b119c40bc44d088634f41fc47e188da171c2c48d91111a363440b86fb0fc118fe080826b0c7e320a323c26b1876191c5078c8e8c7f18fc2e98649141f11d412e8851824627c204fc401013e2144230847d141d2a56210884e952720f413588728aef15dc43942b785460adc00d4a71814a02cc0c74a6f8222072c5a543a7874e0cfc19e8a6e874f2fe41a18a70859b361c25f405188e20f6c52782cd02b638540cb83a701ba0142534ca6910e5055669e81548beb07c43e345c98b9217d22a5c5c90a95293e2e48a4e9523172457342258b920892071c5c901c52a3e2e48c4c875717241d542a18b920a822edc5c90bb52a362e48dbe9363172466f46a78b92353a05bc5c9016d006e2e4801a8d431ab4353459593621b122bbc2650f3500ae22d82970b2a15d42bb86a10055223e3808d5c90a7214c4474a8b86462772544c53f0112081a542c7011add29a6131881e8127024c701803507b529362e48a690035292e14382c0948f0a5c44e4a258a6232124e4c52d0add066629b8198935705cc0a3818e89671724077801a847f1724044871b047e09042398da102b212cc1d6832b0419183620a860c82e325ec4e4848b138903f607e8171165d09a62dd8252836706cc1348252924b108407686208e97160c22f89ba8e7f171c2308d8c83d32494512811503d10076063837700391c6e04487158a7e08222cac5270b291bf629384c1135517262e486fd09ee1cfa37ec6fd0e961c6c55987148e97172427f874a839f073c4d3478784c609943c3451d8a3a145a1e4c45d01da0f2251bc33f07b92436486813b026a2a92486c0030266292a259c07109650e16033806d146d0b561c282d486a315fc2c0890c80ff0dd419f83a3198201fa1a7c34f06a1290e1bd83a8912311842e2847d11220fe2510c4bf02f212d2391c4570e45262e4c589be937715f465f4905872626ea3dbc2d31a9234d2372c0690dc91ade35b845d08b61eda430c86108121084436486190c21054434454786f6151a41ccaad0005194e035820b194d188622d82970ca61882419c833120a14ac41c48338a52149c419475d89823822351c57f0d451096212875c8e0f211c293883e872b0a141ca42cb85961c1a50dc943022a2a1a28dc1db0a35224625c81751121286601f84d71949285e3c88a1584d61e22448ca8b031e12e22eac42b0baa37aa3c9c89108b21e4a509cad108ba11543d146e188fa1b82508cac516aa042c58449f993f2234a1a2c3450289283e2268d4307f11756159847d0ba908ee11d8450941b09ac65a4a0b84d6323a3b8c4630ee11c062938700921f162c48741b9870606e2383c4550e0d0cbe1978aba941305e468f4a0786f62932502c43519290df61be8e4e94070cf402542d386ee0b4a500c53f19090a8e23782a293ff14dc54a49fd803e2a3a26ec5c509b927ce231844a8d83053436049e786362b924eec52d152123f603388fc93b3035456445098a72142211cc37b04710fde29683f691d70fb4475438d88ca0e321abc28507b50b3601c828706ae0b0205fc0bf05991456115851503c10f961f289f305ea0bc417689dc87cb0f944ec82fb05ee279a4eccc1d05fa27621f2c3e5183d27ee7258c008dc3171c3704303850a0c0a4fcc1890f51165622b829708322ae2276c42709da3242248c477092113a62ca82cf098206d4274460d820218324f4c593154d0d96238836483a706d40e9498d801e1402380c45b0e01))))) (q (q (q (ReplayFast.packedGroup 6 0x132c14688d30af2090404f88c108ba2b7a120c0971102088611988ca83a71ea44fc88d308b204fa0e8c1990b121664362867b0c1e025c3d4895d11020744460845d01da0f2c1468e2311b21c0414a88b5114e14e431283b113f21bbc1b941d18e8e165c0e981d111b1074e2c485990d8618f43f881b30b1216643d487450e8e1d0c3f886cd0d2a17fc29c8add13f2234c22c84ed151e125c07e852706f222d424e80eb056d06662c480970b2e095c0cc8aa1027223042cb88e70b321b1446c848303a61c0429b88b4827304e41204199812e165c0cc88e711b1066604b859704ae088429c80970e8e16242cc86c50cf619242cb825703a616ac29388b50112088c46084bb078e15ec146819911a512ee3a383bf1196241c31789b1110208141e4c1d51539088e07882b683a71664362869b03a623042a383b511a508862c485990d8a1a6c2d685af03a6230438084cf1af622d411088a683a7088c48a4097812e074c1e48789154e1f4c4058525151e21144a788470e6a14d456e87768793074c04b87d31016165c4a788e7108d0e661bc849c83a7025c0e987890b2e14e4284884709860e6456e8841124a189441f4399812e165c0e98509108e14843c4884510762a3a12fc5a3001d074e04b859704ae1c642cf81d30d8a211c33d813911fe388c4b9884101d60a3415288e90795074e26185210b2e095c2cf86650d8a068c34d86ad135e245448b80eb10820a343108a0883a323fc4448e22827320346f682a712e503ce03286271c1e24da04bc5890b321b1433d86cd0bfe165c07985a10a1204e404b86cb0d5207440e9825f0732149432585890b321b14324899311190e6640f882300b2117407683c9079604844128291030e11f425d882084bf165c07985a10272142404b853515b907be215809f0732380c12f807914e5074e2c485990d961aa404b81d10a6a1b143e2884f0a4a2b7452287e683a31dd40e884f10f4d07460da890e812f16242cc86cb0c521b142cb8257032617ec04b844316be13c40e88189114222ec02c80ed138e383c56641d18b121e8c3c1879b0f3e1e9c2928059036a074c2a381ef03a1025e2cb8257012e16242cc86c50bf6064c36686950d9618a42e9852504ce2a3c45080590d921cc439a46c98e12068c27881d1036a23422e9c827103e062402c8b5f136e25ec4108c6f0e11025e32585d30e120ad412480968bf715f43ba87eb0dea1f12284cdcf035623fc71188890a1117b6153801a8ba71cc43ce85230e6916860798597001e04e627e80f38b1203cc2cc86c50c9204e442e4509935e174c07a413981e604e439f87390e761cf43f687a50b12166436686950bfe1b0c31e86c50afa176446784ed08b2125c1bc87bb10fa2b4c0d988b101fa127407580ed056e22f224ec121084a031c2f643b3839a2f52145cce507fa038c10641398b1203cc2cc86c50c9204e442e4241922a255440641398a720ed4079859704ae04e43f6887d0b2e2054559844309ee235a09cc7ed122a23dc31588a304de2c1c02c89be81e7090414585210b121664362869b0d5a125448b828d0c9617ec547850901e612744ff83230b42291450240f38b121664362869b122e0a3424a85210c9617ec5478509013e171c35686490afa1cd45698057047603ac079832312d6150409c853703320ecc3af856e827304e443a45fb8f0606943ba4509904e06943f54241851616242cb85990d8a1a6c24a81a3135e1424037803500360904197808c848314e4051824103ca080a145c5890b2e095c2cc89190d8a1a6c32486ad092a068c48a828b093b290c0d28823111e2082145c4950346245448b828d0b2e0cec23985370d922234259849d025a0a2c2fd49198b2e095c2c48919098614842cc86c50d361ab424a891703460a344d789710a1201740a68a4304de16242cc86c30c7a29bc4d0888f154b09ac43a4a6f84a6095453789be9233246448a4a8f88b21cd2521c7e7111e1f92504c971107d281643b81d7104517ee12f853707620da4191896b0b42150c2fd48878856221a37ac5251595183637a88250f422a945658ad3118a28144564139904222b40eb81390c1917662ec88ce80a3165c028402b883200aa066c0cd1485224621888908317032c0c5419987660662197c465065d18de06f8a08870b01a41c243518afa0d422bdc4550af5186e2bf85cc861b117c18645718ae2186a2a3c4550c6d07e61088546833711940fc40c98192066a0dec165037900160b58004831705940c54973951e12ca4b8ca8912e625c2558c42108522272556c82304c621da553c78904ce202a402c8050f452a9641282670f4120ee41d82650f112a8e3d1826510f50a6e14d8878954320b4131888094d31e741338820941f20b413387a893cb21d4132879c92bb220413287a892af14e456e488b960e14a4580425f9116208205fc067017d088e111880c827304e412f49198346257247bcded1231218e1358c8290b70a7c2ce8ad88f7721f413287a485b311c43dd428b85b20a74145477188fa34e43b887fd06711ef621388628f6b1ef447b87b48efb1df422f88008f1b216c22f878c92a32c2408a89be8f67233c22a88bc8c0b1ecc30248638842218a12ec43504b91eee07889568c0b18143dd47bd91ee1ef2429c8530f4924ee3d382671055246640688f58562) (ReplayFast.packedGroup 6 0x1b143248ce30d060e1c2c1850315662a7412981d5036202b40ec852b12050afe449852b1035085e10b85ab076e1c8c3be809f051a00643bf82a591de221a10bc64b0b0632e44dd86c5082a1bac29387c883db02bc04b812319c61a0c2a0847514f613f40ee80a3016202d409782b3089a0ef42da83f68247192c5808a170c3614ac31040af83da0afc15284cf06a220cc35b86db0d021434267835110661adc36d86810b6219342eb89690d9e1ce41358a9d1962312437182550cb2075409184750a8223e421f844d015e16dc10b8519082114363cc88971bba226221fc4610899103e2078766854b0afc0f689b904de133c084825716122e2c15288db1106069431f8812857f07b415f826f04ae26e427e85ae857f0aec15f44158f9e14ac40042a18b7a2e2a0f6c2a1012e10fc296857b135e07b44b38414887f025c19b89ae8543042404b8257112a1cd42ff82a1122600cc21f850c8d9f242443188688d131e543c941ed84de2adc08480f504ae00bc0e181ed13722e2c5d489bf1612072c15241ed8386095c137864b0d9e2e2c5d48a6d137e072c344890b03da261c5e546cf91161b3a1d5c3ab0e321a9c14146898f961dcc3e686890fa11b7636e892a8e8f1fb43f287eb00561f9a3a1c5891b910a7e6ef836d053e34ea39ec1a50b411ce64368ddd0f1d093e12b824e8e4f25e439386988dfb0a5c37e47359bee0aec44a47278c7a27a216dc4670eca0b6c40b471b8f56099444147198756317a28ec5310666147237ac57f193904f609e8a8300051bc613284a6812b015c69d83130881008e01180948ddf20e455540f98a3201cc07c801a866f0cdc2ce46d38aea1682210c42111791b3e50b80970336188231fc63f10691b263838a9d10fa149c43a46ad8a4e14a441045d38ba61eaa332c53707620aa4535465990e2320c488462d8c5a0474089895a8c5b25f408a8aee853f0a7c2ce462987a20dca310c74b0c350f161e2882e8bdb363c2bd4373856e0dca2a3c5ed0c42151a2f6cc0b139a0bd460742bb857617b2310c2fb05da273a2d7c43f0b5d187632388748c372a9441f460d8c3a183460682f11815183617682f71821168e4bd85a316ad0f161318882858f1aec16386f10d3e0f12279c65909e5182e421826b10f1104644c8411106917fe44a852f01c614722fdc95117e5174e0c488d48b5f23ac5f945a385de2d62284c01b0cb214222d0c57f0c150946128897a8af714b428e454793a60bbc6094337866e08ea284c4f300350cbe19784651baa006a279c3311a2d0cd619a8d4484030804104853303c912ce25981a9003513be2b18e2489db262c58444998a561cd2215c42b013e0a1424c44cf8f0e1efc3cc44bb89ae140224ec46719c9120e64682bc882b152427742a5854a1f72157c2af01c5089e11381c114f50e661cc899a880f135c4aa403f807e0b021dccbb3022a2bfa1cccbad05e62ec20e7c1cf1c76265c0e68b88839f2e9c0e78b7c86e700f4161425184a22d7215ccbd917ae0bbc4d942b7802e03d215ac92d12660bac49742af807a00fc126425f93f6097c39389c48557383c315824c854b0404403425f9c7a0bac4e0425185f22d5a127ce230356244c12642418772171c6ba8a211aad08b6449845f0f2d08a638d8a89043e0792110c8af052e22ea0f7c423136e31d461c41d3907e117c3c441d18b361b1c30d41b3880e223a0ccc07300de081a092c293148d03fe26c82a50572006a07ec6271a7e082204bc0fd012e108446080ff012e109c21480fd114e234c68888ef08d2027c45a88dd055e0a3431688d881ff025c20a88cb01fb03f404b84010b2e10a421080ff10c21ef454a81250a4213f4432412588fa1b4c0cc886681ff03fc04b84270852105407e8401108620f40e8884481ff025c210842901fa165c09288610f7a2a5407f81b30a4a148c40788570772097a0d9c19909e6219a0ccccb90d8a1ab436783231a7103fe07e80970f7a160c4328195101e1bec3eb40fd812e108407e80ff0b12166c362864911190496127809681fb049404b84270852105407f858901fa11a40cc82af103e166c3628649045a21ca0ccc4fd113d03f641380fd0a4a114c23888051375049604b84270852105407f8589080215f42cd86c50d3604946468199013e0a3448b873d11ea228a0ccc60d113d049645088c51a223234457880515a61e8a07fc0ff0366025c21081250b12166c36280970afa1e7c55882c515a622ac1558e2281ff06cc0cc8097084204942c488bd0a420b144dd845301fd074604f8d11053e1dc20d9c9570333025c21384211176025c2138429082a04942c488c51142344439888af0a462a8c4dd4125812e10046468421084e065445d40fd918a0abc4504097812e212c0cc809703a2283c2c485990d9a1a542ff86c30c7a1b1432487f1105a22040d980fd118204942308228824b1ea407687450e86183c2be89f911a6074c47684ed13de04941cc40fd8482025c44081d1105a06643d485890b321b14324859704ae03f40f7822081fb09042c485990d8618f404b87f1110206cc0cc81d10d8a20b43d487450e861b3434a85ff0b2e095c2be89f911a6064c22c88ed09da2d7c24b88b501fa0de424e82b509fa03ac1284241812e074441681990f521fc450785890b321b1433d869b11b2120c6fd81a5151e)) (q (ReplayFast.packedGroup 6 0x11c409c891503520e3201bc1e3016a00dc2a4898c806f02d400782e70306078c29681af007600dc0ee8dbb014602c4249856f032e07d2173c1e30a5a11cc17381af06d20d12173c0b5001d060e2e38362816b02d417385c3030607740f1854d13910d8e2368d9103c502d61738db10b8607740f180b50a5a312c1de42e781460772136c5810d090026004826c83ff00dc0ff81ae859f044c08c811d15f62abc1c7899084db0dd419e86d0848b0bac1d2422d83fe1b72103c4ff0099073e31689a8827b076c10340a986c612fa026c25709ea0914026409193a6045c567404d84ae169c02682471a7501360488257092201344a28451057a02a421d849d07ca0b9c6d28988815312440268257128a0af422880910b4e11b4672844b07c9013604882470152019406d80d7009a01744b280a1025e028c13682570b4e04f450b860c8153091c0e7843b0326042405441cf84ae169c12380910922189415e82cf01a73694172838b0ff902460488247039e04241378a9304ae169c06941cf8a7208b2069c1cf01a507a65c989d503962eea048c49104ae02440f489450b4e120a0f4c2470122124412b81e9057a04242d389650c4a064c05441e9848e095c2d38d3a839f286c08d810f12b5024612b85a70922095c2e18091128a114440681c3021207a420488e5039d1026228899f0ac612920e7c4ef039d07a63fb87d50ff20a0408084091635024612b824707b209bc54981c30212024447289771629024608486250122019465680d708c21ee2048c0a90ada31fc04884ab03ba07a43e344ab8ada31fc252c983039d113e0ad844f02b11146707846708a1104620887ec845b017411680648947028409744938146344a167c26f0a8e285c42489a10c160b3c076841f15b5124627d825688a3017449b80648153260c054439d831222821c1cbad07062ed209ec13d073a0bac4868b35121a374454d444f82e627aa225cda505ce112a21fc6a10a1510862bf867887c30f84643840e882b1f9c22a87ea858f15fc16344118fce0a543f1440d800620e40f88abc855b0ab4043849a880315fc22d86fc8797230c22a88d48107020c51243b7852a0a4c455438d8a7236442ab851714960f6a198c45b11750ca60bf832908e6025c2cb8331150215942ae8ad703420db2198c17f0652025c2cb820d066201d41b64329865205fc04b847306d3159c6c84329812e14c40bf83b506510a762988331053a0da2194c59702fe025c2988473098e095c0538329068a06ba1b6c25709650d16239808709910ca612680ef0a110a7e233832883df14a439e417f812e09840f740b7992a10d414f4083866611946ea85310c5e11446b2817f016e0dbc0418a910a96146a05bc5310aba146c05b433788d6199a14fc3330a62344415489f314ee05fc1c642618a0a35942a0855483df0a7c04b853303de03e40d182610b06186c65c86c50d86192461d8337188e1d6c0ea89e504b61a2417f433799721b1432484c704c2025c14f861b19c615042d68ac303aa1b22152caf11a690a7e07c81a304c207bc53486ad0e620bfa130c29f012e03e40d1852719721b1434d84d1051a098214fc1ef0a4e03e40d186bd05fe160c293859b0d8a1a6c2688297058909866fb833700ad07be39f81ef012e1ab453484ab08a6199a0f7c73f012e14b456e852701f2068c2c281ef09ee1ed449d84a483df149c07c81a319721b1434d812509a103e605780f9116207bc05780f90f7507be05780f903de200c25541ef83de098407c80af0b56231c4678587081a11dc2ec849284c316ac28f85ad01f202bc56e82608537214c25541ef815e03e414d82a50bb2233c0f788a3085a07bc14f88a2854b02bc3f68847054a235c559887c853703e405787bb015e03e440182618b0622f43d2842101da29d42cc852b0d8a20a4307867b0e7e0f2c2ec8344845f10b41b641b38b0e06ca0e9c1a503e503e60e989e5012e074c325883b0b12166c362864905360b1407c8265142a2e14341854108ea2b0c0ea885104c103e60e9809710760edc14d82c50c9614cc2c4859b0d9a1a54365865d0d8a19a434d8add10f608bc2bb84110b12166c362869b0cd21b3434a86cb0cba08bc2bb871f0c9614cc35489630a8203e214dc5890b5a0a5c4a081b3111e00642bb829b080210441328a150e861e9c07b8ce8882313dc43f43b78eea09943ef41d383a620fc65c83b70d86187434943b783a620fc04b80af197212ac36286ad0c9221d43648b8503aa150456141d383a61624252845f0d26166c36186470f21074e29381d3095507462be81d10aea376215fc295057d010606580408653113c52642cb88320b2a158c58d092103e6231833701f20ac41ed42ff8da626ea117c5270eba115c211822f073e0a4c3898477068e0ca417f42dd884608ba16bc1a505010afe20e881080ff030403f424f80360b741ff422d81b2082210bc60b15260b3c42441ed97de2fc417989be83b3117c1a440af8b2e239c2cb80af1b9e0b5c15d824e815f02bc091c59711cd02be2cb8123015e32e43618c3b0946025a091cdf7012d02be05781ed042e07643258cb90d8608b4349812319721b0c137864b04ae2e2c0d282bf0c8e074a15fc81908be1e02116c22d0c0a191c3c641d983b2192c25541d99116192c3568097057e1c1c65c86c30c7a) (q (ReplayFast.packedGroup 6 0x2745d580cf14a200a406f8bb106860f7c16986550cc2178c08840cd813a2eac06f8bb1133603345d680e907e22ecc07d81b914a103a604e8bab01be2ec44cd80cd175a029405080a307f62bac3538a5106860672066c3ef07ea0ee204ec0df176202741bd8377071e2eda04eccd9014a028c04e8ba9037229440668b4d01ae2a345d1820f01d22ecc122816902da2cdc69e8afe848b266c00f8067004e02e42f889810236082e1248ab481d32ea404e80a5014603345a68a8d1746083c0dc8a5101ae266c00f804300ce0f7c01380b907de0fc45d68aff02da17dc2f8865b130227dc5278bae819b03344cd80e919362eca074c0a1022603a20dcc0cf01a2266c5a680cd819a0cc2088c0cf14a2035c0888b4c833b029406f8bb101720914339865708660f7c1694111817201f41be819c819b0fc40888afe8193135c4c040ab8e4a032201fc0a10146029406f8bb1176a122c5a686a714a2035c4cd801f01ba2e8c2438bb3004e02ac5d781b906760d0c0668bab176e0a1c108820b0c72260426b8313007d082e5d8834317562e8c0f381f103f3101c5bc41b981562ebc05080a3014a037c5d8848b169a1a9c528806701ae266c02180dd1746009c0dc81e703d62e8428a8bb708f207e20dcc0a10146029406f8bb109162d343538a5101ae266c1bc802701722bc41ee40ab81be2ec42458b4d01ba2e8c05080a3014a1a9c52880d713360de413f833f037228dc05585e08373037c5d8833f004e02e405181e703d62e840f0850315e5010606b899b01ba2e8c02080df17620de401380b9019a0e8c33885e307ba079c0f58386819b03745d1806701be2ec41bc80b9014a028419d8343019a2eac5d0828704160ce428181b91992193c07441b99b56293c5bc40cd86760d0c4828287175501065db80cd174603745a68049004e037c5d88041080619cc2a280270142195c16a81b907be06f60838afe80832d3403380df1762009c02040cd80ce012406f8bb106f2009c05c80a104220334337865f02de03a60828afe8047266c4c0802316f1000606f8bb1176a0de401380b9014a019c0008aff008a05bc32f85f70cde1a3c1d18343175611ec1ef83e300ff0c145d9400181be2ec45da837901720294051809d00022d3406b80e913362e8c021807f0dca34f459b407f804e037c5d880b90cde0e8c0668343176e01845d5404f9336007c5d180df1762009c051807f000f079c0f581dd1741000603380df17622ed41bc80270146013c1ef82ad0ca206f40218001000e266c06c8ba305be2ebc19f807f064e079c0f5850303c22e8216fc04313360c4463142ad804e037c5d880b9014a19bc1d18343067e2eac5d7830518c62ecc184836e809f2ed40b2806701be2ec41bc80b91296061c01380df0086266c18887510eaa0fcc25e4027809e037c5d8802717660bf44cd82f1175a0bdc5d582e901ae2d34684827782262bfa0cec38d175d013e06f8bb1004e2ecc17e899b01ae2d3424784bd19b2288c5d44027873a0ba406f8bb1014a09dc030819d09d62eac1f983ef055a363c57f8bb501b2033c06b8baf074e013c0228ba314a22d3401385e10ca206f4501820b0a06339c5d04277976e0b7c5da8bb70142028c13b85bb17510b7e06f8bb106f60e7417480b9014a02841c08ac107de2eac5d782df05f201b419e80171336017c06c80cf1c3a2d345d18a5115fe009c108804502c232a21cec2e901be2ec41cc8bad05d625945d54027804e31bc5bc438f80c22eb21c6c13508922cda1c3c51517410dd66638aea86df04744cd40df81b6037c050828a866304745d942ad93362ec41cc82f91a462eaa145c10515d508fe509828b11ce105411f836f11a61154460423f8516284c47384531baa0cc411f81e709e60ccc4ee8501055a006a1b7c3cb047e160c37d87b285170cc44a28a12847f0cc450989f5051603bc0d4823e8517284c4fa845305150cc64f68331115d0da62998209010a0a7a040c5b50b6602045638b0a86c711b46c8434f93720ca4583434589ae0af20cac0b3032a0ef2167c40d0ddd092e2368d3908fa0d3c25a421b8b1e094c3748c8e83d306ac05741c984d627a20bec46d0ccd057e4938a5905e6297209bc81d102502f629a8d68806302f40188256817b01740c38a6d017a04dc3e18c9b17e22fb41a18c6d14222b140af85eb0cee05f4032862b0142036448581e882fb0c3c1228bee826f2fcc08c8113158a0e3c584403180ba04dc0e480db00622fcc08c8ac502fa383a018cc6d026e326c5f681c901b62fc402e803101b2242c0c380a114da28440f4c1071c3a0f7c3db8bee839304dc62d802f158a046470f8bf2806300c462d80db0c5604dc02e8c6f02fb0c440be8bf314da2fc45f680fb17dd04de2d3813681231e9c0c488d0808f011c048813789fe0d12023c04709fe383a023c24b09ea2ba40e781051a3605740e181e90392188c56a84fb08a6176427f81cf1a7a2ba42ad856b0f16011c02c8368808f275c4ce896f13a20e1c023877b043601a40658041026e33344ac88d083930d8c08e82cf133a07244da4369873a1eb2048c091023204744a1436397ba2ee40e689d2868b019470780a1020a0d140858113159d0d16543811916290b9e1f98108816b02d404b41f580de01d41b741838a92141205ac4c70b2e0ca427b825701e2) (ReplayFast.packedGroup 6 0x5e40bb8175166e2ed45d48aff00d2043455a82150d822e8c19d8353018a083c5d7827d06fe17bc19240058012001c5a68001001a063c002805d000e2d340ba8aff000a266c1dc810d09622ad43608c43193100360038b4d032600260028007169a00040a68ab5004a266c0868aff02ea065c0028007169a053455a80251336046c5d980c702922cdc0a8800d175a0ddc0248001094212c45da85b902d600245d58039186a0d9c0fe808f00462e8c0fd85dd0ca62e82004c005000e2d340a68ab5004a266c08d8bb309621214010800d07360e645d6801d005200245d74029800e2d3400281510b7200944cd80c7029a2ad40a48b3701ca04c40068bad06ee01241ad8397045a2e844c08127033e2ea2012c05d00090036002805d000a0e6c0038b4d133600340128ab50d82053464c853f034e0ee401483590b7212c40c9402999321b0435f8cfe804b001c5a68025133500360028007169a00040068ab5004b043408d8aff00fe2eca006c14d031e05d400683b8800b001c5a6800502f22ed4025803f15fe00945d5899b0772043455a83d1007a05dc5d48029008203d40a78212809700945d5800118a9001601f80251756000400283b918aa266a020c5bb176d00160128bab005200fc57f804514a203040038b4d0002326c4cd810d156a067c5d4818f13d626ac098814f094212c459b85b9176a039c1bc8005024e2ebc5d08513043e07dc0f04029804a2eac0038b4d000231544cd804100522bfc01fc00719da2d32014c03f026200040128bab18aa266c0038b4d021a2ad40a38b3702ce0f44528899b003e0e6c189804f175a0e641bb804b057a0cec014404f9336010c5d1806700c228645db8b79130223ca025cba314a2135c2698b79130208242fa403f800200945d58c551336001c5a6803f0626010667683b8807f00040128bab18aa266c0038b4d007e01041dc403f800200945d58c551336001c5a6803f1302135c3148ab5021a2bfc020c175031d00fe0038b4d000233d45da8379004a2eac62a899b00862e8c5288067073600fc1cc8061176e08440208239017e079c0fc403f803e016c2ef8677135a12140c9402981822bc403e40258002009417482f900ca266a012ca5106860a341cd8007169a00a4012819f007d00960038b4d004a0d0c060804b03ce0a92025c007169a00941a180c1009604c4578848c8097001c3798b4c807f2ea4038807300ea2cdc5d0836b04b21c82014c02913362e8c528803f06861794331867307ba281c0f381eb176e2e8428a822b03c22ebc281804a807f266c32b85dd13fa26041058007169a046c0868bb315fe00fc03f8bac807f05d468682d2805329440008065063e0c445d980fb175900961bd8379176e08945da40078002001c4cd802515fe042c36f8ab4804b001c4cd8001004a00fc5d88029000231545d58da707be36a418f8c6f00aa2eb43138b79174629440f887b6807f001c656899a80532ecc08c86b515690096003899b004a2ad408c8bb319362eac59b8ab50266331c5da802705d20c6c1878bb10706032c245809d00ba2942013c00100c90096003899b00021ad2003c00714a2014c0c3811d17660dd408b8ab515d634f408482e7166e0f7c1c181350eca2eb4029824916f200345d58e0104f60b4432a85e319de12345d1856b176100361e88912800f014c0c3811d17660dd45da8165022e2ad457580c30086000401a828b030205ec59b810905ce001c046824901ea1c241e8842d0ec63804096400787062eb41ef8069175200d40378153003609e400382d10cae329c107821d1746084c5db400780020ba41cc8e0113c20d7c0ca4001804a037c5d88001000e2cdc22685b708ca00a4528813502762d3455a80d701ba2e8c006803b007a26045bc8209175607c41a187c8801b00040038b370052294409d8ab5004a27c409880f4800f000409884a28003037c5d88025176a0de401380b900522944033800d169a035c06e899b1746010c00f8001090e00fc5d98bad009e01fc57f809b1a2a2cdc003809900f62ea409485e08137007c02180670c0e18242ee85e7013627f411a807a8133035c4cd8dc1028e043455a407f87e60faa027c025007e2eb45da80df1762121c5d9804182d605bc59b8da915fd00060068b4d01ba035c0148a51004a2ed403f80990002013c5d68041175d01fe05c80df1762009c0128bb506f200a4528800d169a02ac04e8bab08f60f7c03f83eb15fd02ae3458675075101fe0128bb5014a0f7c1f483e300fe2eb204ec34312a61232006c025176a037c5d8818b004a2ed406f8bb1004e003430c40298142041406880cf15d500960668025013a2d3405080cf14a20584012802901421e840838aff02021e22012c0cd026200945d5802701be2ec405c80d9019e2e8c5288343091a001c2f485eb0b9e19dc5038bb7030a08f45d44025805202745a68103004e037c5d880b901d2266c06c80cf17462944033811117660e0418a8bad00920ddc0b18169156a0094003807b0bc202ac32f8ba9042206145db4169862a383a0b1c0a10262058609a812f166d040e0b181611752040c57f4111813a2d3401480a1022606f2074c053019b027401480a1020e2baa04ec029014a028406b899b020e10cc1dc40078146001a014c0cd01ae2d340148bad07de0fd413b8bb28053)))) (q (q (ReplayFast.packedGroup 6 0x28cc491818d0a26077c30f8023145228d451682ef039a1f8a02fc93d08da0144077899f0b8a017c218804d00d201ac0398397167101ce034806d16890186236814d0151014623685c509f210e41dd8033075e011451083210dae092c05540338b8a10e423683bb01de017c028814709721124019405f8d820b32028c06900ce055c51d892319da045450e403380da019c53f8a49023a24c2015c06700d6099c0e94019898e165c0bf832900be00ac23880610a4e01440198219051a04b400c845708460e7c2cf86c50d9a19a434a834b00e6125a00cc4c700be165c028802b02fe0ca4019821900c2149c146801911a200ac05a817e80a30184293804902fe00ac02f805110620a4c00c80b5106d0146030802b00be160c0bf84c700a2115c29384710526108c1cf859b0d8a1b343348695069626dc039c077030e24d2030c0490652208402f84c70b2e04b40bf8329005611c426385970066017c030844107ad01860bf859700be00ac19484c70066025c10c80610a66038c28b85410ed222b2030c02b0652131c2cb80330f62166c36586a911f6216403084e90ffd01860bf802b065202d4480402b847e017c19480970092165c20b8061005622ac420889d0a4e04942c4839f0032166445f86c50cd22a2c1a3402b8652025c0bf802b10421cac41f889b0a66162416583b7057e16642bc863b115a1b142d6869b0c92119c4838335099a26c443a81a30792080a030c05f0b2e105c11f8329115e088455488ba80bf017c03081b700e61fd43618c3b00ea0ca4041883f141a21d2041c1b31082283443b407580c201cc19488af036622ea039c05f065205fc45688f7118a00ac45c406191ee05fa02fc05f0a4e05fc0248061002a0d94477828d003220aa030c04900c2208c45d805f00e6025a030c05f0a4e0a5c00c802b09ee234202fc597065205fc26388af107e021445584190b3e1b0c61d8875141611d416d88b315661d1a024c04900c2079c2cb805584ae04e2024ccb90d8a1a6c2c181e700c2017c26380550eea1e7437d8dfb0f520a340244061847e14a40f384c7012e018403a851d03a20b5c17f40758b2e105c11f852903ce131c194812d076e18ec556406189ee0ca429484c700c216140d2874680c3234445f802b1165017e098817e80ab05fc414852b06761c3c14d4045875e0a0a01dc537196d00ce4ab8033002a064a019c2570066255c00a80b88067017c0198015010a00ec02288a302fe22a2022c0850eb2027c03a8a41002a079c0228389077a036c2d182890b3901161ef804516b900ee0198a4100be005404283df03ce2d6c01d8b5d067e0184022c04516b20bc43db8b5f0c522d5a022cb5d0182019c0418b5704a234d417b85e116be21ac1f983ef00aa33645768b6116a62d54022812881070a143ab403b96b600cc520805f002a02140418b59085633f40708539041200ec1818b57068222c40bf88b681072d6c0198a4100be00540428ae5059233941e98b570b460d04030c8a302fe238a02fc0150476095c157805680670054138808500661b0433686870142095c082805f013e02e4128812c80bf0f44196403384ae37ac00a808504e2064c01980b9025a09442d180d519f900ce0c982711a9602840828236802b03c400a847102b202240428deb02aa2654041806106ae0ffa00ac0f11a7a021400a805f012e11c44a48deb1372020c01980891b42113c28381e50409020e2388949010a003a019c26f08e2252412b8a97010a0b0401984ec80bf11c44a4809704ae37ac54b8d3d002e0a8c15382850106056c70a85070db205cc02f8275013204b2041c1490c4e08da00ac47112922a5c6c688e70106005414385570721005654b8085002a0b0205cc5d302fe1762004c26f00110216117842d01030c1c4bf406187da2a5a00ac0150a6634a4042870b010201842e440ab86160eb2052c97f014a02aa01cc2bd058600e438a40a5814a26f2055c3d907f60e541fc40a5802e276c082406380ca018c0528afc813b0624212409b99ca0f9204cc9b903d9023620289c4810f0b2450f407f881612b203ec297117e0a3440682650f4d01ee234885b07a901ce65c86c508420b14039872f08ea11dc45c8467066a241c14f89b103520da2039c9a10d0501c602685a880df14ec07f40618a6604f2005c54f0015017618b80fc80b7163c4a3404f8a5a2612025c5cb10dd012602b849b0336052c53b403784ce00da021c4c30de901064b186a512f100fe27d88e6807b162c2a184c50a4610fc272403788be14ac2e64029876626fa013c9450ede0af2012c3330a6237f410680870a11008e12186230bb500864c789ca803f070c000401d898207ba006cd3d14fa1132004c9b916a9001e2e185a8800b14042b580c8800300040038b4d001a266c00283b902ea065c0008007169a00344cd800507722ecc08d8ab513560acc1f54005800e2d340028bb1095e064c00e813100122944006899b003e02ec0218067000a2ec40038b4d0ab215ac5db8ba30422008403d85e1195618dc0ae8af5176900860f381eb03e22e8401b8b78803b001418c8bb0801b00145d8831d004d00260038b4d001205440028ce5176100260028bb1000e2d34000805d133600240c884af17660ee408d81a71569002602e899b008600145d889d91756001c5a6815d02e6) (q (ReplayFast.packedGroup 6 0x25c02882ab0fda01644e3817d0885019e0188b5480c31ebc490405f851a0a4c1b0801080bb0a5400840038afe16c430b85cd0cfa19042fe818908360114076813f12be1acc2f98121023e15c40a2816f05320a3c1e083dd0bca17842fc80030c0637a40d8812b04d6094a028c17f0f7621f404b85890fda2c1c55988d7015a07542ca859a809f231c119887c80970a5c163404581da0f82009c8f70e361eac00988d50ea6011445b846f05523444466866500ee0f6c07585d30ec2103a024c691081d011627e88db0026235447b871b08421a443d58085081e2332009c74f086a01ea008c045114a1f8c00984fb1146004441e404589ea004e4548097002622a42968044802720f43f184f1044e22940da8012808b228c022801880731c1401c40098ba60022002c1ab0a7a00140cc806e800b13ec12b853d017a13c427e80491c4601740024049838e07040e28dcd14f22212002c4fd017a02bc27d84f11c46000402580490002237c0da800510aa217c1cf808c809302bc27d87f2807b0124461803d117e21dc3f38ab3108101262e1804f117600f445f87e709f622f402481a5104614e442081b51402261427f88ab057a1e7c0c981c3024a06245a74049807a22fc02884c10b5a132c34c863d009101460278019118600f445f84c10b8608fc2d085290a4e208c50088aa8093210402487e6809f1cfc05e8823117a00f445f87e706ba1a6431e88410093072443b4045876a05fa01ec4f5118600f405e88bd0083171c04b836302fd00f627a803d09e222f201ec019118500ce315896509b100460da84db038600042c9804d1526094c32185a70d52021c4bf400380060042016c3bf08ee1702015c5210a860102010c0211b1e0f3a013c5811a15008e199820c802f1494139401384ae0002001c013017a1cec2e380170df211b40018d910e8a32e46a98d548027000c009802300321cea011c1a3015e000a009c0170df2004c3a28023007e1cea011c4950d5e3552009c7370006008c39d80490e22005c37c80030a5a160c65c84270d8a1c7471280130e52022428283330aba37c2009c6690006005c37c806d00ce115c00987010a4e1084260872d069202d403e4023802e1be40918002802f005c00180230e7602bc0f480bd03461c4439b826708b2009c29282610e89009e001857d00ce01ac3194023826205fc001401780061ca400b8737017a1cec2938a610e39005e394800300461c4400b872d0832000c0f48a850e75005e00b87288047000c09880f903461ca42be806b05c1005e001845f084e062400b86cd0d2a26dc392808509be1cca00bc55f000701a40368067000600b4011871104ce005c39680330056064c39b84590312050430986170d6216c4013891f123a246c3a284470666024a015c74d0dfe00b43888023017a00cc27a873b0e8200ac31a835c806700b4388874d0a5200f200bc74d002e008c016871104ce01a403380ed08ba050c308867d00061d346ee873311221cdc2fe809d0dfd00b600186f9005a14cc3a685c31c92289439687290e3a0994019803d89f61cea019c06d00ce149c14b826d0cd60762016c74500461d3401684fb08b201b4035871d0de21cea016c73f0e6d008e00186f8802f13fc39240038e9a000c00b802300d21c4438e871704c609ac658864d0dda20246474017804601a400b84750e221c7438b82631962330c505402780da01ac292850f0ae616c200bc02d002e00cc0a58027029201ac1378b51157e34f40858b048067009c033806b005a09bc52b402d99961c5a013c02303c6144c4c240178046005c28a8023002e078c00b802300d2019c2898027147a00f40164027802e144c01183c3004e01a40338033007a289c0228a3b09121cda022c06900ce169c517403d87120d4c06a84ff077900ce03480670b8613d427f89a30e82363c5148a3f09c228d2013c0170a26008c0348067004e28e4016c5c30ade0fdc6624027802e144c01185c30e6e01a4033848b0ade0fdc6628c7f144d005e034806b1682009c027806b00d22d0c00b876d0a8600b200bc06900d623f401181bf167a122c2438b2d167e034401989a306b6023c00b84b6806701a403585a51671009e034806b1682170c47e802300d201ac013851113462cb439b848b0ab22cf2016c4f50e81009e1c988fd00d201ac0df8b3d0e6e122c59680d113460d6c04780170671008e29c8984800711b456a899f09fe14dc013899f08da1714033806b000610c40798725009a093426a81af03fe1de425784a11312318c0af85130741000e013899f00d201ac646872500be000c016802300660e5c59f8b3b05f625b2011c02d08da052427a809b0f72180400b8d268007267c0138c8d0e4a017c236806700d6056c001818d093e0114028802300e613d404d80750e820b24381803d0e19017e26982bc80a301b403380450a2629fc08d8930808b019c03589270236297a019c06900da2d244ba811b1531009e4cf85c500a2009c21c803300c201141aa81470709009e02880f108da009a028c99f08da0144079893d00be052c39286ff00ea158c03940758cce01d402c80670ac20ad203ac06d00ce01ac30f8a5b1262077c0e68a5280e701b4033806b14c6299c4948a5505de144c30f8a6480bf24f4236805101e6267c034806700d6017c0ab8a2b070a) (ReplayFast.packedGroup 6 0xf40128581002e1cfc11f800d098e000c00a86970dce013c02380411415005600b853900ea013c011807c8007009400b873f047e003400a828d00ba007439f81e7009e01a4019805107620ff4001803a803b01d437b804e802b012c01280170e7e08fc351806b0096130c2c0807500a2119c053804f0066011c2c7802b005a01ec00a8229034606a41f38699187618f4505801d04a9009600b845b004a119c03a8005001e0a5c01386a30095009e00b8025000a003c05d800d08ce01d4013864d015a0754035825a804b005c04380170a7216e439f805100660a5c263833b001a011c035826f0e4e01ec27b82bd0116159c606401d88ea03dc1274017804a01b429b800d008a00f42c0801d001e02f411f86d50d5613c403d8017018e012a00bc01703ae015a00ec033007a0114036800d034a016c02584c3007e01bc052801d006d00fe012806d00b6012c01f8077008a015c0eb8033034a14dc00684730086189411f40438096129c0218323127d016e0198045004a01b429b8079076a08fc02d4079808a00cc036806f00b7060c00e807a807f011401981a5007a003402b81d703e618c434e835d07ce00de060807a804b0034019802500de01cc01b800f06a200f4027804500760a5c01cc1a5003a0c3405a8042806f00f4012800d009e011401d8079017a00ec03780730b021b6c30a808301da0512012c06d007a009422d804e804b011400684670066013c05c81a5052e0094021866700a1003601b800d0a560112006c00d009d00de006804f0a4e021a006c0c9001e1484025800d006e00fc2808a8108e615240d08ce50ad200e41fe403f80d600fc00680c9001e148420b804b0b56014402380410106016a03ec4731502022419980c3011a0dc42ae81a1007100360068037819202140074023876211cc053829d06d9003601f80370192003c290804b0762008c21e800c807f03240078521066e012a01bc0c9001e1484025803704de13dc1d8851f038611946b2848103ea00fc23f89b10a9a076c118403f866635943f080b6806f03240078521009613dc03d852900fa00fc01b81b50082086a064c0050a3a012c29280050089031e19989a4818b064c0418b5e818714fc6fe40c189ee0172042c5290089010e021804a8103021404080bf80d609bc12b82ab137e016401940b3820a2482057c2570326020c5ab8b59015e02a405989e712f502ce12b819301062d72052c06f0de9020627f84f5085e25fc04082850166333a040c0810ed616d41238c928103020427a80a4810310bc04083d8814b10bc05283d8816702cc082868c8177119c03a8463007a119403d8401009d02e6473800e816f120423f8a90816b0c8c4ee807a80230c0400840af85d60042055c2f1002102a61778010813f0bcc008409d85ea004204dc2f90021026617d801080b301640084097883e004204ac2ed0021024e17e80108123104c008408f88160042046c5370ba101be037803b08be013a037c62500dd022e1cf8010810f0014007407f80fe0042007c00f11b50036007800c8027003c0094083801e174a03ec00f026d01ee00788de80eb003c38d4073801e133a037c00f0ea501b600783c480d7003c4dc4069801e1d2202bc00f1105014600788d4809f003c45b404b801e2382023c00f10990116007882e807f003c409403b801e1eaa01bc00f0fa100ce00787f2804b115c20d804a803314c41a68d76801f003c0f48037003200ec43e88d71566211a007c033007e00cc04b852d008a0094007404580321b8404b852d008a32e436280330afa0ed411f8697008e14ac4144047803222c2022c0970066165c296800f076a011a019c0450065011e07882d9012900ee01d804589fa003a020c4751ac900ee00c87ec804b0ec423981f5004900de27b800e806705fc0288846805f0a4400840218542018200fc843002a007c27a88c8803f1fa40da84db002a081c00f4015919a005401088c6802b1f042cb8329115a005401e88f1111d008601f8020802b008426388f700290086007817f09fa231a006c009001a0084019802e801b00240068033807a233402287aa805f00342ea8c89032629f451181cf00621b7c01b8a9e804311ac6f38537048235d427b85c7007615b453881790aa20ccc1d5400d898e1194006826f004213740c98a23006600bc023803795de043c5b2402f898e1194006802109ba288c0c9826f0066073c0238a9f005e0cba019cb0916aa044c5f9402184de095c1a785fb16122fcc033810f187e2b12004c4ff016e199464a8961065610d415480571a2200844f880f113320022010c14b1a6e002604b82570011003e00a80af035a025c29781e90b2e0044007822709ae203427880bd0bda00cc2ac856b18ae095c0c980010572168c5748091039a0082019c01104ae00cc12f400f806e005404b80af0b2e003c27884bb011500de2c18011002a07a401e841d0082025c2cb800f09e202f43498227009e000401b85530fc900de20e8cb90d9a1a54361863d0d961aa4362867b0d8e15f414883c70af201ac01b87c5105601a4413406b99721b3434a86c30c7a1b2c35487750f4e1e8c034c1b509ce09a416e404f907e202c55384988083165c12b4015802a00660208018802b165c034884700a20154034884700a200540274069908e165c008842904ae))) (q (ReplayFast.packedGroup 5 0x1fec70a8a108047000c008801509b60714000800904de00744f1800707e6170c27d8081001e313c2b5856117da00a41408061189633ea00ec011001e26fc26d801f19ae2fb404d801c803f004400789bf17de027c00ec55917e1005613780b100220034004800f0a0e02ca009c09b17e1004600184fb0006004c0018009001e2c1c3d7800d1446170c00880810b52268402e805913820af429b8c4b142e18a40c9818901da24e2008c4db0012003c58387af001a288c008801500b20b8c172838b1b4a05c44068c688023182c2c88a23011e136c10b84c1047e268402e83bf078e19fc34f865d0d52133400881cb143d004e27a8848801b000c27f8003001a004c1e685c5001e182c3d7809100b2271c21b89a100162c1c02e89c1080e310c1a2401b803600744e780991825007604a80a913a5006e60789cd013a302a006c26f0006004c1e685c5003a007c084801b0872003c49084a90019007e084801e803b1cfc0018013079a042400e801f89da3354508401d9902004a00dc5fb187e019a009c0030b8a004c21c85a88027000c27a8012802f13d40014013800609bc00783cd002610dc646810901a617ec00ac00f0f5e085c02c89c28027000c00783cd002626843d7821700b2270c17189c100ba13ec58340138006003c13783cd0026005c084801508da070c1508061028e12842264017821213b200ac0030026003c13783cd056e376c08481c305420184254801b006a2b542b6826f0de607740dd87c48027000c2e285a8801f0aac001862704de013431584511c1e019424f8ae30102028c050812f040207740078a3103761e1401880970b4e2d92007c9a1142e2c0407682ce801b13542dc4005800613fc002400b89f6000a004c4ff0005001600180810b6a01c2001c003000a00246e782bb1c45002600280bd0012000c27e808104ae1ae4005400980aa000a002c003001e15fc040801f000a013c293801300de002403a800d002a255c02840138006004c12e80be8027001402780030102007c0288457001a1ae4045806b0561003600980028013003c002804f0a4e000c040801f0afe01b4004805108ae004c00a40098012000c12e800c801301140078005009e149c001857f00de00ec03980090066017c01c400980e600ec03785270006020400f857f00a21a5c0244005801e15fc00b806f00ea1894002804b0a421aec34f8003001201ac237808112d2312448b8475051a27cc1ed864518c602ba002c003001218940028500802f000c6f68222802b022c03f400d82720204026400b8006020422080c4800b002c23780810666138c19989f28007015c00b8005001e) (q (ReplayFast.packedGroup 4 0xf2003c00f004500160408006800300240058543000200140128001000a005402980590022020413780130fae1f643d7805d0042006c00c800c802b136c00485410a8600040028015004b01643ed40159b1e0e42002c0090a82136c00080150016004c002803d0026018c423826f00ba025c4ef839508890056004801312fe0042000c5430012004c00580150022020401e800f04de00943f887af0822025c296800d189600043ba80ed159d0096040803d09b606d402c80970386269a011c059012e004c4e94001848e0002010c0230042024c05589ce80472744608809d182900864e9809f1825007e4d0805d160d007601e805d005e22c2001c945000500562e180028027000c2d3800080230134000400d84de025c15e87af181d0016002808105c60f52003c00100120132000c00309fe000c27a826f0022003c4df8007002a0714000800d17da026c00e400d802209bc00789bf003e2fbc0098081002a07140068c4f199e2fc40498bf307e6286470a8020803f00540e2800104de004400789bf000e027c00ecbf10ad600a43f74007802a004426d81c500020024007826f137e001c009801f13c5004e171838b00262fb2003c0030022002413784db002a0714000801d13c6003c4df800d09f6001c1f9802317e2026c5f682851a46) (ReplayFast.packedGroup 2 0x24137800d000a002c04b80010006004400d8013181d00060068097002e001400580070eea1fbc00c86b30b1600042df40058016003c3d78005012e016400e80110006285c00a80ed00262532003c26f000d007600989de800b001400f401b800a007200cc0050821005600283728023001415e400d800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21013 : (runProg 6 (evenMask 217) (s21013,get4 s21013 0) p21013).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h32 h63 h64 h76 h84 h89 h90 h94 h96 h109 h116 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u25 := (R u89 Z1235 89)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u125 := (R u121 (R u89 Z2960 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u91 := (R u121 (R u90 (R u89 Z1265 89) 90) 121)
  have u93 := (R u121 (R u90 (R u89 Z1268 89) 90) 121)
  have u81 := (R u121 (R u90 (R u89 Z1270 89) 90) 121)
  have u73 := (R u121 (R u90 (R u89 Z1271 89) 90) 121)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21013 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5142 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1123 u94 94),Z6886,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2242,(R Z7749 u28 28),Z2242,Z2242⟩,Z3439⟩,⟨⟨Z287,(R (R (R Z5517 u32 32) u93 93) u96 96),Z287,Z287⟩,⟨(R u1 Z1674 1),Z7031,(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u109 Z2440 109),Z3713⟩,⟨⟨(R u12 Z503 12),Z5733,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R Z1842 u52 52),Z7220,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R u116 (R Z2716 u84 84) 116),(R Z4146 u84 84)⟩,⟨⟨(R u71 Z748 71),Z6786,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),Z7508,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5236 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1161 71),Z6905,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u12 Z2258 12),Z7800,(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3501⟩,⟨⟨(R u71 Z320 71),(R (R Z5591 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1741,Z7074,Z1741,Z1741⟩,Z2487,Z3782⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z6713,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1866,Z7273,Z1866,Z1866⟩,(R u62 Z2777 62),(R Z4380 u93 93)⟩,⟨⟨(R u1 Z827 1),Z6811,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z2048,(R Z7568 u28 28),Z2048,Z2048⟩,(R u116 Z3114 116),(R (R Z4982 u32 32) u96 96)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5433 u32 32) u91 91) u96 96),Z88,Z88⟩,⟨(R u120 Z1224 120),(R Z6936 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2293 u76 76),Z3575⟩,⟨⟨(R u7 Z338 7),(R (R Z5613 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1761,Z7121,Z1761,Z1761⟩,(R u57 Z2509 57),Z3854⟩,⟨⟨Z676,(R Z6738 u28 28),Z676,Z676⟩,⟨Z1931,Z7340,Z1931,Z1931⟩,Z2825,(R (R Z4451 u32 32) u96 96)⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z6840 u28 28),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u57 Z2093 57),Z7613,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5036⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5464 u91 91),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1473 u25 25) u61 61),Z6983,(R (R Z1473 u25 25) u61 61),(R (R Z1473 u25 25) u61 61)⟩,(R u126 (R u109 Z2377 109) 126),Z3663⟩,⟨⟨(R u71 Z370 71),(R (R Z5648 u32 32) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1814,Z7158,Z1814,Z1814⟩,Z2632,Z3879⟩,⟨⟨(R u7 Z710 7),Z6758,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1965,(R Z7450 u28 28),Z1965,Z1965⟩,(R u120 (R u116 Z2916 116) 120),Z4562⟩,⟨⟨(R Z1073 u93 93),Z6860,(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2194,Z7707,Z2194,Z2194⟩,Z3372,(R (R Z5103 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5176 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1128 u94 94),Z6890,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u12 Z2246 12),(R Z7760 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3446⟩,⟨⟨Z293,(R Z5525 u93 93),Z293,Z293⟩,⟨(R u65 Z1698 65),Z7045,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2461,Z3752⟩,⟨⟨(R (R (R Z543 u73 73) u76 76) u91 91),Z5759,(R (R (R Z543 u73 73) u76 76) u91 91),(R (R (R Z543 u73 73) u76 76) u91 91)⟩,⟨Z1848,(R Z7248 u28 28),Z1848,Z1848⟩,(R Z2740 u61 61),(R Z4162 u84 84)⟩,⟨⟨(R u12 Z771 12),Z6792,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u71 Z2007 71),Z7518,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z3022 57),(R (R (R Z4953 u32 32) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5241 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),Z6919,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2262 12),Z7812,(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3512⟩,⟨⟨(R u71 Z326 71),(R (R Z5596 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1749,Z7079,Z1749,Z1749⟩,Z2493,Z3789⟩,⟨⟨(R Z621 u45 45),Z6720,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1897 u45 45),Z7284,(R Z1897 u45 45),(R Z1897 u45 45)⟩,(R u62 Z2790 62),(R (R Z4427 u32 32) u96 96)⟩,⟨⟨(R u90 Z907 90),Z6815,(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R Z2055 u56 56),(R Z7588 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3120 u122 122) u123 123),(R (R Z4987 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u90 (R u89 Z1322 89) 90),Z6940,(R u90 (R u89 Z1322 89) 90),(R u90 (R u89 Z1322 89) 90)⟩,(R u109 Z2336 109),Z3591⟩,⟨⟨(R u7 Z342 7),(R (R Z5620 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1765,(R Z7130 u28 28),Z1765,Z1765⟩,(R Z2581 u52 52),Z3861⟩,⟨⟨Z680,Z6742,Z680,Z680⟩,⟨Z1949,Z7384,Z1949,Z1949⟩,(R u120 Z2852 120),(R (R Z4461 u32 32) u96 96)⟩,⟨⟨Z971,(R Z6845 u28 28),Z971,Z971⟩,⟨Z2159,Z7639,Z2159,Z2159⟩,Z3319,(R Z5062 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5471 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1564,Z6987,Z1564,Z1564⟩,(R u126 Z2386 126),Z3672⟩,⟨⟨(R u1 Z402 1),Z5666,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1818,Z7167,Z1818,Z1818⟩,(R Z2637 u52 52),Z3883⟩,⟨⟨(R u7 Z719 7),Z6763,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1971,Z7461,Z1971,Z1971⟩,(R u120 (R u116 Z2922 116) 120),Z4602⟩,⟨⟨Z1077,Z6865,Z1077,Z1077⟩,⟨Z2207,Z7727,Z2207,Z2207⟩,Z3378,(R (R (R Z5118 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5218 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1139 7),Z6894,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2250,Z7777,Z2250,Z2250⟩,Z3454⟩,⟨⟨Z297,(R Z5535 u93 93),Z297,Z297⟩,⟨Z1723,Z7050,Z1723,Z1723⟩,(R Z2475 u64 64),Z3759⟩,⟨⟨(R u12 Z551 12),Z5805,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u116 Z1854 116),(R Z7253 u28 28),(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2748,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨(R Z806 u76 76),Z6797,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2018 71),Z7535,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3032 57),(R (R (R Z4966 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5251,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1177,Z6923,Z1177,Z1177⟩,⟨Z2274,Z7826,Z2274,Z2274⟩,Z3530⟩,⟨⟨(R u71 Z330 71),(R (R Z5602 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1753,Z7088,Z1753,Z1753⟩,Z2499,Z3806⟩,⟨⟨Z652,Z6725,Z652,Z652⟩,⟨Z1903,Z7299,Z1903,Z1903⟩,(R u126 Z2806 126),(R (R Z4434 u32 32) u96 96)⟩,⟨⟨Z919,Z6822,Z919,Z919⟩,⟨(R u120 Z2068 120),(R Z7592 u28 28),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5445 u91 91),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1361,(R Z6961 u28 28),Z1361,Z1361⟩,(R (R u109 (R Z2346 u105 105) 109) u125 125),Z3620⟩,⟨⟨(R u71 Z362 71),(R (R Z5633 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1787,Z7145,Z1787,Z1787⟩,(R Z2586 u52 52),Z3866⟩,⟨⟨Z693,Z6747,Z693,Z693⟩,⟨Z1953,Z7425,Z1953,Z1953⟩,(R Z2877 u127 127),Z4477⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6851,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2177,Z7668,Z2177,Z2177⟩,Z3328,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5497 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R Z6995 u28 28),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,(R u126 Z2393 126),Z3690⟩,⟨⟨(R u90 Z485 90),Z5678,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1823,Z7195,Z1823,Z1823⟩,(R u120 (R u116 Z2693 116) 120),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z725 7),Z6771,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1975,Z7470,Z1975,Z1975⟩,(R u57 Z2933 57),Z4686⟩,⟨⟨Z1088,Z6870,Z1088,Z1088⟩,⟨Z2222,(R Z7736 u28 28),Z2222,Z2222⟩,Z3385,(R (R (R Z5123 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5224 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1146 7),Z6898,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,Z7791,Z2254,Z2254⟩,Z3475⟩,⟨⟨(R u7 Z314 7),(R Z5557 u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1732,Z7062,Z1732,Z1732⟩,Z2481,Z3775⟩,⟨⟨(R u12 Z559 12),Z6001,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u116 Z1861 116),Z7267,(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R (R Z2767 u113 113) u125 125),(R (R (R Z4320 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z6807,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R u71 Z2023 71),Z7548,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3092 u52 52) u64 64),(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5301,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1203 u32 32),Z6927,(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2285,Z3547⟩,⟨⟨Z334,(R (R Z5608 u32 32) u96 96),Z334,Z334⟩,⟨Z1757,Z7102,Z1757,Z1757⟩,Z2503,Z3830⟩,⟨⟨Z656,Z6733,Z656,Z656⟩,⟨Z1920,(R Z7333 u28 28),Z1920,Z1920⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4445 u32 32) u96 96)⟩,⟨⟨Z938,Z6832,Z938,Z938⟩,⟨(R u120 Z2073 120),Z7601,(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z5014⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z5457 u91 91),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1461,Z6975,Z1461,Z1461⟩,(R u62 Z2364 62),Z3649⟩,⟨⟨(R u71 Z366 71),(R (R Z5639 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1794,Z7153,Z1794,Z1794⟩,(R (R Z2611 u113 113) u122 122),Z3875⟩,⟨⟨(R Z703 u94 94),(R Z6754 u28 28),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1959,(R Z7446 u28 28),Z1959,Z1959⟩,(R u120 (R u116 Z2910 116) 120),Z4498⟩,⟨⟨Z1046,Z6856,Z1046,Z1046⟩,⟨(R (R Z2186 u105 105) u122 122),(R Z7690 u28 28),(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,Z3341,(R (R Z5096 u84 84) u91 91)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5512 u32 32) u93 93) u96 96),Z267,Z267⟩,⟨Z1659,Z7011,Z1659,Z1659⟩,(R u63 Z2411 63),Z3707⟩,⟨⟨(R u12 Z496 12),Z5715,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1831,Z7204,Z1831,Z1831⟩,(R u116 Z2700 116),(R (R Z4071 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),Z6780,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u7 Z1986 7),(R Z7491 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57),(R Z4911 u84 84)⟩,⟨⟨Z1108,Z6878,Z1108,Z1108⟩,⟨(R (R Z2238 u105 105) u123 123),(R Z7742 u28 28),(R (R Z2238 u105 105) u123 123),(R (R Z2238 u105 105) u123 123)⟩,Z3425,(R Z5129 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5143 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1124 u94 94),Z6887,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2243,(R Z7750 u28 28),Z2243,Z2243⟩,Z3441⟩,⟨⟨Z289,(R (R (R Z5519 u32 32) u93 93) u96 96),Z289,Z289⟩,⟨(R u1 Z1675 1),Z7033,(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R Z2452 u127 127),Z3716⟩,⟨⟨Z519,Z5738,Z519,Z519⟩,⟨Z1845,Z7227,Z1845,Z1845⟩,Z2719,(R Z4147 u84 84)⟩,⟨⟨(R u71 Z749 71),Z6787,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),(R Z7512 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4924 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5237 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1163 71),Z6906,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,Z7802,Z2259,Z2259⟩,Z3503⟩,⟨⟨(R u71 Z321 71),(R (R Z5592 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1743,Z7075,Z1743,Z1743⟩,Z2488,Z3783⟩,⟨⟨Z599,Z6715,Z599,Z599⟩,⟨Z1871,Z7274,Z1871,Z1871⟩,(R u62 Z2780 62),(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z864,Z6812,Z864,Z864⟩,⟨Z2052,(R Z7578 u28 28),Z2052,Z2052⟩,(R u116 Z3115 116),(R (R Z4984 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6937,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R Z2294 u76 76),Z3577⟩,⟨⟨(R u7 Z339 7),(R (R Z5615 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1762,Z7123,Z1762,Z1762⟩,(R u57 Z2512 57),Z3858⟩,⟨⟨Z677,Z6739,Z677,Z677⟩,⟨Z1937,Z7342,Z1937,Z1937⟩,(R u63 Z2836 63),(R (R Z4453 u32 32) u96 96)⟩,⟨⟨(R (R (R Z967 u81 81) u84 84) u91 91),(R Z6841 u28 28),(R (R (R Z967 u81 81) u84 84) u91 91),(R (R (R Z967 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2097 57),Z7614,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 (R u120 Z3301 120) 126),Z5037⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5466 u91 91),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u62 Z1509 62),Z6984,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u126 (R u109 Z2380 109) 126),Z3665⟩,⟨⟨(R u1 Z389 1),Z5661,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1815,Z7163,Z1815,Z1815⟩,Z2633,Z3880⟩,⟨⟨(R u7 Z713 7),Z6759,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1966,Z7456,Z1966,Z1966⟩,(R u120 (R u116 Z2917 116) 120),Z4582⟩,⟨⟨(R (R Z1074 u81 81) u93 93),Z6862,(R (R Z1074 u81 81) u93 93),(R (R Z1074 u81 81) u93 93)⟩,⟨Z2196,Z7713,Z2196,Z2196⟩,Z3373,(R (R (R Z5115 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5209 u32 32) u91 91) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1132 7),(R Z6891 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2247,Z7769,Z2247,Z2247⟩,Z3447⟩,⟨⟨Z294,(R Z5526 u93 93),Z294,Z294⟩,⟨(R (R Z1706 u105 105) u113 113),Z7046,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,Z2463,Z3754⟩,⟨⟨(R u12 Z547 12),Z5772,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u116 Z1850 116),(R Z7249 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R Z2741 u61 61),(R Z4170 u84 84)⟩,⟨⟨(R Z782 u32 32),Z6794,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u71 Z2010 71),(R Z7522 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4959 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5242 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1171 71),Z6920,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2269,Z7818,Z2269,Z2269⟩,Z3519⟩,⟨⟨(R u71 Z327 71),(R (R Z5598 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1750,Z7083,Z1750,Z1750⟩,Z2495,Z3801⟩,⟨⟨(R Z625 u45 45),(R Z6721 u28 28),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u109 Z1899 109),Z7287,(R u109 Z1899 109),(R u109 Z1899 109)⟩,(R u62 Z2792 62),(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R u90 Z908 90),Z6817,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z2058,(R Z7589 u28 28),Z2058,Z2058⟩,(R u62 Z3191 62),(R (R Z4989 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5439 u32 32) u91 91) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u90 Z1328 90),Z6941,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R (R u109 (R Z2342 u105 105) 109) u125 125),Z3593⟩,⟨⟨(R u7 Z343 7),(R (R Z5621 u32 32) u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1768,(R Z7132 u28 28),Z1768,Z1768⟩,(R Z2582 u52 52),Z3862⟩,⟨⟨Z683,Z6743,Z683,Z683⟩,⟨Z1950,(R Z7401 u28 28),Z1950,Z1950⟩,(R u120 Z2854 120),(R (R Z4462 u32 32) u96 96)⟩,⟨⟨Z973,(R Z6847 u28 28),Z973,Z973⟩,⟨Z2162,(R Z7643 u28 28),Z2162,Z2162⟩,Z3320,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5474 u91 91),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u63 Z1566 63),Z6988,(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2388 126),Z3675⟩,⟨⟨Z440,Z5670,Z440,Z440⟩,⟨Z1819,Z7181,Z1819,Z1819⟩,(R u116 Z2645 116),Z3885⟩,⟨⟨(R u7 Z720 7),Z6764,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1972,Z7463,Z1972,Z1972⟩,(R u120 (R u116 Z2923 116) 120),Z4614⟩,⟨⟨Z1079,Z6866,Z1079,Z1079⟩,⟨Z2209,Z7729,Z2209,Z2209⟩,Z3380,(R (R (R Z5120 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5220 u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z1141 7),Z6895,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u12 Z2251 12),Z7778,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3455⟩,⟨⟨Z298,(R Z5536 u93 93),Z298,Z298⟩,⟨Z1724,Z7059,Z1724,Z1724⟩,(R Z2477 u64 64),Z3760⟩,⟨⟨(R u12 Z553 12),Z5812,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u116 Z1858 116),Z7258,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2755,Z4206⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z6799,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u71 Z2019 71),Z7536,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3033 57),(R Z4968 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5266,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1182,Z6924,Z1182,Z1182⟩,⟨Z2276,Z7827,Z2276,Z2276⟩,Z3531⟩,⟨⟨(R u71 Z331 71),(R (R Z5603 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1754,Z7090,Z1754,Z1754⟩,Z2500,Z3823⟩,⟨⟨Z653,Z6726,Z653,Z653⟩,⟨(R u109 Z1905 109),Z7300,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u126 Z2807 126),(R (R Z4435 u32 32) u96 96)⟩,⟨⟨Z922,(R Z6829 u28 28),Z922,Z922⟩,⟨(R u120 Z2070 120),(R Z7593 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u126 Z3201 126),Z5006⟩⟩,⟨⟨⟨Z141,(R Z5447 u91 91),Z141,Z141⟩,⟨(R (R Z1363 u25 25) u28 28),Z6965,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,Z2348,Z3633⟩,⟨⟨(R u71 Z363 71),(R (R Z5634 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1788,Z7147,Z1788,Z1788⟩,(R u116 Z2598 116),Z3868⟩,⟨⟨Z696,Z6748,Z696,Z696⟩,⟨Z1954,(R Z7434 u28 28),Z1954,Z1954⟩,(R u120 (R u116 Z2905 116) 120),Z4478⟩,⟨⟨(R (R Z995 u28 28) u52 52),Z6852,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2180,Z7681,Z2180,Z2180⟩,Z3333,(R (R (R (R Z5089 u32 32) u84 84) u91 91) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5509 u32 32) u93 93) u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6997 u28 28),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,(R u126 Z2394 126),Z3691⟩,⟨⟨(R u90 Z486 90),Z5710,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1825,Z7198,Z1825,Z1825⟩,(R u116 Z2695 116),(R (R Z3923 u32 32) u96 96)⟩,⟨⟨(R u71 Z733 71),Z6772,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1976,Z7471,Z1976,Z1976⟩,(R u57 Z2935 57),(R Z4904 u84 84)⟩,⟨⟨Z1101,Z6874,Z1101,Z1101⟩,⟨Z2224,(R Z7737 u28 28),Z2224,Z2224⟩,Z3386,(R (R (R Z5125 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),(R Z5229 u93 93),(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u7 Z1148 7),Z6900,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u12 Z2255 12),Z7797,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3489⟩,⟨⟨(R u7 Z317 7),(R (R Z5587 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1734,Z7063,Z1734,Z1734⟩,Z2482,Z3776⟩,⟨⟨(R u12 Z561 12),Z6041,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1862,Z7268,Z1862,Z1862⟩,(R Z2769 u125 125),(R (R (R Z4370 u32 32) u93 93) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z6808 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,Z7557,Z2030,Z2030⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4979 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5418 u32 32) u91 91) u93 93) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1205 u56 56),Z6928,(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2290 u76 76),Z3550⟩,⟨⟨(R u7 Z335 7),(R (R Z5610 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1758,Z7106,Z1758,Z1758⟩,Z2504,Z3833⟩,⟨⟨Z657,Z6734,Z657,Z657⟩,⟨Z1924,Z7335,Z1924,Z1924⟩,(R u126 Z2815 126),(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z940,Z6834,Z940,Z940⟩,⟨Z2074,Z7602,Z2074,Z2074⟩,(R u63 Z3231 63),Z5015⟩⟩,⟨⟨⟨Z164,(R Z5458 u91 91),Z164,Z164⟩,⟨(R (R Z1469 u25 25) u61 61),Z6976,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,(R u62 Z2365 62),Z3651⟩,⟨⟨(R u71 Z367 71),(R (R Z5641 u32 32) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1799,Z7154,Z1799,Z1799⟩,Z2613,Z3876⟩,⟨⟨(R Z704 u94 94),Z6755,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1960,(R Z7447 u28 28),Z1960,Z1960⟩,(R u120 (R u116 Z2911 116) 120),Z4506⟩,⟨⟨Z1053,Z6857,Z1053,Z1053⟩,⟨(R (R Z2187 u105 105) u122 122),(R Z7693 u28 28),(R (R Z2187 u105 105) u122 122),(R (R Z2187 u105 105) u122 122)⟩,Z3351,(R (R Z5098 u84 84) u91 91)⟩⟩,⟨⟨⟨Z268,(R (R (R Z5514 u32 32) u93 93) u96 96),Z268,Z268⟩,⟨(R u1 Z1663 1),Z7017,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2423 u45 45),Z3708⟩,⟨⟨(R u12 Z497 12),Z5718,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1833,Z7206,Z1833,Z1833⟩,(R u120 (R u116 Z2703 116) 120),Z4078⟩,⟨⟨(R u71 Z742 71),(R Z6783 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1987 7),Z7494,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R u57 (R Z2948 u25 25) 57) u61 61),(R Z4914 u84 84)⟩,⟨⟨Z1112,Z6880,Z1112,Z1112⟩,⟨(R (R Z2239 u105 105) u123 123),(R Z7743 u28 28),(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,Z3427,(R Z5132 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5151 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1126 u94 94),Z6888,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2244,(R Z7753 u28 28),Z2244,Z2244⟩,Z3443⟩,⟨⟨Z290,(R Z5522 u93 93),Z290,Z290⟩,⟨(R u65 Z1689 65),(R Z7043 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2454,Z3722⟩,⟨⟨(R (R (R Z540 u73 73) u76 76) u91 91),Z5741,(R (R (R Z540 u73 73) u76 76) u91 91),(R (R (R Z540 u73 73) u76 76) u91 91)⟩,⟨Z1846,Z7229,Z1846,Z1846⟩,Z2722,(R Z4150 u84 84)⟩,⟨⟨(R u71 Z751 71),Z6788,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1996 7),Z7513,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3020 57),Z4927⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5238 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z6910,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2260 12),Z7808,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3505⟩,⟨⟨(R u71 Z322 71),(R (R Z5593 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1744,Z7077,Z1744,Z1744⟩,Z2489,Z3784⟩,⟨⟨Z602,Z6717,Z602,Z602⟩,⟨(R Z1893 u45 45),Z7275,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R u62 Z2781 62),(R (R Z4423 u32 32) u96 96)⟩,⟨⟨Z877,Z6813,Z877,Z877⟩,⟨(R Z2053 u56 56),Z7581,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3116,(R (R Z4985 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u90 (R u89 Z1316 89) 90),Z6938,(R u90 (R u89 Z1316 89) 90),(R u90 (R u89 Z1316 89) 90)⟩,(R u109 Z2323 109),Z3579⟩,⟨⟨(R u7 Z340 7),(R (R Z5618 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1763,(R Z7128 u28 28),Z1763,Z1763⟩,(R u57 Z2518 57),Z3859⟩,⟨⟨Z678,Z6740,Z678,Z678⟩,⟨Z1943,(R Z7356 u28 28),Z1943,Z1943⟩,(R u63 Z2843 63),(R (R Z4455 u32 32) u96 96)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z6843 u28 28),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z2145,Z7623,Z2145,Z2145⟩,(R u126 Z3302 126),(R (R (R Z5060 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5467 u91 91),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u62 Z1510 62),Z6985,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R u126 (R u109 Z2382 109) 126),Z3668⟩,⟨⟨(R u1 Z392 1),Z5663,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1816,Z7164,Z1816,Z1816⟩,(R Z2634 u52 52),Z3881⟩,⟨⟨(R u7 Z714 7),Z6760,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1968,Z7457,Z1968,Z1968⟩,(R u120 Z2920 120),Z4594⟩,⟨⟨(R (R Z1075 u81 81) u93 93),Z6863,(R (R Z1075 u81 81) u93 93),(R (R Z1075 u81 81) u93 93)⟩,⟨Z2198,Z7714,Z2198,Z2198⟩,Z3375,(R (R (R Z5116 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5211 u91 91),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),Z6892,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2248,Z7771,Z2248,Z2248⟩,Z3449⟩,⟨⟨Z295,(R Z5528 u93 93),Z295,Z295⟩,⟨Z1712,Z7048,Z1712,Z1712⟩,Z2469,Z3756⟩,⟨⟨(R u12 Z548 12),Z5777,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u116 Z1852 116),(R Z7250 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R Z2743 u61 61),(R Z4175 u84 84)⟩,⟨⟨Z799,Z6795,Z799,Z799⟩,⟨(R u71 Z2012 71),(R Z7526 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u63 (R u57 Z3030 57) 63),(R Z4960 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5243 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),Z6921,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2270,Z7823,Z2270,Z2270⟩,Z3524⟩,⟨⟨(R u71 Z328 71),(R (R Z5599 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1751,Z7084,Z1751,Z1751⟩,Z2497,Z3803⟩,⟨⟨(R u109 Z629 109),Z6723,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1900,Z7295,Z1900,Z1900⟩,(R u126 (R u120 Z2800 120) 126),(R (R Z4431 u32 32) u96 96)⟩,⟨⟨(R u90 Z910 90),Z6818,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u120 Z2059 120),(R Z7590 u28 28),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u62 Z3192 62),Z4995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6950,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,(R (R u109 (R Z2344 u105 105) 109) u125 125),Z3596⟩,⟨⟨(R u7 Z344 7),(R (R Z5623 u32 32) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1771,(R Z7133 u28 28),Z1771,Z1771⟩,(R Z2584 u52 52),Z3863⟩,⟨⟨Z689,Z6744,Z689,Z689⟩,⟨Z1951,(R Z7413 u28 28),Z1951,Z1951⟩,(R u120 Z2855 120),(R (R Z4463 u32 32) u96 96)⟩,⟨⟨Z976,Z6848,Z976,Z976⟩,⟨Z2173,(R Z7648 u28 28),Z2173,Z2173⟩,Z3321,(R Z5064 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5479 u91 91),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z6992 u28 28),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,(R u126 Z2390 126),Z3677⟩,⟨⟨(R u12 Z453 12),Z5673,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1820,(R Z7192 u28 28),Z1820,Z1820⟩,(R u116 Z2646 116),Z3886⟩,⟨⟨(R u7 Z722 7),Z6767,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1973,Z7465,Z1973,Z1973⟩,(R u120 Z2924 120),Z4659⟩,⟨⟨Z1082,Z6868,Z1082,Z1082⟩,⟨Z2210,(R Z7733 u28 28),Z2210,Z2210⟩,Z3382,(R (R (R Z5121 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5222 u32 32) u93 93) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1143 7),Z6896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u12 Z2252 12),Z7787,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3456⟩,⟨⟨(R u7 Z309 7),(R Z5544 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1726,Z7060,Z1726,Z1726⟩,(R Z2479 u64 64),Z3762⟩,⟨⟨(R u12 Z555 12),Z5845,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1859,Z7261,Z1859,Z1859⟩,Z2761,(R (R (R Z4318 u32 32) u91 91) u96 96)⟩,⟨⟨(R Z808 u96 96),Z6801,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u71 Z2021 71),Z7541,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3034 57),(R Z4972 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1183,Z6925,Z1183,Z1183⟩,Z2279,Z3534⟩,⟨⟨(R u71 Z332 71),(R (R Z5604 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1755,(R Z7097 u28 28),Z1755,Z1755⟩,Z2501,Z3824⟩,⟨⟨Z654,Z6731,Z654,Z654⟩,⟨(R u109 Z1911 109),Z7302,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z926,Z6830,Z926,Z926⟩,⟨Z2071,(R Z7594 u28 28),Z2071,Z2071⟩,(R u126 Z3202 126),Z5007⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z5452 u91 91),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6971,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R u62 Z2360 62),Z3644⟩,⟨⟨(R u71 Z364 71),(R (R Z5636 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1790,Z7148,Z1790,Z1790⟩,(R u116 Z2599 116),Z3873⟩,⟨⟨(R Z701 u94 94),Z6749,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1956,(R Z7444 u28 28),Z1956,Z1956⟩,(R u120 Z2908 120),Z4485⟩,⟨⟨Z1023,Z6853,Z1023,Z1023⟩,⟨(R (R Z2183 u105 105) u122 122),(R Z7688 u28 28),(R (R Z2183 u105 105) u122 122),(R (R Z2183 u105 105) u122 122)⟩,Z3337,(R (R Z5090 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z7005,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2401,Z3692⟩,⟨⟨(R (R Z488 u73 73) u76 76),Z5711,(R (R Z488 u73 73) u76 76),(R (R Z488 u73 73) u76 76)⟩,⟨Z1827,Z7199,Z1827,Z1827⟩,(R u120 (R u116 Z2697 116) 120),Z3939⟩,⟨⟨(R u71 Z736 71),Z6773,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u7 Z1981 7),Z7480,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2939 57),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩,⟨⟨Z1103,Z6875,Z1103,Z1103⟩,⟨Z2233,(R Z7740 u28 28),Z2233,Z2233⟩,Z3388,(R Z5127 u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5233 u93 93),Z35,Z35⟩,⟨(R u7 Z1149 7),Z6901,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,Z7798,Z2256,Z2256⟩,Z3491⟩,⟨⟨(R u71 Z318 71),(R (R Z5588 u32 32) u96 96),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1739,(R Z7072 u28 28),Z1739,Z1739⟩,Z2485,Z3778⟩,⟨⟨(R u12 Z564 12),Z6233,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u116 Z1863 116),Z7269,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R (R Z2770 u113 113) u125 125),(R (R (R Z4371 u32 32) u93 93) u96 96)⟩,⟨⟨(R u1 Z817 1),Z6809,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2035,Z7561,Z2035,Z2035⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4980 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6929,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,(R Z2291 u76 76),Z3572⟩,⟨⟨(R u7 Z336 7),(R (R Z5611 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1759,Z7107,Z1759,Z1759⟩,Z2505,Z3835⟩,⟨⟨Z663,Z6735,Z663,Z663⟩,⟨Z1925,Z7338,Z1925,Z1925⟩,(R u126 Z2816 126),(R (R Z4448 u32 32) u96 96)⟩,⟨⟨Z943,Z6835,Z943,Z943⟩,⟨Z2078,Z7605,Z2078,Z2078⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5016⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5460 u91 91),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1470 u25 25) u61 61),Z6977,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,(R u62 Z2367 62),Z3656⟩,⟨⟨(R u71 Z368 71),(R (R Z5643 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1805,Z7155,Z1805,Z1805⟩,Z2626,Z3877⟩,⟨⟨Z705,Z6756,Z705,Z705⟩,⟨Z1961,(R Z7448 u28 28),Z1961,Z1961⟩,(R u120 Z2912 120),Z4518⟩,⟨⟨(R (R Z1070 u81 81) u93 93),Z6858,(R (R Z1070 u81 81) u93 93),(R (R Z1070 u81 81) u93 93)⟩,⟨(R Z2188 u122 122),Z7701,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3353,(R (R Z5100 u84 84) u91 91)⟩⟩,⟨⟨⟨Z269,(R (R (R Z5515 u32 32) u93 93) u96 96),Z269,Z269⟩,⟨(R u1 Z1666 1),Z7018,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u109 Z2428 109),Z3710⟩,⟨⟨(R u12 Z499 12),Z5723,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1836,Z7208,Z1836,Z1836⟩,(R u120 (R u116 Z2704 116) 120),(R (R (R Z4138 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z745 71),Z6784,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),Z7497,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4915 u84 84)⟩,⟨⟨Z1118,Z6884,Z1118,Z1118⟩,⟨(R Z2240 u123 123),(R Z7744 u28 28),(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3434,(R Z5138 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5163 u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1127 u94 94),Z6889,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2245,(R Z7759 u28 28),Z2245,Z2245⟩,Z3445⟩,⟨⟨Z291,(R Z5523 u93 93),Z291,Z291⟩,⟨(R u65 Z1692 65),Z7044,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2459,Z3750⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z5754,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨(R u116 Z1847 116),Z7241,(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2735,(R Z4154 u84 84)⟩,⟨⟨Z758,Z6789,Z758,Z758⟩,⟨(R u7 Z1997 7),Z7515,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3021 57),Z4935⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5240 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z6917,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2261 12),Z7809,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3506⟩,⟨⟨(R u71 Z324 71),(R (R Z5594 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1746,Z7078,Z1746,Z1746⟩,Z2491,Z3786⟩,⟨⟨Z620,Z6719,Z620,Z620⟩,⟨Z1894,Z7283,Z1894,Z1894⟩,(R u62 Z2789 62),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨(R Z885 u26 26),Z6814,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z2054 u56 56),Z7584,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u116 Z3117 116),(R (R Z4986 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u90 (R u89 Z1317 89) 90),Z6939,(R u90 (R u89 Z1317 89) 90),(R u90 (R u89 Z1317 89) 90)⟩,(R u109 Z2330 109),Z3589⟩,⟨⟨(R u7 Z341 7),(R (R Z5619 u32 32) u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1764,(R Z7129 u28 28),Z1764,Z1764⟩,Z2560,Z3860⟩,⟨⟨Z679,Z6741,Z679,Z679⟩,⟨Z1945,Z7372,Z1945,Z1945⟩,(R Z2848 u56 56),(R (R Z4456 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u81 81) u91 91),(R Z6844 u28 28),(R (R Z969 u81 81) u91 91),(R (R Z969 u81 81) u91 91)⟩,⟨Z2157,Z7634,Z2157,Z2157⟩,(R u126 (R u120 Z3304 120) 126),(R Z5061 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5468 u91 91),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u62 Z1520 62),Z6986,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 (R u109 Z2384 109) 126),Z3670⟩,⟨⟨(R u1 Z398 1),Z5665,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1817,Z7166,Z1817,Z1817⟩,(R Z2635 u52 52),Z3882⟩,⟨⟨(R u7 Z716 7),Z6761,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1969,Z7458,Z1969,Z1969⟩,(R u120 (R u116 Z2921 116) 120),Z4598⟩,⟨⟨Z1076,Z6864,Z1076,Z1076⟩,⟨Z2204,Z7723,Z2204,Z2204⟩,Z3376,(R (R (R Z5117 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5212 u91 91),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),Z6893,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u12 Z2249 12),Z7772,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3452⟩,⟨⟨Z296,(R Z5530 u93 93),Z296,Z296⟩,⟨Z1720,Z7049,Z1720,Z1720⟩,Z2472,Z3757⟩,⟨⟨(R u12 Z550 12),Z5800,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1853,(R Z7252 u28 28),Z1853,Z1853⟩,(R Z2744 u61 61),(R Z4182 u84 84)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z6796 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u71 Z2016 71),(R Z7527 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4964 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5245 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),(R Z6922 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2271,Z7824,Z2271,Z2271⟩,Z3525⟩,⟨⟨(R u71 Z329 71),(R (R Z5601 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1752,Z7086,Z1752,Z1752⟩,Z2498,Z3805⟩,⟨⟨(R (R Z646 u73 73) u93 93),Z6724,(R (R Z646 u73 73) u93 93),(R (R Z646 u73 73) u93 93)⟩,⟨(R u109 Z1902 109),Z7298,(R u109 Z1902 109),(R u109 Z1902 109)⟩,(R u126 Z2803 126),(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R (R Z913 u81 81) u84 84),Z6821,(R (R Z913 u81 81) u84 84),(R (R Z913 u81 81) u84 84)⟩,⟨Z2067,(R Z7591 u28 28),Z2067,Z2067⟩,(R u62 Z3193 62),Z5002⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5444 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1358,Z6955,Z1358,Z1358⟩,(R (R u109 Z2345 109) u125 125),Z3613⟩,⟨⟨(R u71 Z361 71),(R (R Z5632 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1773,Z7141,Z1773,Z1773⟩,Z2585,Z3864⟩,⟨⟨Z691,Z6745,Z691,Z691⟩,⟨Z1952,Z7415,Z1952,Z1952⟩,Z2863,(R (R Z4464 u32 32) u96 96)⟩,⟨⟨Z982,Z6849,Z982,Z982⟩,⟨Z2175,Z7660,Z2175,Z2175⟩,Z3326,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5492 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R Z6993 u28 28),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,(R u126 Z2391 126),Z3689⟩,⟨⟨(R u90 Z483 90),Z5674,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1822,Z7193,Z1822,Z1822⟩,(R (R Z2665 u113 113) u123 123),Z3899⟩,⟨⟨(R u7 Z723 7),Z6770,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1974,Z7469,Z1974,Z1974⟩,(R u120 Z2928 120),Z4666⟩,⟨⟨Z1087,Z6869,Z1087,Z1087⟩,⟨Z2220,(R Z7734 u28 28),Z2220,Z2220⟩,Z3384,(R (R (R Z5122 u32 32) u84 84) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5223 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1145 7),Z6897,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,Z7788,Z2253,Z2253⟩,Z3458⟩,⟨⟨(R u7 Z310 7),(R Z5549 u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1729,Z7061,Z1729,Z1729⟩,(R Z2480 u64 64),Z3763⟩,⟨⟨(R u12 Z557 12),Z5957,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u116 Z1860 116),Z7265,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R (R Z2766 u113 113) u125 125),(R (R (R Z4319 u32 32) u91 91) u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z6802,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u71 Z2022 71),Z7547,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3071,(R Z4973 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5293,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1194,Z6926,Z1194,Z1194⟩,Z2280,Z3545⟩,⟨⟨(R u71 Z333 71),(R (R Z5606 u32 32) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1756,Z7100,Z1756,Z1756⟩,Z2502,Z3825⟩,⟨⟨Z655,Z6732,Z655,Z655⟩,⟨(R u109 Z1914 109),(R Z7322 u28 28),(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4443 u32 32) u96 96)⟩,⟨⟨Z932,Z6831,Z932,Z932⟩,⟨(R u120 Z2072 120),(R Z7596 u28 28),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u126 Z3207 126),Z5010⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z5454 u91 91),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),Z6973,(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u96 96)⟩,(R u62 Z2362 62),Z3645⟩,⟨⟨(R u71 Z365 71),(R (R Z5638 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1791,Z7152,Z1791,Z1791⟩,(R u116 Z2602 116),Z3874⟩,⟨⟨(R Z702 u94 94),Z6751,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1957,(R Z7445 u28 28),Z1957,Z1957⟩,(R u120 (R u116 Z2909 116) 120),Z4486⟩,⟨⟨Z1032,Z6855,Z1032,Z1032⟩,⟨(R (R Z2185 u105 105) u122 122),(R Z7689 u28 28),(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,Z3339,(R (R Z5092 u84 84) u91 91)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5511 u32 32) u93 93) u96 96),Z247,Z247⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z7009,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,(R u63 Z2407 63),Z3696⟩,⟨⟨Z493,Z5712,Z493,Z493⟩,⟨Z1829,Z7203,Z1829,Z1829⟩,(R u120 (R u116 Z2698 116) 120),Z3947⟩,⟨⟨(R u71 Z739 71),Z6774,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u7 Z1984 7),Z7483,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2940 57),(R Z4910 u84 84)⟩,⟨⟨Z1106,Z6877,Z1106,Z1106⟩,⟨(R (R Z2236 u105 105) u123 123),(R Z7741 u28 28),(R (R Z2236 u105 105) u123 123),(R (R Z2236 u105 105) u123 123)⟩,Z3390,(R Z5128 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5235 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1158 71),Z6903,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u12 Z2257 12),Z7799,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3500⟩,⟨⟨(R u71 Z319 71),(R (R Z5589 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1740,Z7073,Z1740,Z1740⟩,Z2486,Z3780⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6325,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u116 Z1864 116),Z7272,(R u116 Z1864 116),(R u116 Z1864 116)⟩,Z2772,(R (R (R Z4372 u32 32) u93 93) u96 96)⟩,⟨⟨(R u1 Z823 1),Z6810,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2041,Z7563,Z2041,Z2041⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4981 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),Z6931,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2292 u76 76),Z3574⟩,⟨⟨(R u7 Z337 7),(R (R Z5612 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1760,Z7109,Z1760,Z1760⟩,Z2506,Z3837⟩,⟨⟨Z675,Z6737,Z675,Z675⟩,⟨Z1928,Z7339,Z1928,Z1928⟩,(R u126 Z2818 126),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨(R (R (R Z964 u81 81) u84 84) u91 91),(R Z6839 u28 28),(R (R (R Z964 u81 81) u84 84) u91 91),(R (R (R Z964 u81 81) u84 84) u91 91)⟩,⟨(R u57 Z2086 57),Z7607,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),Z5019⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5462 u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1472 u25 25) u61 61),Z6978,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,(R u62 Z2368 62),Z3661⟩,⟨⟨(R u71 Z369 71),(R (R Z5645 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1813,Z7157,Z1813,Z1813⟩,Z2629,Z3878⟩,⟨⟨(R u7 Z707 7),Z6757,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1963,(R Z7449 u28 28),Z1963,Z1963⟩,(R u120 Z2913 120),Z4554⟩,⟨⟨(R Z1072 u81 81),Z6859,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2189,Z7705,Z2189,Z2189⟩,Z3359,(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5516 u32 32) u93 93) u96 96),Z270,Z270⟩,⟨(R u1 Z1672 1),Z7023,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u109 Z2438 109),Z3712⟩,⟨⟨(R u12 Z500 12),Z5732,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R Z1839 u52 52),(R Z7217 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R u120 (R u116 Z2709 116) 120),(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨(R u71 Z746 71),Z6785,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),Z7503,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4916 u84 84)⟩,⟨⟨Z1121,Z6885,Z1121,Z1121⟩,⟨(R (R Z2241 u105 105) u123 123),(R Z7747 u28 28),(R (R Z2241 u105 105) u123 123),(R (R Z2241 u105 105) u123 123)⟩,Z3437,(R Z5141 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21013 ok21013)
