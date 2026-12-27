import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s30162 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 94568469331996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827026571307) (lf 123157785346106) (lf 58827026571307) (lf 58827026571307)) (node (lf 16577667223) (lf 8560262142076933308496) (lf 16577667223) (lf 16577667223)) (lf 892989)) (node (node (lf 11879587985) (lf 6862963506918730334248) (lf 11879587985) (lf 11879587985)) (node (lf 12550856883) (lf 1035940072535146572) (lf 12550856883) (lf 12550856883)) (lf 15101321375) (lf 3375445)) (node (node (lf 119307817394325) (lf 8412553061706957799468) (lf 119307817394325) (lf 119307817394325)) (node (lf 105015575691422) (lf 7674566185375712411656) (lf 105015575691422) (lf 105015575691422)) (lf 9076870068535266394310) (lf 3539325)) (node (node (lf 123705863954589) (lf 8265096207105371308084) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362968260804) (lf 7305766419586253045782) (lf 114362968260804) (lf 114362968260804)) (lf 62129856897071) (lf 8043483061248158040088))) (node (node (node (lf 79790579942186610048679940) (lf 7527091322972686172188) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 128656551526476) (lf 1417261) (lf 1417261)) (lf 8120901717) (lf 3178761)) (node (node (lf 1220629) (lf 819747499211669544) (lf 1220629) (lf 1220629)) (node (lf 3691307031) (lf 1053958869091172436) (lf 3691307031) (lf 3691307031)) (lf 15101321425) (lf 3375457)) (node (node (lf 120409073885339) (lf 8633995055385167888428) (lf 120409073885339) (lf 120409073885339)) (node (lf 15503843527) (lf 7969876220142187741192) (lf 15503843527) (lf 15503843527)) (lf 7047274537) (lf 810733703893778460)) (node (node (lf 11476983971) (lf 1026919679140855860) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 8560145022098342395936) (lf 14966972615) (lf 14966972615)) (lf 13577312605488510992464) (lf 7822239225953552613400))) (node (node (node (lf 112711552966797) (lf 128653330300956) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (lf 52232909905995) (lf 3326241)) (node (node (lf 117110136348821) (lf 8265096200508301541416) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120606745) (lf 8855473106447699329120) (lf 8120606745) (lf 8120606745)) (lf 15369789603) (lf 3359083)) (node (node (lf 85837127663780156267462668) (lf 1008900882584829996) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5973254153) (lf 8560081960708442816524) (lf 5973254153) (lf 5973254153)) (lf 131957033582760) (lf 1080962875676033076)) (node (node (lf 125355869667490) (lf 128655075131446) (lf 125355869667490) (lf 125355869667490)) (node (lf 1080987069898670284) (lf 7674737340853250474026) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 974931) (lf 10201530392))) (node (node (node (lf 1433759) (lf 8265123215508996046876) (lf 1433759) (lf 1433759)) (node (lf 132503030833321) (lf 8265096220299510841420) (lf 132503030833321) (lf 132503030833321)) (lf 6241869901) (lf 3473723)) (node (node (lf 2214797335) (lf 8043591158634331406380) (lf 2214797335) (lf 2214797335)) (node (lf 855786745484361882) (lf 972881980969123902) (lf 855786745484361882) (lf 855786745484361882)) (lf 61029942616135) (lf 3506547)) (node (node (lf 10805829783) (lf 837768494790950964) (lf 10805829783) (lf 10805829783)) (node (lf 129207314784459) (lf 8781532965983954173972) (lf 129207314784459) (lf 129207314784459)) (lf 130857655943338) (lf 16107233392)) (node (node (lf 8486322021408760414342) (lf 8265123229802647207990) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 48933972254741) (lf 8781587032269226901566) (lf 48933972254741) (lf 48933972254741)) (lf 958517) (lf 8855446045267516456984)))) (node (node (node (node (lf 10872832134) (lf 6715425576528734748700) (lf 10872832134) (lf 10872832134)) (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966907031) (lf 8781695136252470034526) (lf 14966907031) (lf 14966907031)) (lf 210014640652382)) (node (node (lf 1543675923) (lf 8264916056523206393896) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 8265123246295321624660) (lf 12550824083) (lf 12550824083)) (lf 1843297) (lf 3490133)) (node (node (lf 972865490711134356) (lf 116559775957036) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1613893) (lf 8560036922513145774088) (lf 1613893) (lf 1613893)) (lf 9076870068535266164902) (lf 3441023)) (node (node (lf 123705863905425) (lf 954862085102796852) (lf 123705863905425) (lf 123705863905425)) (node (lf 114362968211596) (lf 8781505945485701529622) (lf 114362968211596) (lf 114362968211596)) (lf 132507192090855) (lf 702645112806801432))) (node (node (node (lf 92368641532038) (lf 8412535038512355262492) (lf 92368641532038) (lf 92368641532038)) (node (lf 11068532865974057410572) (lf 123159530176596) (lf 11068532865974057410572) (lf 11068532865974057410572)) (lf 6510288921) (lf 3260687)) (node (node (lf 46732801155093) (lf 112161460944936) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 1008926171352268890) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123709622460577) (lf 3490145)) (node (node (lf 837756402579759250) (lf 8265096202707324796972) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 7047012421) (lf 8560181037701221892104) (lf 7047012421) (lf 7047012421)) (lf 8121032805) (lf 11275395112)) (node (node (lf 15235113123) (lf 1053941276905127988) (lf 15235113123) (lf 15235113123)) (node (lf 1712209) (lf 8560262115688654241824) (lf 1712209) (lf 1712209)) (lf 132507192074449) (lf 819738703118647320))) (node (node (node (lf 112161730035853) (lf 8265060165114212745244) (lf 112161730035853) (lf 112161730035853)) (node (lf 12819226791) (lf 15033368672) (lf 12819226791) (lf 12819226791)) (lf 12765570287955624935450) (lf 3260715)) (node (node (lf 954862087519248530) (lf 8855446054063609479208) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638576115755) (lf 8855473108646722584676) (lf 34638576115755) (lf 34638576115755)) (lf 1053968771944571042) (lf 3506539)) (node (node (lf 86322065875085) (lf 8855473077860397006892) (lf 86322065875085) (lf 86322065875085)) (node (lf 7047094281) (lf 7969669061156398088212) (lf 7047094281) (lf 7047094281)) (lf 61030211084363) (lf 12214255627)) (node (node (lf 1368103) (lf 8043699250522946633782) (lf 1368103) (lf 1368103)) (node (lf 1080987069898653840) (lf 7674701315354766327856) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 679987) (lf 918817894920978456))) (node (node (node (lf 2214731789) (lf 8486511165991677591580) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328744) (lf 8855392030659290234956) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 6510321693) (lf 3277119)) (node (node (lf 2214797333) (lf 8855247897879028072492) (lf 2214797333) (lf 2214797333)) (node (lf 4094074925) (lf 7969660047360073564168) (lf 4094074925) (lf 4094074925)) (lf 108203214782563847118798918) (lf 3424633)) (node (node (lf 12819095707) (lf 123157382692916) (lf 12819095707) (lf 12819095707)) (node (lf 1053962173398221003) (lf 7010483406417541988374) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 7315742797) (lf 1080976068271767559)) (node (node (lf 2751782921) (lf 8855419040162426601526) (lf 2751782921) (lf 2751782921)) (node (lf 102762974726248130400518164) (lf 7969885260326791331908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8121147447) (lf 1035911485232824344)))) (node (node (node (node (lf 188423) (lf 7822230220953321111580) (lf 188423) (lf 188423)) (node (lf 102816082649251) (lf 8855464078357723643962) (lf 102816082649251) (lf 102816082649251)) (lf 1108007568621060246) (lf 1974497)) (node (node (lf 12013707411) (lf 6862999535715749363752) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 8486511196778003169364) (lf 3557187605) (lf 3557187605)) (lf 53332690018337) (lf 3440987)) (node (node (lf 1269787) (lf 126455380754476) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 7231979435594699227144) (lf 55531042086981) (lf 55531042086981)) (lf 66527500755045) (lf 702645113813434392)) (node (node (lf 1008894837821472912) (lf 8634058110177997701172) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 7449862223) (lf 7674737329858134196246) (lf 7449862223) (lf 7449862223)) (lf 132507192058031) (lf 94568200896536))) (node (node (node (lf 352267) (lf 8043618171436002656284) (lf 352267) (lf 352267)) (node (lf 96768634470540) (lf 131955623329876) (lf 96768634470540) (lf 96768634470540)) (lf 14564368537) (lf 3227925)) (node (node (lf 99516071190675) (lf 125355600674856) (lf 99516071190675) (lf 99516071190675)) (node (lf 3691421737) (lf 8855473103149164445786) (lf 3691421737) (lf 3691421737)) (lf 1859683) (lf 3424613)) (node (node (lf 1286173) (lf 954857687056285740) (lf 1286173) (lf 1286173)) (node (lf 5436399625) (lf 8560289124092278980616) (lf 5436399625) (lf 5436399625)) (lf 7584161833) (lf 94567060668460)) (node (node (lf 12148121763) (lf 8633913996089433210934) (lf 12148121763) (lf 12148121763)) (node (lf 62128917192781) (lf 7231979452087373643814) (lf 62128917192781) (lf 62128917192781)) (lf 16175145169) (lf 112160387203096))) (node (node (node (lf 81605370723245044590002182) (lf 918820093944234012) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 15301804132) (lf 1450033) (lf 1450033)) (lf 122610245001371) (lf 3178801)) (node (node (lf 10268893331) (lf 1026913082071089192) (lf 10268893331) (lf 10268893331)) (node (lf 11584825526706189451290) (lf 1080989262948466788) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13134604255219359170628) (lf 3441009)) (node (node (lf 87971467575436) (lf 1080958476622889004) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663051) (lf 7674566191972782178324) (lf 1663051) (lf 1663051)) (lf 13355938164705535279146) (lf 13690830855)) (node (node (lf 88859811120685952419553286) (lf 8855355989767643299894) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1745107) (lf 8560262124484747264048) (lf 1745107) (lf 1745107)) (lf 2023603) (lf 8486457120597125791768))) (node (node (node (lf 82209907429036952849055752) (lf 8855464061865049227292) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1466419) (lf 8855419052257054507084) (lf 1466419) (lf 1466419)) (lf 1826911) (lf 3211591)) (node (node (lf 5972959257) (lf 7527091331768779194412) (lf 5972959257) (lf 5972959257)) (node (lf 4228341815) (lf 7010438362724686807048) (lf 4228341815) (lf 4228341815)) (lf 128108608643271) (lf 3187075)) (node (node (lf 14966841503) (lf 131953475846196) (lf 14966841503) (lf 14966841503)) (node (lf 51132458688525) (lf 7969714098252183502870) (lf 51132458688525) (lf 51132458688525)) (lf 7584194605) (lf 116557293224020)) (node (node (lf 7046766601) (lf 1008906380142968886) (lf 7046766601) (lf 7046766601)) (node (lf 118761551708356) (lf 8560226106682844512324) (lf 118761551708356) (lf 118761551708356)) (lf 2023655) (lf 6862945485923151052828)))) (node (node (node (node (lf 1237127) (lf 8633886960198017777692) (lf 1237127) (lf 1237127)) (node (lf 1053937981860438178) (lf 119860458373196) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1777753) (lf 3449251)) (node (node (lf 14161207443) (lf 810740299956912168) (lf 14161207443) (lf 14161207443)) (node (lf 12148162708) (lf 8855464092651374805076) (lf 12148162708) (lf 12148162708)) (lf 12986944728738600517664) (lf 3277151)) (node (node (lf 102815008792731) (lf 7822338316140471222316) (lf 102815008792731) (lf 102815008792731)) (node (lf 15302557893) (lf 8560145008904202862600) (lf 15302557893) (lf 15302557893)) (lf 7584161895) (lf 10201653272)) (node (node (lf 1368227) (lf 8634085131775761973300) (lf 1368227) (lf 1368227)) (node (lf 16040730831) (lf 8560145018799807512602) (lf 16040730831) (lf 16040730831)) (lf 1080995317913600174) (lf 8264952076524132401176))) (node (node (node (lf 80999653353768227677749252) (lf 119857237147676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 3391773)) (node (node (lf 117110136283283) (lf 11275272232) (lf 117110136283283) (lf 117110136283283)) (node (lf 8120623145) (lf 1080983765390327898) (lf 8120623145) (lf 8120623145)) (lf 7181459523) (lf 3359079)) (node (node (lf 33537051025429) (lf 981879284820557868) (lf 33537051025429) (lf 33537051025429)) (node (lf 5973352517) (lf 8781316788803793485836) (lf 5973352517) (lf 5973352517)) (lf 132506789404841) (lf 954862086109429812)) (node (node (lf 15369347241) (lf 119858981978166) (lf 15369347241) (lf 15369347241)) (node (lf 123709085573325) (lf 8560226090190170095654) (lf 123709085573325) (lf 123709085573325)) (lf 974965) (lf 125354526933016))) (node (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 131957099724906) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 122060489179290) (lf 3473717)) (node (node (lf 12282224791) (lf 6715425585324827770924) (lf 12282224791) (lf 12282224791)) (node (lf 104466155454634) (lf 720652914045222924) (lf 104466155454634) (lf 104466155454634)) (lf 15369789637) (lf 3359091)) (node (node (lf 6375612447) (lf 8633895980591412068404) (lf 6375612447) (lf 6375612447)) (node (lf 58829979639883) (lf 7674611227969055965204) (lf 58829979639883) (lf 58829979639883)) (lf 131407411765419) (lf 15033491552)) (node (node (lf 127005875298467) (lf 8412670160794827784246) (lf 127005875298467) (lf 127005875298467)) (node (lf 1728659) (lf 7969885257028256448574) (lf 1728659) (lf 1728659)) (lf 135255098540210) (lf 8855419023669752184856))) (node (node (node (lf 14026940557) (lf 1053928082765594652) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 1008918474770874444) (lf 12282405043) (lf 12282405043)) (lf 15101321435) (lf 3375437)) (node (node (lf 88520954929289) (lf 8633895976193365557292) (lf 88520954929289) (lf 88520954929289)) (node (lf 860289795624386718) (lf 7969669054559328321544) (lf 860289795624386718) (lf 860289795624386718)) (lf 135805324288199) (lf 3416479)) (node (node (lf 53328528777233) (lf 8265060178308352278580) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 8560036930209727168534) (lf 114912724082885) (lf 114912724082885)) (lf 1957999) (lf 128651921129578)) (node (node (lf 11879653513) (lf 8855491097756464660534) (lf 11879653513) (lf 11879653513)) (node (lf 118761551593620) (lf 8560226107782356140102) (lf 118761551593620) (lf 118761551593620)) (lf 8121032793) (lf 8633832917002489233436))))) (node (node (node (node (node (lf 1204359) (lf 8412490002516081475612) (lf 1204359) (lf 1204359)) (node (lf 58827831877675) (lf 125356808634426) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967005335) (lf 8781623070961850581072) (lf 14967005335) (lf 14967005335)) (lf 761917)) (node (node (lf 14027071633) (lf 94569274638376) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 8855491109851092566092) (lf 12282388643) (lf 12282388643)) (lf 14967070927) (lf 3391829)) (node (node (lf 119307280490633) (lf 8855274919476792344620) (lf 119307280490633) (lf 119307280490633)) (node (lf 860289795624386718) (lf 7969714090555602108424) (lf 860289795624386718) (lf 860289795624386718)) (lf 9076870068535266394278) (lf 3359103)) (node (node (lf 88521223381137) (lf 8412670159695316156468) (lf 88521223381137) (lf 88521223381137)) (node (lf 936861435992506508) (lf 7674701301061115166742) (lf 936861435992506508) (lf 936861435992506508)) (lf 7449960551) (lf 8412417942723020161048))) (node (node (node (lf 92919001391241) (lf 7822239228152575868956) (lf 92919001391241) (lf 92919001391241)) (node (lf 33538393350187) (lf 131955086458956) (lf 33538393350187) (lf 33538393350187)) (lf 5973385241) (lf 3260681)) (node (node (lf 46732801122323) (lf 102265856147496) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 1080980466855444564) (lf 105015642742935) (lf 105015642742935)) (lf 123710025113761) (lf 3408225)) (node (node (lf 120407194820755) (lf 8855355984270085161004) (lf 120407194820755) (lf 120407194820755)) (node (lf 126457663250566) (lf 8560172030501967134728) (lf 126457663250566) (lf 126457663250566)) (lf 66528037642341) (lf 10470088732)) (node (node (lf 12013854883) (lf 8634112153373526245428) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 7674728328156437577760) (lf 16040714439) (lf 16040714439)) (lf 13577312605488510992432) (lf 8264961083723387158552))) (node (node (node (lf 94568470151309) (lf 131951865233436) (lf 94568470151309) (lf 94568470151309)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (lf 50033349713947) (lf 3162407)) (node (node (lf 810733705035423890) (lf 8634058103580927934504) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 8120508441) (lf 1035951067651424352) (lf 8120508441) (lf 8120508441)) (lf 15772475619) (lf 3391851)) (node (node (lf 85837127663781805736230924) (lf 8634103141776224976940) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7046995977) (lf 8560145011103226118156) (lf 7046995977) (lf 7046995977)) (lf 131957033566376) (lf 98965107179572)) (node (node (lf 125356406538402) (lf 131953610063926) (lf 125356406538402) (lf 125356406538402)) (node (lf 1008921229322190992) (lf 7969930282029413957674) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 974899) (lf 8043699234030272217112))) (node (node (node (lf 1695903) (lf 8634058096983858167836) (lf 1695903) (lf 1695903)) (node (lf 132503030833297) (lf 8412670172889455689804) (lf 132503030833297) (lf 132503030833297)) (lf 6241869853) (lf 3522875)) (node (node (lf 1677910025) (lf 8264952087519248678956) (lf 1677910025) (lf 1677910025)) (node (lf 4094124085) (lf 5534653800828964536328) (lf 4094124085) (lf 4094124085)) (lf 61029942616103) (lf 3252619)) (node (node (lf 12819112095) (lf 112162266251316) (lf 12819112095) (lf 12819112095)) (node (lf 129207314800843) (lf 7969930269934786052116) (lf 129207314800843) (lf 129207314800843)) (lf 129207784521898) (lf 983047)) (node (node (lf 8486322024707295297670) (lf 8412697182392592056374) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400632900) (lf 8781623061066245931070) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2023543) (lf 1008889887468552216)))) (node (node (node (node (lf 1409359877) (lf 6862999529118679597084) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 12483231802) (lf 102815948431523) (lf 102815948431523)) (lf 16577519767) (lf 210014640652350)) (node (node (lf 1812111379) (lf 8486276985408123666472) (lf 1812111379) (lf 1812111379)) (node (lf 6863008549520194945170) (lf 8412697198885266473044) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 53332690051161) (lf 3539285)) (node (node (lf 972861642219094152) (lf 119858310889516) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5704884293) (lf 7674611221371986198536) (lf 5704884293) (lf 5704884293)) (lf 9076870067985174806694) (lf 3473791)) (node (node (lf 725166411895472272) (lf 8265123228703135580212) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 6376005711) (lf 7305793441184017317910) (lf 6376005711) (lf 6376005711)) (lf 132507192090831) (lf 92369177608216))) (node (node (node (lf 92369178402950) (lf 8633895967397272535068) (lf 92369178402950) (lf 92369178402950)) (node (lf 11879686315) (lf 125358553464916) (lf 11879686315) (lf 11879686315)) (lf 66526963769369) (lf 3293455)) (node (node (lf 46732801187861) (lf 116559507521576) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986125593821334) (lf 8855464095949909688410) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 15101272225) (lf 3514795)) (node (node (lf 981871590655615122) (lf 8412670155297269645356) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4765294601) (lf 7969930263337716285448) (lf 4765294601) (lf 4765294601)) (lf 66527500738601) (lf 92368037412904)) (node (node (lf 11611218083) (lf 102266795671606) (lf 11611218083) (lf 11611218083)) (node (lf 7583965263) (lf 7674611237864660615206) (lf 7583965263) (lf 7583965263)) (lf 16175194321) (lf 102264782405656))) (node (node (node (lf 253969) (lf 8412634117704157593628) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (lf 12765561280206010400794) (lf 3391789)) (node (node (lf 954862087519273109) (lf 1008898683561574440) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 34638576115739) (lf 1035953266674679908) (lf 34638576115739) (lf 34638576115739)) (lf 1876069) (lf 3285391)) (node (node (lf 88521223348365) (lf 1035922480349102124) (lf 88521223348365) (lf 88521223348365)) (node (lf 7047159817) (lf 7969687075554907602964) (lf 7047159817) (lf 7047159817)) (lf 61030076801099) (lf 100064618807350)) (node (node (lf 56627600613411) (lf 8265060179407863906358) (lf 56627600613411) (lf 56627600613411)) (node (lf 1728595) (lf 8560145030894435418160) (lf 1728595) (lf 1728595)) (lf 13651122103079349665842) (lf 8043735262827291246616))) (node (node (node (lf 3288473613) (lf 8634085118581622439964) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 954875279242330188) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 6241820749) (lf 3309887)) (node (node (lf 1677893641) (lf 810742498980167724) (lf 1677893641) (lf 1677893641)) (node (lf 4094074909) (lf 5903633718300100444168) (lf 4094074909) (lf 4094074909)) (lf 108203214782563847118798886) (lf 3449251)) (node (node (lf 14966579355) (lf 125356405981236) (lf 14966579355) (lf 14966579355)) (node (lf 128657491853515) (lf 7231844335302459260950) (lf 128657491853515) (lf 128657491853515)) (lf 7315742765) (lf 1008922873824018516)) (node (node (lf 7046766631) (lf 8486511180285328752694) (lf 7046766631) (lf 7046766631)) (node (lf 119311307530437) (lf 8560181070686570725444) (lf 119311307530437) (lf 119311307530437)) (lf 974951) (lf 1053925883742339096)))) (node (node (node (node (lf 319495) (lf 8043591149838238384156) (lf 319495) (lf 319495)) (node (lf 129205167055019) (lf 8855491099955487916090) (lf 129205167055019) (lf 129205167055019)) (lf 1108004269683425430) (lf 1966304)) (node (node (lf 14161191059) (lf 98967321215016) (lf 14161191059) (lf 14161191059)) (node (lf 4094074901) (lf 8855446078252865290324) (lf 4094074901) (lf 4094074901)) (lf 53332689952801) (lf 3473755)) (node (node (lf 50031738724379) (lf 128654404042796) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377247941) (lf 7305766411889671651336) (lf 125908377247941) (lf 125908377247941)) (lf 7047274597) (lf 810731504870522904)) (node (node (lf 1008894837687255184) (lf 981883682867068980) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 14027448523) (lf 8560262110191096102934) (lf 14027448523) (lf 14027448523)) (lf 131407411994799) (lf 7822194189957278826520))) (node (node (node (lf 614411) (lf 837755300651417628) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 14228062292) (lf 4228259887) (lf 4228259887)) (lf 15101272217) (lf 3277079)) (node (node (lf 117108257235091) (lf 126455112319016) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421721) (lf 1035947769116541018) (lf 3691421721) (lf 3691421721)) (lf 6913040483) (lf 3457381)) (node (node (lf 18143888236565) (lf 8412697176895033917484) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047159879) (lf 8781695088973470040072) (lf 7047159879) (lf 7047159879)) (lf 8121032745) (lf 12080021511)) (node (node (lf 15369347235) (lf 837769594302578742) (lf 15369347235) (lf 15369347235)) (node (lf 7584096337) (lf 7305766428382346068006) (lf 7584096337) (lf 7584096337)) (lf 16175145137) (lf 116558433779736))) (node (node (node (lf 1187975) (lf 8043735265026314502172) (lf 1187975) (lf 1187975)) (node (lf 62125695688749) (lf 128658296356966) (lf 62125695688749) (lf 62125695688749)) (lf 120410684874907) (lf 3375413)) (node (node (lf 100615985504407) (lf 1035920281325846568) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015911276715) (lf 1053968764695822438) (lf 105015911276715) (lf 105015911276715)) (lf 13134604257418382426180) (lf 3457393)) (node (node (lf 86321998758028) (lf 6863008549512073887796) (lf 86321998758028) (lf 86321998758028)) (node (lf 58829174317131) (lf 7969714097152671875092) (lf 58829174317131) (lf 58829174317131)) (lf 13355929156955920744490) (lf 13691314252)) (node (node (lf 100616656707747) (lf 918834387595395126) (lf 100616656707747) (lf 100616656707747)) (node (lf 14698586323) (lf 7305793463174249873470) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 8634031073187070640152))) (node (node (node (lf 9731940489) (lf 1026906485001322524) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 981896877006602316) (lf 3691421747) (lf 3691421747)) (lf 6510338139) (lf 3457353)) (node (node (lf 5972893705) (lf 7822239236948668891180) (lf 5972893705) (lf 5972893705)) (node (lf 11732412989545260630046) (lf 7231799291609604079624) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 128108608643239) (lf 3219847)) (node (node (lf 1318945) (lf 12080578612) (lf 1318945) (lf 1318945)) (node (lf 100344827939109294114947140) (lf 6494001593950499291158) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7315693645) (lf 123153356161031)) (node (node (lf 11879653543) (lf 8634103147273783115830) (lf 11879653543) (lf 11879653543)) (node (lf 118761551708308) (lf 8191327254005001420868) (lf 118761551708308) (lf 118761551708308)) (lf 16577781943) (lf 92369446043676)))) (node (node (node (node (lf 1368199) (lf 810733702887145500) (lf 1368199) (lf 1368199)) (node (lf 1053944579064430763) (lf 123158993305676) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6510288981) (lf 3482023)) (node (node (lf 12013756563) (lf 100066832859176) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 1026937271326900308) (lf 1499191) (lf 1499191)) (lf 12986944728738600452128) (lf 3293535)) (node (node (lf 120407194837147) (lf 8043699245025388494892) (lf 120407194837147) (lf 120407194837147)) (node (lf 125358554316997) (lf 8781505937789120135176) (lf 125358554316997) (lf 125358554316997)) (lf 62129454243881) (lf 10200743947)) (node (node (lf 1400995) (lf 1008905280631341108) (lf 1400995) (lf 1400995)) (node (lf 13893198023) (lf 8560081971703559094304) (lf 13893198023) (lf 13893198023)) (lf 1080995317645164718) (lf 810731503863889944))) (node (node (node (lf 95118293082253) (lf 123155772080156) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (lf 52233044189267) (lf 3490077)) (node (node (lf 99516339658901) (lf 8265060171711282511912) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120623129) (lf 8855464099248444571744) (lf 8120623129) (lf 8120623129)) (lf 7181459491) (lf 3408231)) (node (node (lf 18143888187405) (lf 8412724198492798189612) (lf 18143888187405) (lf 18143888187405)) (node (lf 7047094341) (lf 7969687071156861091852) (lf 7047094341) (lf 7047094341)) (lf 132506789388457) (lf 1008905281637974068)) (node (node (lf 15369412777) (lf 123157516910646) (lf 15369412777) (lf 15369412777)) (node (lf 132505178595533) (lf 8560289140584953397286) (lf 132505178595533) (lf 132505178595533)) (lf 958563) (lf 126454038577176))) (node (node (node (lf 1302663) (lf 8634031075386093895708) (lf 1302663) (lf 1302663)) (node (lf 132503030849709) (lf 15704457322) (lf 132503030849709) (lf 132503030849709)) (lf 120410617757850) (lf 3522869)) (node (node (lf 6715326495144419672198) (lf 6862999537914772619308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 104466155454618) (lf 936845487368699952) (lf 104466155454618) (lf 104466155454618)) (lf 15638241477) (lf 3391859)) (node (node (lf 6375596059) (lf 102266661453876) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 8560081965106489327636) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955) (lf 15301927012)) (node (node (lf 127005875364007) (lf 8634031089679745056822) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698569875) (lf 8560181067388035842110) (lf 14698569875) (lf 14698569875)) (lf 991349) (lf 8412724187497681911832))) (node (node (node (lf 10805715081) (lf 1080949680529866780) (lf 10805715081) (lf 10805715081)) (node (lf 12550840499) (lf 8634103159368411021388) (lf 12550840499) (lf 12550840499)) (lf 123710025195727) (lf 3391821)) (node (node (lf 119307817394327) (lf 8855256905078282829868) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015844192430) (lf 7010483398720960593928) (lf 105015844192430) (lf 105015844192430)) (lf 128108608413863) (lf 3441021)) (node (node (lf 10625473221738958618640) (lf 8412634130898297126964) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 114912724082829) (lf 7674611229068567592982) (lf 114912724082829) (lf 114912724082829)) (lf 62129856929895) (lf 6715317487938654404632)) (node (node (lf 15637749897) (lf 1053942376416755766) (lf 15637749897) (lf 15637749897)) (node (lf 14564352199) (lf 8560262136579375169606) (lf 14564352199) (lf 14564352199)) (lf 13872496543863466164312) (lf 756690507358601244))))) (node (node (node (node (node (lf 1335431) (lf 8855211860285916020764) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 126456320278586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14161600663) (lf 8560289163674697580624) (lf 14161600663) (lf 14161600663)) (lf 1711431637323710524)) (node (node (lf 14027202705) (lf 7527046293573482151976) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 1053954471044661324) (lf 12282388627) (lf 12282388627)) (lf 14967070879) (lf 3424597)) (node (node (lf 720660063086346376) (lf 837764096744439852) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 5033746499) (lf 6494001586253917896712) (lf 5033746499) (lf 5033746499)) (lf 8781695141208057757862) (lf 3383707)) (node (node (lf 123705863938201) (lf 8634031088580233429044) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260748) (lf 7969849206241004863510) (lf 114362968260748) (lf 114362968260748)) (lf 7449960527) (lf 8633778871607937433624))) (node (node (node (lf 756688309946753158) (lf 8043600157037493141532) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 11068532865974057410602) (lf 13691191372) (lf 11068532865974057410602) (lf 11068532865974057410602)) (lf 66526426865689) (lf 3244301)) (node (node (lf 29139004497941) (lf 8043618178033072422952) (lf 29139004497941) (lf 29139004497941)) (node (lf 855784546461073558) (lf 8634085152666482901082) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101321377) (lf 3440993)) (node (node (lf 120409073901723) (lf 918828890037256236) (lf 120409073901723) (lf 120409073901723)) (node (lf 5436399685) (lf 7674737322161552801800) (lf 5436399685) (lf 5436399685)) (lf 7584161893) (lf 954848891969896476)) (node (node (lf 15235080355) (lf 1035926878395613236) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 7969876233336327274528) (lf 16040845519) (lf 16040845519)) (lf 13577312604388730732592) (lf 8412535036313332006936))) (node (node (node (lf 112160656195725) (lf 10469965852) (lf 112160656195725) (lf 112160656195725)) (node (lf 12819226795) (lf 128657893703776) (lf 12819226795) (lf 12819226795)) (lf 12765570287955625001034) (lf 3227943)) (node (node (lf 954848893111279762) (lf 8855419032465845207080) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1531963) (lf 1053965466160939104) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 3441003)) (node (node (lf 88521223397525) (lf 8855464070661142249516) (lf 88521223397525) (lf 88521223397525)) (node (lf 7047159889) (lf 8560226075896518934540) (lf 7047159889) (lf 7047159889)) (lf 1925227) (lf 12214255623)) (node (node (lf 125356406571170) (lf 12214796342) (lf 125356406571170) (lf 125356406571170)) (node (lf 1080978823360118928) (lf 8560226092389193351210) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 811091) (lf 8265060162915189489688))) (node (node (node (lf 1695919) (lf 8855419025868775440412) (lf 1695919) (lf 1695919)) (node (lf 132503030800529) (lf 8486457149184428113996) (lf 132503030800529) (lf 132503030800529)) (lf 6510321749) (lf 3162431)) (node (node (lf 5972893719) (lf 8412526040109193527340) (lf 5972893719) (lf 5972893719)) (node (lf 4094124077) (lf 5534689829625983565832) (lf 4094124077) (lf 4094124077)) (lf 57731273252903) (lf 3375481)) (node (node (lf 14966595743) (lf 116560312827956) (lf 14966595743) (lf 14966595743)) (node (lf 119860593524939) (lf 8191291198819703324692) (lf 119860593524939) (lf 119860593524939)) (lf 7584194667) (lf 1106040)) (node (node (lf 1384489) (lf 8486484158687564480566) (lf 1384489) (lf 1384489)) (node (lf 102762974726248130400632852) (lf 8781695118660283990078) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 991351) (lf 8855464059666025971736)))) (node (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (node (lf 129204227498147) (lf 8043735281518988918842) (lf 129204227498147) (lf 129204227498147)) (lf 1108007568621060294) (lf 210014640521278)) (node (node (lf 10134659219) (lf 8855211866882985787432) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 981901275053113428) (lf 1482805) (lf 1482805)) (lf 53332690051153) (lf 3359067)) (node (node (lf 972865490711134344) (lf 123156845821996) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 6778626117) (lf 7010555456314998652936) (lf 6778626117) (lf 6778626117)) (lf 1908841) (lf 3506559)) (node (node (lf 1008894837821505688) (lf 8412697181293080428596) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7449747535) (lf 7674728322658879438870) (lf 7449747535) (lf 7449747535)) (lf 132507192090799) (lf 8264898033328603856920))) (node (node (node (lf 106507) (lf 102265050841116) (lf 106507) (lf 106507)) (node (lf 11611234445) (lf 126458065109076) (lf 11611234445) (lf 11611234445)) (lf 8120901657) (lf 3522833)) (node (node (lf 83417800140907063963435012) (lf 119858042454056) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 1026940569861783642) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101206689) (lf 3375461)) (node (node (lf 981886983818403986) (lf 8634031084182186917932) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 5973352519) (lf 8560226073697495678984) (lf 5973352519) (lf 5973352519)) (lf 7047258153) (lf 11543830572)) (node (node (lf 12148088995) (lf 7822257256844736544822) (lf 12148088995) (lf 12148088995)) (node (lf 6510223437) (lf 7010555472807673069606) (lf 6510223437) (lf 6510223437)) (lf 16175194289) (lf 7822257240352062128152))) (node (node (node (lf 385041) (lf 8486421093999130017820) (lf 385041) (lf 385041)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (lf 122610245066955) (lf 3457325)) (node (node (lf 84022336846697872777953286) (lf 8486529186987256873000) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11584834534455804051498) (lf 8855491123045232099428) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 107598678076773038304280644) (lf 3375473)) (node (node (lf 720662262378037388) (lf 8855491092258906521644) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12101532535098593296452) (lf 8781343814799604269076) (lf 12101532535098593296452) (lf 12101532535098593296452)) (lf 13355938164705535475786) (lf 12483354682)) (node (node (lf 56628540153895) (lf 8412634131997808754742) (lf 56628540153895) (lf 56628540153895)) (node (lf 6107603027) (lf 8560181059691454447664) (lf 6107603027) (lf 6107603027)) (lf 2023651) (lf 8265096191712208519192))) (node (node (node (lf 5436088337) (lf 8855446047466539712540) (lf 5436088337) (lf 5436088337)) (node (lf 1080961229026295952) (lf 8265123241897275113548) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 6241820701) (lf 3350935)) (node (node (lf 5972893717) (lf 6863008545114027376684) (lf 5972893717) (lf 5972893717)) (node (lf 4094009373) (lf 6124994647185017716744) (lf 4094009373) (lf 4094009373)) (lf 108203214755541699262988326) (lf 3473785)) (node (node (lf 12819095703) (lf 126455917625396) (lf 12819095703) (lf 12819095703)) (node (lf 128657491869899) (lf 7305631311597431685142) (lf 128657491869899) (lf 128657491869899)) (lf 7584194661) (lf 1026937272333533268)) (node (node (lf 3288670217) (lf 8634085132875273601078) (lf 3288670217) (lf 3288670217)) (node (lf 117112149942421) (lf 7969930296323065118788) (lf 117112149942421) (lf 117112149942421)) (lf 974903) (lf 1080947481506611224)))) (node (node (node (node (lf 581639) (lf 8264952078723155656732) (lf 581639) (lf 581639)) (node (lf 129205167022243) (lf 1080966173204283450) (lf 129205167022243) (lf 129205167022243)) (lf 1108007568620961942) (lf 3260675)) (node (node (lf 10403111059) (lf 8264952085320225423400) (lf 10403111059) (lf 10403111059)) (node (lf 11363716799950764785684) (lf 1008922872817385556) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 53332287299617) (lf 3490139)) (node (node (lf 85231410240267290920763402) (lf 131952938975276) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14228750533) (lf 7674701293364533772296) (lf 14228750533) (lf 14228750533)) (lf 57731273498665) (lf 819738704125280280)) (node (node (lf 2886000675) (lf 8412724202890844700724) (lf 2886000675) (lf 2886000675)) (node (lf 14027448519) (lf 7969714100451206758426) (lf 14027448519) (lf 14027448519)) (lf 1080995317913796814) (lf 774702706844860440))) (node (node (node (lf 1155085) (lf 112160655638556) (lf 1155085) (lf 1155085)) (node (lf 3154468903) (lf 123159932829786) (lf 3154468903) (lf 3154468903)) (lf 123709622493337) (lf 3293463)) (node (node (lf 99516339626131) (lf 128654135607336) (lf 99516339626131) (lf 99516339626131)) (node (lf 8120623157) (lf 8855491117547673960538) (lf 8120623157) (lf 8120623157)) (lf 7181475939) (lf 3506533)) (node (node (lf 18143888236557) (lf 8634058105779951190060) (lf 18143888236557) (lf 18143888236557)) (node (lf 5973270537) (lf 7010429357724455305228) (lf 5973270537) (lf 5973270537)) (lf 132506789404901) (lf 12080701492)) (node (node (lf 15369412771) (lf 112162400469046) (lf 15369412771) (lf 15369412771)) (node (lf 6510223377) (lf 7969849215037097885734) (lf 6510223377) (lf 6510223377)) (lf 16174948529) (lf 119856968712216))) (node (node (node (lf 1302673) (lf 8265096193911231774748) (lf 1302673) (lf 1302673)) (node (lf 62125695688745) (lf 131956831289446) (lf 62125695688745) (lf 62125695688745)) (lf 122060489244874) (lf 3391797)) (node (node (lf 12282175639) (lf 1053934679835361320) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276699) (lf 1080990362460094566) (lf 105015911276699) (lf 105015911276699)) (lf 13134604257418583777348) (lf 3482023)) (node (node (lf 87971467526284) (lf 100067638165556) (lf 87971467526284) (lf 87971467526284)) (node (lf 58829040083011) (lf 8191075026037589147668) (lf 58829040083011) (lf 58829040083011)) (lf 13355938164155175485482) (lf 14228185172)) (node (node (lf 100617059377319) (lf 8043735279319965663286) (lf 100617059377319) (lf 100617059377319)) (node (lf 14295916691) (lf 7674728344649111994430) (lf 14295916691) (lf 14295916691)) (lf 1859763) (lf 8855392002071987912728))) (node (node (node (lf 10805715085) (lf 8634112140179386712092) (lf 10805715085) (lf 10805715085)) (node (lf 3959857203) (lf 8412724216084984234060) (lf 3959857203) (lf 3959857203)) (lf 6376087631) (lf 3490121)) (node (node (lf 88520954929301) (lf 8043600165833586163756) (lf 88520954929301) (lf 88520954929301)) (node (lf 105015911309487) (lf 7305586267904576503816) (lf 105015911309487) (lf 105015911309487)) (lf 135805726957799) (lf 3375485)) (node (node (lf 53328528793629) (lf 7822338320538517733428) (lf 53328528793629) (lf 53328528793629)) (node (lf 100344827939107644646129676) (lf 7010510428015306260502) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315693613) (lf 123154362990688)) (node (node (lf 11342766217) (lf 8855464076158700388406) (lf 11342766217) (lf 11342766217)) (node (lf 972894631594852500) (lf 8560262135479863541828) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023607) (lf 7527028272577902870556)))) (node (node (node (node (lf 1630343) (lf 6863008536317934354460) (lf 1630343) (lf 1630343)) (node (lf 1053944578930204834) (lf 125358016593996) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 66526963769429) (lf 3514795)) (node (node (lf 14161240211) (lf 8264961092519480180776) (lf 14161240211) (lf 14161240211)) (node (lf 4228309031) (lf 1035944470581657684) (lf 4228309031) (lf 4228309031)) (lf 12986944727638820388896) (lf 3318163)) (node (node (lf 102814874558611) (lf 8265060173910305767468) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 7305793433487435923464) (lf 1630279) (lf 1630279)) (lf 8121032807) (lf 954846692946640920)) (node (node (lf 1466531) (lf 8634103146174271488052) (lf 1466531) (lf 1466531)) (node (lf 14966972619) (lf 7231979448788838760480) (lf 14966972619) (lf 14966972619)) (lf 1076488969238724782) (lf 100065759117336))) (node (node (node (lf 112710479126669) (lf 125354795368476) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (lf 52233044189259) (lf 3522845)) (node (node (lf 117108525703317) (lf 8855355982071061905448) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557105689) (lf 1026943868396666976) (lf 3557105689) (lf 3557105689)) (lf 15504023779) (lf 3424615)) (node (node (lf 51129505521677) (lf 8486511174787770613804) (lf 51129505521677) (lf 51129505521677)) (node (lf 5436383241) (lf 7010483400919983849484) (lf 5436383241) (lf 5436383241)) (lf 131957033582820) (lf 1026919680147488820)) (node (node (lf 15369412781) (lf 125356540198966) (lf 15369412781) (lf 15369412781)) (node (lf 123709085556881) (lf 8781505956480817807402) (lf 123709085556881) (lf 123709085556881)) (lf 958547) (lf 128653061865496))) (node (node (node (lf 1433735) (lf 8855392004271011168284) (lf 1433735) (lf 1433735)) (node (lf 132503030849705) (lf 16107110512) (lf 132503030849705) (lf 132503030849705)) (lf 6510321755) (lf 3359035)) (node (node (lf 1253401) (lf 98967589650476) (lf 1253401) (lf 1253401)) (node (lf 104466155389082) (lf 891817187676307518) (lf 104466155389082) (lf 104466155389082)) (lf 127558718603460) (lf 3424627)) (node (node (lf 6375858207) (lf 7822257255745224917044) (lf 6375858207) (lf 6375858207)) (node (lf 120410416455883) (lf 7231979442191768993812) (lf 120410416455883) (lf 120410416455883)) (lf 130857656139978) (lf 15436144742)) (node (node (lf 6715398561535624495238) (lf 8855392018564662329398) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1744981) (lf 8781560010671462629438) (lf 1744981) (lf 1744981)) (lf 958565) (lf 8486511163792654336024))) (node (node (node (lf 11879456905) (lf 6641602578033813061672) (lf 11879456905) (lf 11879456905)) (node (lf 12148170915) (lf 8855464088253328293964) (lf 12148170915) (lf 12148170915)) (lf 123710025195679) (lf 3457357)) (node (node (lf 119307280507017) (lf 819749698234925100) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015844192414) (lf 7231844327605877866504) (lf 105015844192414) (lf 105015844192414)) (lf 131407143526567) (lf 3473789)) (node (node (lf 10625756950164884652056) (lf 8855355988668131672116) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 112713566560397) (lf 8560081966206000955414) (lf 112713566560397) (lf 112713566560397)) (lf 7584211051) (lf 85772107743256)) (node (node (lf 1044931881915957384) (lf 1080963974181027894) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 14564352151) (lf 8560289158177139441734) (lf 14564352151) (lf 14564352151)) (lf 958525) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 1335443) (lf 774704905868115996) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (node (lf 16577716423) (lf 8781695128555888640080) (lf 16577716423) (lf 16577716423)) (lf 7449862207)) (node (node (lf 7674638256168252833928) (lf 8043555127638289121320) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12550824099) (lf 1080976068808933452) (lf 12550824099) (lf 12550824099)) (lf 1008928926708908190) (lf 3473749)) (node (node (lf 7969714099905612644488) (lf 112161729380396) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 5570650179) (lf 7010510420318724866056) (lf 5570650179) (lf 5570650179)) (lf 9076843046387410583718) (lf 3408255)) (node (node (lf 123705863938193) (lf 8855392017465150701620) (lf 123705863938193) (lf 123705863938193)) (node (lf 112713499443340) (lf 8560145016600784257046) (lf 112713499443340) (lf 112713499443340)) (lf 7449960495) (lf 8855139800492854706200))) (node (node (node (lf 83572548509830) (lf 8264961085922410414108) (lf 83572548509830) (lf 83572548509830)) (node (lf 11068532865973856059404) (lf 119860995244116) (lf 11068532865973856059404) (lf 11068532865973856059404)) (lf 8120967257) (lf 3162383)) (node (node (lf 46731190542357) (lf 8633913988392851816488) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 8855446081551400173658) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 15101272273) (lf 3473761)) (node (node (lf 120409073868947) (lf 8043735273822407524396) (lf 120409073868947) (lf 120409073868947)) (node (lf 5973270597) (lf 7969885227341442498568) (lf 5973270597) (lf 5973270597)) (lf 62129454227497) (lf 819747500218302504)) (node (node (lf 12013887651) (lf 8855491096656953032756) (lf 12013887651) (lf 12013887651)) (node (lf 8781650092566125297862) (lf 8191237162221244547104) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16175194345) (lf 8486322012608304431128))) (node (node (node (lf 112161729937549) (lf 7822338307344378200092) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (lf 12765570287955625000986) (lf 3309863)) (node (node (lf 954862087250813074) (lf 8634085125178692206632) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 34638710399019) (lf 1080987063925211232) (lf 34638710399019) (lf 34638710399019)) (lf 15772442787) (lf 3457387)) (node (node (lf 88521223397517) (lf 1026915281094344748) (lf 88521223397517) (lf 88521223397517)) (node (lf 5973352457) (lf 5903633724897170210836) (lf 5973352457) (lf 5973352457)) (lf 61030211084387) (lf 12214919222)) (node (node (lf 125356406571176) (lf 7822338321638029361206) (lf 125356406571176) (lf 125356406571176)) (node (lf 1080987069898670224) (lf 8781587021274110623786) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 811059) (lf 8855355973274968883224))) (node (node (node (lf 927837191354318982) (lf 981870488727535644) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 797232803100295312) (lf 8634031101774372962380) (lf 797232803100295312) (lf 797232803100295312)) (lf 6510321741) (lf 3244351)) (node (node (lf 18143619751945) (lf 8633886968994110799916) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094124061) (lf 5903624711100845686792) (lf 4094124061) (lf 4094124061)) (lf 61029808136231) (lf 3408249)) (node (node (lf 10671579287) (lf 119858847760436) (lf 10671579287) (lf 10671579287)) (node (lf 128656686547147) (lf 8191327227616722354196) (lf 128656686547147) (lf 128656686547147)) (lf 7315742821) (lf 983051)) (node (node (lf 3288670247) (lf 8634058111277509328950) (lf 3288670247) (lf 3288670247)) (node (lf 102762974726246480931749908) (lf 7674737355146901635140) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 8121147495) (lf 1026904285978066968)))) (node (node (node (node (lf 73735) (lf 7527082315773431414812) (lf 73735) (lf 73735)) (node (lf 129205167038635) (lf 8855392020763685584954) (lf 129205167038635) (lf 129205167038635)) (lf 999917878626533526) (lf 210014103650366)) (node (node (lf 10403094675) (lf 774711502937882664) (lf 10403094675) (lf 10403094675)) (node (lf 4094074931) (lf 8412724220483030745172) (lf 4094074931) (lf 4094074931)) (lf 53332690018385) (lf 3391835)) (node (node (lf 972865490711117960) (lf 125355869110316) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 6778691653) (lf 8560081958509419560968) (lf 6778691653) (lf 6778691653)) (lf 62129454243941) (lf 3539327)) (node (node (lf 1008894837821505680) (lf 8486484157588052852788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6375989323) (lf 7969876227838769135638) (lf 6375989323) (lf 6375989323)) (lf 132507192058063) (lf 6715389545532692463640))) (node (node (node (lf 221195) (lf 7822257242551085383708) (lf 221195) (lf 221195)) (node (lf 11879686285) (lf 128657088397396) (lf 11879686285) (lf 11879686285)) (lf 15101272277) (lf 3195157)) (node (node (lf 86321931657363) (lf 123156577386536) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653868811560468630) (lf 8634112174264247173210) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1013431976446263456) (lf 3391845)) (node (node (lf 981886983952621714) (lf 8855392013067104190508) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 7047094343) (lf 8560262102494514708488) (lf 7047094343) (lf 7047094343)) (lf 8121098345) (lf 1080958477629521964)) (node (node (lf 15369314467) (lf 8264979114614571089974) (lf 15369314467) (lf 15369314467)) (node (lf 7583965261) (lf 8560081975002093977638) (lf 7583965261) (lf 7583965261)) (lf 132507191877809) (lf 837753101628162072))) (node (node (node (lf 385055) (lf 8855355975473992138780) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 131956697071716) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 122610245066907) (lf 3522861)) (node (node (lf 100615582834835) (lf 8855464068462118993960) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455804051482) (lf 1053967665184194660) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 13134604257418583777378) (lf 3408241)) (node (node (lf 87971467575444) (lf 1053936878858616876) (lf 87971467575444) (lf 87971467575444)) (node (lf 12101532535098593280008) (lf 7010483405318030360596) (lf 12101532535098593280008) (lf 12101532535098593280008)) (lf 13355938164705535475754) (lf 102263642062906)) (node (node (lf 88858040197222780681601030) (lf 8633995060882726027318) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5704933395) (lf 8560226095687728234544) (lf 5704933395) (lf 5704933395)) (lf 2023635) (lf 8412670144302153367576))) (node (node (node (lf 5436219409) (lf 1008892086491807772) (lf 5436219409) (lf 5436219409)) (node (lf 1080961228892078224) (lf 8634058123372137234508) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 6241755165) (lf 3547567)) (node (node (lf 2214797321) (lf 100067101294636) (lf 2214797321) (lf 2214797321)) (node (lf 1564735) (lf 6493929528659879837704) (lf 1564735) (lf 1564735)) (lf 131407277777123) (lf 3506553)) (node (node (lf 14966579351) (lf 128654940913716) (lf 14966579351) (lf 14966579351)) (node (lf 51132727140427) (lf 7674566193072293806102) (lf 51132727140427) (lf 51132727140427)) (lf 7584194637) (lf 1053958870097805396)) (node (node (lf 7046832169) (lf 8855446061760190873654) (lf 7046832169) (lf 7046832169)) (node (lf 119311307415701) (lf 8191291225207982391364) (lf 119311307415701) (lf 119311307415701)) (lf 7986798647) (lf 6346436651858344083484)))) (node (node (node (node (lf 1122439) (lf 8486313007608072929308) (lf 1122439) (lf 1122439)) (node (lf 837765199746654370) (lf 116561923440716) (lf 837765199746654370) (lf 837765199746654370)) (lf 1108007568218308758) (lf 3318163)) (node (node (lf 12013723795) (lf 8633886966795087544360) (lf 12013723795) (lf 12013723795)) (node (lf 12148170901) (lf 8634103163766457532500) (lf 12148170901) (lf 12148170901)) (lf 12986944728738600517712) (lf 3211615)) (node (node (lf 87421711769747) (lf 11543707692) (lf 87421711769747) (lf 87421711769747)) (node (lf 15302492357) (lf 7969849198544423469064) (lf 15302492357) (lf 15302492357)) (lf 66528037642343) (lf 10200743943)) (node (node (lf 3422904355) (lf 8486511179185817124916) (lf 3422904355) (lf 3422904355)) (node (lf 14966989007) (lf 8560081968405024210970) (lf 14966989007) (lf 14966989007)) (lf 1080995317913796782) (lf 98966247473176))) (node (node (node (lf 42334217805837) (lf 116558702215196) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228243499) (lf 125358956118106) (lf 4228243499) (lf 4228243499)) (lf 123159866671256) (lf 3277083)) (node (node (lf 117108525670547) (lf 131952670539816) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691323417) (lf 1053962167626055770) (lf 3691323417) (lf 3691323417)) (lf 7181492323) (lf 3539301)) (node (node (lf 15944730714125) (lf 8855419034664868462636) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047012361) (lf 7969660049559096819724) (lf 7047012361) (lf 7047012361)) (lf 128108608659625) (lf 12080021515)) (node (node (lf 12148121769) (lf 116560447045686) (lf 12148121769) (lf 12148121769)) (node (lf 7583965201) (lf 8560145025396877279270) (lf 7583965201) (lf 7583965201)) (lf 1085498367650955440) (lf 123155503644696))) (node (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 62125695672361) (lf 15436021862) (lf 62125695672361) (lf 62125695672361)) (lf 122060489244826) (lf 3424565)) (node (node (lf 12282159251) (lf 1080956277599633448) (lf 12282159251) (lf 12282159251)) (node (lf 105015911211163) (lf 1080992561483350122) (lf 105015911211163) (lf 105015911211163)) (lf 15638241507) (lf 3539313)) (node (node (lf 4228128799) (lf 8264961099116549947444) (lf 4228128799) (lf 4228128799)) (node (lf 58829979623499) (lf 8781370836397368541204) (lf 58829979623499) (lf 58829979623499)) (lf 131407411962027) (lf 14630838362)) (node (node (lf 127005875314855) (lf 8265096208204882935862) (lf 127005875314855) (lf 127005875314855)) (node (lf 1794259) (lf 7674737351848366751806) (lf 1794259) (lf 1794259)) (lf 1728691) (lf 954846691940007960))) (node (node (node (lf 11879456909) (lf 1035913684256079900) (lf 11879456909) (lf 11879456909)) (node (lf 3959873587) (lf 8634085144969901506636) (lf 3959873587) (lf 3959873587)) (lf 12913153249393756454942) (lf 3195211)) (node (node (lf 84122774184073) (lf 8264961094718503436332) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015911309471) (lf 7674521149379438624776) (lf 105015911309471) (lf 105015911309471)) (lf 131407277777063) (lf 3391869)) (node (node (lf 53328528777241) (lf 8043699249423435006004) (lf 53328528777241) (lf 53328528777241)) (node (lf 100344827939109294114897932) (lf 7969741119849947774998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7315497005) (lf 123153356161035)) (node (node (lf 15637749927) (lf 1035927977907241014) (lf 15637749927) (lf 15637749927)) (node (lf 117112082825364) (lf 7969930297422576746566) (lf 117112082825364) (lf 117112082825364)) (lf 8121147481) (lf 8264898035527627112476)))) (node (node (node (node (lf 1122313) (lf 100066027552796) (lf 1122313) (lf 1122313)) (node (lf 1053944579064422562) (lf 126457528238156) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 53332287332377) (lf 3383707)) (node (node (lf 7748434236364146507923) (lf 8633895973994342301736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228309015) (lf 8855491114249139077204) (lf 4228309015) (lf 4228309015)) (lf 15101321433) (lf 3342687)) (node (node (lf 120407060603027) (lf 8412634126500250615852) (lf 120407060603027) (lf 120407060603027)) (node (lf 12027736546106338197510) (lf 7674728314962298044424) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 66527500754985) (lf 83571944390680)) (node (node (lf 1859747) (lf 8855464075059188760628) (lf 1859747) (lf 1859747)) (node (lf 16040714443) (lf 7674701306558673305632) (lf 16040714443) (lf 16040714443)) (lf 1974385) (lf 7527091320773662916632))) (node (node (node (lf 112711552868493) (lf 126454307012636) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 14630715482) (lf 12819243183) (lf 12819243183)) (lf 51133398212635) (lf 3178785)) (node (node (lf 117110136316053) (lf 918826691014000680) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120606761) (lf 8634112177562782056544) (lf 8120606761) (lf 8120606761)) (lf 15772459235) (lf 3457383)) (node (node (lf 85837127663781805736280084) (lf 8634085127377715462188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7047159877) (lf 7969714092754625363980) (lf 7047159877) (lf 7047159877)) (lf 128108541542568) (lf 1053941277911760948)) (node (node (lf 98967590600866) (lf 126456051843126) (lf 98967590600866) (lf 98967590600866)) (node (lf 132505178579089) (lf 7674728333653995716650) (lf 132505178579089) (lf 132505178579089)) (lf 974947) (lf 131951596797976))) (node (node (node (lf 1695879) (lf 954848890963263516) (lf 1695879) (lf 1695879)) (node (lf 97318390276241) (lf 8043735291414593568844) (lf 97318390276241) (lf 97318390276241)) (lf 6241869909) (lf 3391803)) (node (node (lf 1677910037) (lf 7527082324569524437036) (lf 1677910037) (lf 1677910037)) (node (lf 102816283967642) (lf 936853183950094398) (lf 102816283967642) (lf 102816283967642)) (lf 1892455) (lf 3473779)) (node (node (lf 10805829787) (lf 8043618184630142189620) (lf 10805829787) (lf 10805829787)) (node (lf 129206509478091) (lf 8191237155624174780436) (lf 129206509478091) (lf 129206509478091)) (lf 130857656139946) (lf 15704580202)) (node (node (lf 8486285992611741450374) (lf 954863184614424630) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734814781461) (lf 7969930293024530235454) (lf 46734814781461) (lf 46734814781461)) (lf 958549) (lf 8634085116382599184408))) (node (node (node (lf 14026940553) (lf 6715389554328785485864) (lf 14026940553) (lf 14026940553)) (node (lf 12148170899) (lf 1026932873280389196) (lf 12148170899) (lf 12148170899)) (lf 15101321423) (lf 3490125)) (node (node (lf 88520954912905) (lf 102266124582956) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015844126878) (lf 7305631303900850290696) (lf 105015844126878) (lf 105015844126878)) (lf 127008828350631) (lf 3506557)) (node (node (lf 88521357631641) (lf 8043735278220454035508) (lf 88521357631641) (lf 88521357631641)) (node (lf 114912724033677) (lf 7231979443291280621590) (lf 114912724033677) (lf 114912724033677)) (lf 7584211047) (lf 7822122132363240767512)) (node (node (lf 1400875) (lf 116560715481146) (lf 1400875) (lf 1400875)) (node (lf 16577716441) (lf 8191291228506517274698) (lf 16577716441) (lf 16577716441)) (lf 893021) (lf 6715389547731715719196))))))
set_option maxRecDepth 524288 in
private def p30162 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x199c1794d0b890634261eb84549a0f059c04a81289a0b08fc1334d03813609ec0944d0187ae11e422a4cff898e002267ec4c90bb133ee1cc859a99f30f441f84ced829633b267bc16305fd195e32b829499eb00640b6806699e705bc06d4cf1897e1372677c24104cd33b607a818a99d7099c674c0650785339e17f8ce586020a0416f462582e21892671c58b00cd338633e8372988f11ac3024631874a3162312c24d188d00b601680ad0c62189266fc4c30a0d337613a82cc98bb31340e04c59849a166a607c0b50e0b06b4004470198ce06fa37fcc4d03891bf61d18c348df705b437cc08d01b51bd662880388dd7001c04b829903891b8e03980288dbb01e41bf80468dab136c18c46cb81d6003a324c24d0601134e04183c289a30ebc156c3730cfe1bda152c2a50ba20ab2207c6490cd20bca18fc40f082107462868c5c80430d1c62c400f801e008208ac5dd09a100e62ee84d2805f00bc08a402d805a00e2066c015063d004e00981d080230044066435b80660d6a14ac5e105290fa62ef83e887cf177c1f343e58bbe0f921f1c5df07c51b1e607884289ab177426a44cd8bba1332267c5dd099d1af637586dc8d631bac35e46ab8dd61ac233dc6f90de919be37c867a8c971be432546398df218e2318c6e30c6101c633780708cc719bc331465b8cde196a327c66f0c9d18f6337863c8d531aac35446958d561a52344c6ab0d1119fe355867e8ceb1aac33a463b8d5618ea360c6d50d8d1afe36a86be8cfb1b5433e46738daa19ca359c6d50d65185638286148d731c14360469f8e0a1ae2336c66d0d3d1a6636586988c0b1c0430246f78dfe181237ac6f70c091b8637a86048dbf1bf430246d98df618122e5c6e10b9518b636f85ca8c2b1b642e540718c5a01c2000c6150001065600981948947020c25141dd803607720f1c01b03c5078600d81e083bf006c0ef40db8032036a605c01b1815336e03980268c8f058400c80f50c8d33660c286128c9b1b543264cd7897e158a254c4a9078d1a76243866b87ae116a333c69d0cd5191632286e30ccd00a600b802899ab023c0044cd3819e027a379c1990381110e123859c887f110c21f8c248c5301ec01340518c52014211ac2b91415065611a81948cef1bcc33b4cd184c6019a667c01b047a019a666c3bf00cd1b6e37c86db0b9519a636586689997066c1184cc9845a331e0cd81be998b01541334c138036304a661c23f05fd0816018820499831c1c32fc6f90cbd32fe03b822f04cd32f62f28cbb88e6194a42dc077045e010a3c2c785014a02a442d47858fa602ac3c24cb98c0a1b9c37c86f6996f03ec206402580aa016c012461d8c3a1a22609c23d182532d6383868f8df21a3a374c6eb0dd118ae31580508d071be43414cb382da0aaa181c169060532c613b82f1059d190e03a86428e071c143818c9881f303e40154caf80aa010a32ec7050cb932b604184a9032130962e58605184a1b62655cca70c1932a62ed8c99194f18146128702994b304435646438296010a31bc6cb0c6d18863108642804f005c0134ca3802e0092378c19b043d189e0bd80510c4e18fa323c08d01b5188637886208c5f1bcc31746178c2e191a650c24905551b0e38381cf8df21b0a0cac195039d194604a812e84b3096402886510c4f1bc43134c6b80360924609c19903b900ae00b802a8da7006c124819903bd186e30d86d28d9b1794305861f982617ea30cc473092d0bf638187090c3e186436686bd0b46079c27542fb85fa018417d4653884e0ecc2978c6a834b194c32e41a3834606942ec461d8c3a1bba64fc46902ee126264ec0d50555326e2f3851d0bf532662f2860c992f060c0aa46558df2195264ac0bb190f09e414c449b8c0a126c64386f6992731340044c918bda1832647c0bb1915323606083f2991709ec14c4c89892e1a0c643c6f90d4532161e88431189f02f41f946538e0a194a32bc605189e195a641c27b017e0a6236ec6dd0b951a16375868499031a04346c7050d1931fe34687050dc931f616d82dd050e086263dc6eb0cad31e600384c898ef00f40c3815098eb06a4123821898e7091410b4c7184860862637c313070131b61b0838098d717ec634c49707931ba437586a487830f0402c83c898cf06740cd82de98cb0b6c16f819b18c7091410c4c61852e02440614c5f87360db262ecc5d16560cbc5934c5d98b22cb41998b2498b718442a146658de2199262cc345065a2ca2191c01d0be20c8a07fc01700f603fc01346338d9618ca62bc05f001131562b68c538bba1354628c6050d62313e37586fa989b06740cf85d8881f17c42078c4b803a0e6c1914c49873a0db2623c3a500cd31162e685d30821310e04680c48327014c02d818e831b064c02a818c8947128c1cb83c6988301840c74c3f802e01f40fc8028987b02c40d88008882b10542e7840e98770e5c1e38055090d30e6208840f0be230de1ca8c35803a0c8a619c01700fe00a2618c01700fe009a617c37907260d92616c3d9185706d40044c2988c20d5c2b48445184f18143468c258e0a1bd2611c1a1042d308637386af8df21aba60fc225183b181432686d50df9306e0eb82aa983311841ab844a982f11742234c15812602740a74c138dca30463828702981f0bb448a4c0d87aa0022605c1a10486078a2fdc5db0bf5) (ReplayFast.packedGroup 6 0x179430f86089d0f1194742c41d1a3931c60d08c7099db058403a8cec9d070e7422884869b3b05b418045978332078a2cac59500ca165a5a4c4b31b7a15fc6ce4ae995d2038c5a44e818ae6133273fc45f079a0f8a73ec6e71cf7117c1e68e7a9b5b36b424e4e7b8d060f8a59dc13b02662cea157c5f5055d39e626e85d307ed39de21b8b2987a20fda580cafd16020c9457f432f803a005c1978b1d164a0cec594432f865e2c8c1928b2c9ccf007400d85f10a0d2bde1928af6865f0cbc7334e759b621682739c57f09d139c600e80190ba6173420b46758cea0d32737c5d1082d0cce199833f16392fae7378be906962faa737c34106862fea736c32b066e0cd45fa4e6b866a0cc419b8c009b9b17d46e64e6996520c9c5914de588be37925fccbf9068e0d245fd4bf997ee0d2c5fc46158c2a1b92733c329163d399625a8567099d398e2e985cd082519d633a86ee8a1312cc26645058a1217342824d6987a235a2730c5350be2390a72fc5e50c1139761b0855c9cb701041c44e598d5e395272bc05b00a603740c88c089cab15d426a4c098032005c6044e5388ba32aa598c331065e2cc2724c05d00b6006c00c8e490549393e02f805b003a006472784869ca3007400c83d10825393e1eb84129c9b03945754c09968e30240748e4b81c22b92604c019168e005c573caeb01be2b9a5a3c0ef01d6038c5a344e589ca139c6044e4985560a0417f47218456099a388c7210e21391e00d801904f20aaa722c7190e520af439a4b6f8032005c5b78af701c22c025b7c0ef01c62dba721c01d0036390625e85069c7f0a0416d4e3d98ae30d271dc05900ae1672313c1570c4d113e227812e9c730d746854e3782a20554047812e9c6b1b7c360854c8e3b1b0434947118e221c7405587128e4338d439080a90e4938d605380a50e7138ce2f385fa9c630f44717c5f50bb138962b98e249c5b0c3c715c4b5099938a606a85f51c4f0f5c22a8c4b082d389618685290999388e0b18daa84df1594239826f0b8a17042a686c30c1109be239856504de11121efc5c507be00e2710c2ed1c35387e1b083869c3b19fc35a4e1b8aee00dc70cc6df0cfa0dda70bc5f5081938562b6857d096a360c2a6444588ba11cc2224e138af612dc2a64e11808208c2707c4351ae5383635586d09c1717bc704c4b71849381e23285df1bf138161d785a084a312cc2ee8c24845309441144e039b5a1262700c0e3163d37fe2e58dfd8d120f8a6fdc471195137e613b82f1167937de2bc860a9beb19ec6f9c6e71be317942fd4def86320e1a32cc6b30cb137b62178d508c7b181431e81409bd712d42674de98406153a6f3c41f1bcb0f341f24de385e2378a345c3570aa5196e32d868a89df13bc2ec4de388e232426f0c6df0c361682330c6c10cc1377e36f86b309993776360854e9bb712f42ec4dd99a56153a5a7cca70c152cf61728dc4966b2cd45a781371679375e34483e49bab11cc223461d8c3a0f926e9c61b0dbd34c669886d89aef35dc1f14d1d8bb6347259ac133026a2cd259fc137167d374612181a103bd373e11e819903e6077a6e6c0d507a2372e20884131b930e8461a4dc78ad6160c33d87071b8137162b582030dc2197416641a7834e06a42ec4bf3850e2e9e2ec81a905bd2e965d2848f092a2e9a5d2cbf309262e926e1c16905ae04a26e0c5eb0c1536fe11d822b175f066c10b4b0f9b7e2c3c0f48bae994701ec6514dbf83de079c0f68b089b7b15b46cf4dbb8e061b926d7c0191b5d36e61eb8d389b6f10bc646c3d1191936d625a80389b67168c6d8c61b0dd936be00e84149b5b1aa437b4dab848a019a6d4c09b025d369e01f823098e70b5c6394da58a9e368e17781ff05b109be34a870d0d261b042be854d0b7e1822134c26f00ae09a25dec2030afa2ef22c2c28105b111d623a85850c113686020815496ef0a7c5bb4d9f8966133a6cec4eb0d3e1ab26cdc4b31b331abc2674d978d0a1c226cac0bb0531364e1eb84569b23023c0944d8f8afa182a6c6c6390d45362e36085509b1309141804d8787a60fc26c2c50d1b0713346c0c6ab0d8935fe6bb83e88cf319e41ba4d7d8dbe186c2d24d7b80f2011a6bcc37d062935de34486f69aeb11cc22e84989ae70f4c1f94d7186c234026b7c6830d5e13342e283e28aa315942a84d6d808204840a94d5d8bca12fc1b084551aba15726b5c5790c1135a618983f69acf19bc3514d6581aa358e2fa84169ac309e46a54d5f8bea0aa21fac3d107e935762bc84710c11356e36f8d598d82154a6abc5d31aab0c5426e4d53835e00226a8c3d107e5353e0908d4d86c2116a6a5c5f501aa0aa26a4c20f05bd15462be85509a8f00fc1c24d45897e15726a1c36108a9350631d86f69a7f002426084dc8cf31ae433c4d3d8d46125a69dc5f501aa10c42084d398242115a69bc473089134d61e68d338d2234c634283e49a5f091417f4d2d89820022695c6b90dc134a61d484969a4f10741f283e301420c240aa838902e60ea424e4d2587a61152018c033006215942a84cd184b63342687c45f1a1d348e0c3818100cd3486107855e9a3f1b8413a865d05a1347665c85fa9a37083c16c4d19841e345e13d82d89a2b066c10c4d138dd21b12688c4b50aa5343e1e6844a8607091416b83028c5b13ac35f862c9a1b130c2ae462b8c56)) (q (ReplayFast.packedGroup 6 0x35664b3896b1a1e12d46ac8692834b3aec0d24ec991460ae44d54ec7883a0fa275dcdb91ce636e4020815308ae024c6c54ea980c20642739c11f1b1520465b28a30834b0694408845707b6362a2aac4b70b0615526c5c19b1b15151e2a386089bcf0c241d483889b871a243778df09b17087c02e80089023115c1ed85d70b9e204416d4d1f8afa1b325cacb6316ca2b42408c20b040e20425b3c84516c30ad440f481186ba2d7467a80090036016c15583008e831b0439fc70b0c151c4e0648009002e302438941a586ba07fc1a881a50c221cfc6838e211b7a1d042f08db510222d941ae8d071c4236f47168a5d056a0a944e148119c5a296c15a82a513811d061a881ff102225ba39fc73f1d2e260a39fc73f0416049c3088351001217840ff875f16ca1d8239fc20b024e184439f8e9700111cfe105812703fe0d44004873f0e861d042ed8b6496bf178475d4b5d80a600224d3c5db0bbe2622408c9650bbe20424cfc57f1b8106961ae81a5133e341c7108e2d1b7a25a452482b5054a26ea4cfc75913051c46388898785d620ea388ca410bc22d8a0d2c22d0349181e28b857f0c3d06960d2871106ba38846838b670c0e0f1a408c9710aca269a303c3790b6213742e684bd1c4d06963888e1306ba38846de8b6706f204440ff8351078e16ac0d28811172a347a0d2c3510bbe106c5a88db50c0e2d8c73980ab140609d416881a50529181e2ef8e730c0e0c3c526460781562d745b0860716bd1c465b3837906ba1c444c18053078e16c473884dc8e27041438949838416049c004473d9a2638ca388cb6706ba07fc1a8873d0e22370c1df89830bc228bc4aec95d0eda2d8c36f8d8b1531260e4c18987130a267c25a85250aa636066c084ce8e7b2d9c1a8873d1bce3aa2762c56515a13b0e15f87f29d8322c415f8a509d7f296c75ec2bf11693aa62ef81ff1d523aec1758843107a14941878e149d772d8c5b28a4e9d533aa475cc2eb10813aa6526830f1d513ade20c8dae9bcf177c1ae81ff06a20efc6e18e971bcd1cf6105812703fe0d4439e80089d670c3c5bd473d8bbe3a5c39e4b6796ce0e2418c86131d6636fc75ac4db0b6d3ace12386f09d631b9c2fd4b658aca2d92757c1770f713ab64ad82e710192d9e093820b16ce082c0938e130012014c69b8019002e106c2498105086d1dbe26c83188edb259417588368e73260c4c287258bba2d8a388c7390ede1c943b685e105d62d8a249c019002e041c38884929d5714945e04ea994b229342928c549d2f3a5c39a473d8e7a2d8c39f4e9785d61c8a6f3c75b16c61d7a68fc5e1145628bc6f389fe97df3a3c5f78d1e9d1f2944741c2b513792fbe2b38bee9ce736d441e882d1bce2102736c419063d2d464b589731a5614a45a84d1f9a3e282c15a89aa9c5b0684121821e9c43015c02a821f000e04a2709c08f0191379e2b38d1e9b87081c09280669b7b09146e181690006019a4aec5650ace2a62408c983102225744c285dd0ace12d41738d5a96cf1d540044b638ace36f2249cb5316c6124c5b34dcd85c6347a6dec4b51ab536d617182eb105918f62ef82eb015618f25f7ca5b174b0ad44e04ba395ae15b45674b55848e16624d3c80d12b625c41738b64892b10644d3848f092a2e941f08b54934f269c5f78491174534ae4b7856712d525662918970912f26a444b82b912b12d96695855096a325cc4b7896b1be212d46898552934f0f845b2849116a1267e4d3899d0aca267a4d3c56d0ace269a69bc15f031d31d62378e208dd702343754b498a1e2d22611c5eb1ce52fae2188dcc967f159c59f4bc59cda2faa5e1c45f1bcd09be2be826e9783159c7164bbf88ba34da5d5c16b1d052dee2b38db496b315947094b0b8a1e36f2395c1710c91113e0b5844e8aaf155c63a47278486308a310c621008d1c5618b83f08d971714225463582421162319c1210c47115c2eb82de8c4301641b34617874a091c03343378ba20b620f0c1211d1d022614082a6809f385c323404d8a2a15d46cf404b800e070a009c08d1aa20c62008c19903c1003e2b684cc801700745e0801b175600645bd801716160cac19a8337177e2f0c5e2800b003600645bd8bab002e2c2c0f482a100be003c39382a505de00745e08335066e139c366872a801f006c00c8b7b175600745e0801716160cd419b832b177e038c5e18bc50e2a0a94177800f09ce3aa474b400f978a00645bd801b1756005c5858bbf0017002c5ac83ef0da9002e15080e303d20224005804d0022013c02580130c42003a026c00b03d218d431986170c46004c02686ca9d5300745e0801b1756139c5e384df00322dec00b8b0b066a0cdc1958bbf01c62f0c5e287150862006c00c82a5063214ec62c471585421c5421886d49d4f175c1554ea584f60b6a609c1f318253a8e1d28ea182e2121a5cac9ff05ce20da59fc3111b692cee17582ed11d52b9659d8b3f17291f2e3e584630efd03b60768ae49d3f021404084ae9d3b149428c852f15953a6e34886950d561c3426785bf0c192fe62f984bd0a0107465fc81d09cd707e403ec07d04d900865fc8b2d00422cba5fcce6b17f110262fa840905553a66298852f11a13a5e366871e889f02742274e9580e60112749c08d01ee0312748c19b03813a3e1e984569d1b05ac6c84e8b8bb23a2626280088c3f) (ReplayFast.packedGroup 6 0xc245a8898705d6211441c8bbf107a14a46c586909b7b3ae44b74c7f9da631fc66a83510e4a3b4c62f83f30832002404a8b511ac63a3a6dac20b062633541fb4c7f8c22044476983510012023c1f98419148a293452d8a3b177e14a463f46079e5e04aa147c3d308ae0a3c73986069b171aac7154bef8bb617744d0460787a6115c1478d0706ba38846de8e2d022207fc6c5808f07ee0c4c3038db50bc20a945f74d8b87a6115c1478d8a8c0f0d447368b50851f0b5c14789828aa3109c6fa428f8036006415281a58e6a04063b282b50e8d03d60d28c5f051e01042a88f2f0c0e04bc0a98151018e040407a84149e6331ec39c4a0985c62822303c0070c0d3cbe031836c9e5b0914792c16905fd3c7e3478d3c9e2f0b8c5054f15857e22b2785cf0b12cd3c4652d8f151475154614781a51da6082c7888f171e4a15443098f1f1e430b043d946c9856a26da2a8cf251e423c441058ed303fe0d443098f1f1e561b242a882c10f7d3cae16087b49e530ad44dc4f279a2228da792ca331e4207fc1a88a3f0d92154452e4f219e4228ba791c2c10f793c867888a5b04160104769835114762d9452282c10f7a3c7e0c28da11e3b02bc0044f1b87d20f7c1f14f17834a3c5c1474f198c222902688c5671a213c4e1e684731dd21a4434786850d46106c7894f17841634ca78acb6514893c4e24c83e502e602846d04f11841607fc699896f12ce25941a886c90aa225c2787c1b90a811b261e6804106a21b1436486850d2a343c088815301420f9c1848eb49e1b05fc0334f0b96ca25a2781c1d70a093bce0c180c69a6701043088d331da7017c1b64eb59cb63ab61c9836c9a670db4004805900c604740a98151015e0642693c6e70dde1a0c3548d26997718444ca4b65879a3ba4348868f0d0a1a8c6934ac18d2a1c343044aa79b6a3ab24f7c95b022620324f6c4210bf521d62f8840c8d971a2435a45bd873e0db22ddc6cb0b7616f42a9871d08951b2e3708d5b0d1a1b2a147c1a5051e21960cd8607843e17f6032836c851f06940ff83511d6a0a3c303876d0f0a20442fe82eb1d7220e42a883cd0d8a1084780473f879a10747748f010d2117f640885fd12de15442f286c50dd21a144b383cd0e7e25b425e84211de520466ac89728f0b3b4c4b846079d6a07fc1a88f0d0bc2181c3c28b65145d1e162f081ff06a2204454f46079e1a17841038eb5034a0a3c781820b03fe0d44788886516ca317c1a8860710ea12f44f68a3b079a2314373868307ca1e142f88433082a06e44f749ed98be3c2a43acf0b14760f3443a86e70d060f94055884090eb21b452946078bca181c2108875079a27b41f280ab197621aa4f6c4210d121bbc462c52f1be121d621084bd10c602ac2978df10dce1a0c2f883e50a02142c1e585370bb20a040ee4607918a0f344f68aa707ca02ac435887508e6181a553c6810d121a343778ee910da2afa4f6c419083a27b2462c863154a2abc055841d158221b628b8e3290cb3c0c62f835114b2219443684bd084228f41e688c50dce1a0c1f283e3015602a4184878709ba17c42198f0f082927be28580d503b923166f8850d056a2fe44e1486d8bc228f439f8a5490cb2314055886d10ca10742398ee9079a1a4434786e90d0a1a8c6f883e313d30cec24b48c58bc223144f483cd08420f9434086890d1a1bbc7748df10a1a0ad45fc89ee93d32a9c20e89e915831b9c32a868315630f942e4829493d337c428682b517f227a2462c8c5079a1cfc560841d1a663ba2462caa7156210742aa86c50dd237c428f81b911893c462f081ff06a229745b28a5a9e1f142c06a853703b93be62e985cd08191cfe2f585830aaa3be436082ef0e7d3be61e684b70bd6155436286c90d7a1a541388ef91a1d3c361a881ff1d6a269c4b78b6512e13c1e29785fa9de717ec1f1850d061213725cac57f0a2e1b325afc167012a04aa4aec2b513851ce62e38294851f3ad40d28c5f03fe0d447838f0d0e7217845ca895d0bc22d7c5b28839051e20f25cac5e1172a356617588448e7315944d387390aa215f436286c10e1625cc2f2860b05de25ac4b38d59096a0f340888ef29e1b25c44218b5f85d62d7a783ca5912de28bc75c8f07149a3ae42f0856d0a4637d4785c419084a3c2620a87bd056a03544e04f078bc22e8c5678ab710f20f3405586d90d0a3c1618783e69e070e7c2cc428f8aa2179425a83cd0d8a0a3c35e4f018d0a0a4c1f249ed884a1f7c15a841501aa27b277fcef5156d3bf677483cd083a34ca77dc2ef1df3044416d4d419db60c020a1cd4102853bde259850f0ada377a69ac41b1a6a3ba277acc271dd13bce35e827105b53bc60e78eef8d9e1682776c5eb0afe1822775c2f705513b4e17588429d6b3ad47694ee9879a1112773c3cd088a107463fcc7f1be13b9600482891dc70f642ec4eb5873e0eec1158eb483a3105c20680d1086d00860e880209dbf0f3476f8d0e9dbb25cc44985331db93b862228edf99020f8a75aceb5045a0e2276ec96712ca25a44b9896d08e6106c2c1861e9db70f6406b8d629db3160c3664ed7861e35bc3734eb59d6a0c6276aced515893b4e0d2836c82c33b4c10380671c46058473782da9dab11cc55b4ed3877e0e22768c2b911693b3e26e85b107113b3663f8c9a9d971a343504ebb98f61a4239cc76d0e71))) (q (q (ReplayFast.packedGroup 6 0x37d27d2cda30c153e8e17782d89f4310846fa4f9f84ca0974033408998e202227cec52917813e6e23685df0c223dec4b5897312d210742948f3a9f3303547cbc1d70bea0aaa7cac2b5138d3e4e15a88f29f233dfc41f4f5d8ad23d727c7c92515023e362b58f8b8dbe1b047bf4f898a6a14142db8bf918253e1e15a88f09f0b044422b4f838bbe1cec14a85c90bf20f927c0c41d121908a611485b69eff12dc2c1854c9efb15ac2b488de9ef70bb446e4f5d8bbe3d727bcc2e9121138963558e249eef09cc14a4f758be6022253dca7b0aea15cc4904a7b928615dc53d4f739b72210260ecc1d044d3ade01b86f70cfe0dd2424c4dd0a7606fa229c4531092188c09086111d6e3dae7b98a289d6f11942368f6a9093114c6dc88491d6e3dce23488369ee3006420b4eb7909218441058f410ed60022424c45308da11946dc8f6a908f212475b884708ce215275bc46908de2982424c46b08ca11b44244d2b9a563ada797c85f08de29aa75bca1708de20da695c46b08da20d25abcf6706012d3651986c98d922592229cd2b145e3adc7978d2b169a1db44b28a331e5e3d9c2298f39142e15a43088b569edf12d47124b578bc23dbc6fa82b5136e0afc45581b9145614445ab8a2c9edf106419b4f6d8cb20a527b5c61110750cde70b83369a5718446954f698ad23d862b38a1c9a573d846958969149206e4737c2bf115d25ee2b4856712f50cde737840d06020cda7b0c4891a563d840dc8ebf9d7e25ba7b0ceb71e5e122469581b91ec22114761880c9ecf015c12d8f65808a08c2229c5d708a60b7a7b0cb4d1a5606e42ef8eb71e723d845128973117215a405582eb0dee1a241eb8f650832385c15889c49ecb0c2c1f44f618372177c20e8f6101560bac7a285690dee0afc16082b50d12226c3c583e5079635927b0c1b911263d847b1c2b912a93d8620e82811ec20b7c38484530dd22d5c6f8851f12d93d862f2828105be0b6422982ef16ae182c7afc58312d934ae75b8f2f1a56291441d8f610bbe25a45208f5f14353d862b4856714e934ae75b8f2f1a56296c6de88410bbe25bc5268a21015615cc18886f70d123b1a695ceb71e5e34ac4228f4b0bbe294451289731ebf0bac7aec6df1eb71acc59f4f4b8ad2159c53f4e1d80f20112695c41d169a3adc79783510c46114c6958f4b1e9a20f441a84b506223d642958e1d0fe53d667408f57984237c27a6c5690ace212a7a5c5df1e7202ac1758f4d1eae3d2c2b486f71d061a241888ec69eaf188c2298b569ea31a241f44f4d8c460bac229841d0bbe0d447a98f511e9a15a46fa8e83056a14444df4f4d943a3d3450f4f51850238ba695cf511e720d444b58d2b12c60c445ab89550572224c70ec261046200d459f8e1d06e93d5613085b696af17cc2068b57082d3d4620e8f509ea7067c2644f5192d634ac4b1896d062214447a7cd6f1be53d362c18e349e970ad44da4f498572224a7a3cd631c2e2d5e06a8436969b3adc7a34b39969a2d5c09a8b389e8f082c7a08ec09e8b0afc4544f43897a14d46aa4f4187b6049c22b4f3f87260d9a79ec5f10a013ce61cd83669e5f048422b862307b6082c760cc5706cd3ade07a86330925384e187883c9a83317c6a0836c99cb04ac672449389263cbc7094e6f9cde0b6416e85d102ce105a74bc28105ee0b62737c16902da39bc16f4e1381ea124c70982dd05be0a042fe83009c2703d42498c5f02560a241b682d91a8301946a04b6785b212560b4812a892703d43118127092a184431e8759132a188c09381250c7a384c308819300ba3adc5b3849305b210dc1808e611c5118f60d98008892b03d43118125024e0d7430884950c7a1db451787550bc2334479b8009046206741bd82d9049a16dc286873b145518f607a8623024a114c31e8019003a01745b382d91ac60c0269bc26103852d9e311801d0032114c737499586f616d4118463d81ea0d7431181250c221254093811119a23cdc00482310356067401a82d905ea3afc31e8b668e7712d42b3871398a2133a31ec63d0ace3b0224ac96501ea0d74311896f024a049c22984951d2e334479b8009046206741bd82d905de09342db8c4d12d214344b9841d0d9a160c2f8896c892b03d4311896f134e049c24a89950e76266c25a856700121b7c0d586b3112a14ac267449581ea188c0938495000a00640c98712892b03d41ae8623024e049479c82d9134e334479b823100ae0934064837d06f634dc2db84950a1a3cee6958df512e53ce61438735001138d625a85671c693cde6688da700cd23361bc839307e20f4c1b6404f809e1052432c5330a3a2332147c28f10ca3cd61478ed3041631fc0208eb91d5e3ad2799c2c10f6d3ae660683f31c4302dc00441618082082c7698c0d040e317c7108eaf1cb60e4c1df8067023205840a84eaf87de002408e81529b17082c7698c0d06260fc41038d8a9ce714a46f84e2187e21054009800898ff31fc1058207051e38825a8c1ff16a1334e0598cd29c433b4c71080089cdb3abc41e4d8b9da6317c2188e210186362a710cc5f05123b6c1b682db1b3b018c1804d8b80120a2404f8edb1b3a0b6a1e4c499079217ea63fc20b051e3b4c606828f1da6082c66a842f18fe184a66accd507e531fe147820b1da607fc3088db518fe33546de860102220d441f983f70832) (ReplayFast.packedGroup 6 0x3c4622980f5154a3c441b54aa588be11945524f1188a60d4407a8711108201047884ecd88360c3c1f14d3381420a52430c45f08ca218207ac61108a603d46998c5f06da0e7c1b583bb1f123b34785c45f08ca28d2766c3511e1628fc7668a489e170d4478585df1e262434174856b16c71b7c3608f7f1485155625b83cd0bbe1a3c0e786db1a1e2d8c2aa4f138bbe151c759c90b05d215ac36f86c11d65161617785849e17259c4b48ee908e63c2c34a89a50e1a3502785cee908e61a543868f5f1cbd3bd637b8c250d120a441f24d339a6603d2766cee908e61a543868a571a83160c2f586089a671c442298ecd1a82117c5368d3310c135062298d409d9b114c2328d409d673dfc51c4d4189260daa69ac3cd1aed124e24984531a6706cc6994ce5856a23da613c2b511e9172e1888d6e8a8f0f3422f85e50bbe3ba42398efd0e7e1a54148870d0a8e172a59cc1d71ee9268e1778d410d7911d6174873a81eb03d438885df08a60d4423a89a308be309c48b8a4905d22ce2613c3cd08be177c2f28ce50ace12d439f890d05d23c9c1488c248e7f117c2ef8ee90e7e309a672c45f0bbe29044878ee90e7e15ac61349a38bbe242c51f8a35146e0ba42b585e508ca12d479386d90d560a441ef8c2488eb34d44b388dd12d625cc39b873312d217947748473083a3bf434986950d1e1b0438686a31a2211d464c8499092e0804074806d0c4d03d62298ce5134603d4524845306a2294451f8ee9167f3acc34840f588a62cfc07a845f146903d659f849301ea38441308e6e9a8309c416c4b3f88a60d44232849301ea01047088b6504c23c524d1c35106d20e4c1cf89a31492294451f8ee90d221aac59f8a24934729b46a08a35079a29044d18a1a9a83177c20e8d410e7e3ba434a8f690ded350651b84b514320c447ac850d0a5616dc13088ac99cb114c1a8836b1a6a124c67289931e26266a69ac45f08ca262a672c45306a2124c0208f0a94db117c235846514d9268e210831107c63d6c343471188a61c446724999932226a44cc89a308363b347744ce588da0d44308896f0156339455b8d351589339652280ab08da3bf451d4b6383fe33924c6c11105b91c4623681311f96124c4c682eb0bbe114c62f83510e222d8c1b683bb073e3e2430889170ad61b8434686b91efe2b0c7748ab296c71c4423681311f96124c4c684530c220d4417580ab08da177c6a0856716c61b6437081ff18f61a3414a827105be04446878a3e9a83177c55e8947155a2ce62b58ef48e23114c2de845318be11b44c680ab05d63f2c09884931e4e1c441b6806500b2018c1dd8f890c223ecc098818f015624442c18b39043232ec1448d4105b12ce609880070192010c0958b389e4f177c7c1471186a21c4274bc28105be3a5c095493b8ad6243a388c2eb015611b42ef86111d060a0449d856b0dc21a3438881ff05be04446878a368e2311b42ef82eb0dc21ae405581310e223bf4793493b92663bf449d4fcb88a60daa7e4c2bf116126364c6897299cb044413882de931b11b409885df08a626342b3836b09263dec36c86ab1f3932ee0958ce4931b11b409885df08a6317c1a8836b09263dec65d86e10d1a1ae44c6836d07760e7c7c486111efe263c7748996997715ac46e498d931a3ba465d4ce599ca0b727e3c5790b6d3f163628fc38d56367a7e0c1ff1a213d467a886b49f730bdc6d54f5d88d61b7a6a9c46b1eb92cee15a88ee952f119441348e58ace15ac472445388a62cec54b8fb1106d2a5e54b8b3b1e8228cc4b28755057e354c4554a978c22114c59d8fb905d62a5c2348a289f7b0ad44eb4a9792122a5c5198a2f0bc23ef42fc873a9f7b109c5474a978bc23ef454b8aa11f7f15d47d34fbd946617842b58df51f7714a45154fb992ca2cee3088b3a9bb7073c7bf4b3b9f72114c7d88f411676177c1a8883b1082200439184650ad60ba436f86c11efe0f5c6ed883e9f732cec229880d1f63048422b8faf8bae319259dc61116753dce1408b518be60aaa59dcb511492114c5a88b3b1ee602ac2368fb10bbe296c2b5841b1f5d3ec622989169ee72d444b94ddb8be2324a5a8c45316a211b47d882eb01563dcc6ed8a451f6715ac2108fb29bb7107415a8fb30ad6376c4e04fb38bbe3eba7b9c2b511de376e1408f731bb53ec62298f4116a211b42ef873511ba25bc4b48f7b0ad610746fa85331aa6224a7ccc5d509b9376e1eb8e170bea376c6254f73886e0f5c7148e138bea376a5a8c61116a135de2ef8d7696a32d447cc845314b629442ef83511c2618cc0ff8a49122e25cc23282e916c5384e52885670bbe206c40382e91076119436f86b31c262dea5a8cf991ee618445a88f9908a636e47d88fb31f6f0ba44004fb38bbe3ecc7dac46510753ece294873a9f6336e441e4b519f320d44308880d12d218cc20e8b509f3701dc2db4ef3807a054477981529f33114c7cd8f9914b6293405582eb08da177c3088a45122610742ba8faf8db231ec3428ab09f5b17d406a84109f33114c7cd8f9914a20bac2ef846d0ace3eae36c8eb38d563aca7ccc4531f360d4405582eb08da177c7cc8f831d053e6605582eb08da177c1408f991f07159c36c8c7b0d0a3e0a7ccc2eb08da177c487856b0dbe0afc16086c111621ee47bf8f991495306e06a8c1a9f53177c2108fa78a52)) (q (ReplayFast.packedGroup 6 0x1d9431e46438c860d4418981e110c2178411489171f1a295a321c1e11f9918e67db8a4882830a8c07a8f4103c2050431c83130c86184415f881708d21c8c32687f2902f0c4c3ac88af0c9b14ec69f464387a60c4c1f88419045207842ff83510c22190c23488170c9a326a321c9970c8619366ed86e68c7303d40f0861112f5050615180f5028218e465c864d03c232e4430831304520f4c1f884191e82176c37086b906a237d47bf850d0eba13742e68c9299730c4c11483d307e210640f085db1e821cd44b6863d133232e464d46439936265a31cc2a301ea0504189822907a60fdc05083f10832078422b81110c0215ac321864d10021844488890d19361b9c31c813f056a05dc4778e290f2119367a081b90c7a0afc39446439e821cd431e88dc8c77190c1c44229897a14d426e41418bb60a8c07a81e106a23ce40a08229101a18ec43083670dc20e4c1cf86b91f123e4231dcf411d8108a62b48834828303d41e98f4108ae3ce42ed82a302220d4478c82eb1e763b041b38393073e1bdc3708f890c761ae41148d73014205047bf8a1f006e2442114c2eb0bb61b7c32686e10d7210647bf8df5143e2444286803704513cee7a085690ad63b044834f1981ea0f4c0f08f4108ae176c15181111e323cec76089989eb3106464d4f3b86a21bdc31d867f1fa23b060d98ec09e3315a44b142a381ea078478c82a310893cde3088f5285473c6415184691eb10a8e07a81e105463c644b98f37108a07841e985670c2221842f08a49122e1b6423a86ab16f60c2419f833b07e236b40bb84310f813cde5288f1981ea0f4c0f08f3b0bfe3cdc78c883d096a14a426786b30dda37c415a82c10832207c7d6877c9e33184407a8f3b0bfe3cdc1e984691e3212d415a82c10a5226ec3db84cf0d661bb46f884191f593f6e16087b89faf17c42ec4f3781ea078479b4f3b854603d479d81e110c224ec7eb81e110c2176c1e986d90d563f541f88fd986122dea7ebcf190bb61b6437484271936292c6fa8e830a660b0445887b903ae03547b9493b8ace24ea7eac5db08323e9a7e7c6f7006e18ec33f8fce9e770a8c07a81e113323cec30889689fa70aec4aa4f3b92d614a42ed84271e753f464b188dd006e3f3e1ba8141199f0c2405083f6854703d40f08ccf05463f367ac8fb788d221127acc611149134ce4cd846910350a8e66782a306ba03d41e98457024a07841a8828f132a25cc2f08a51108a1d941758d32999f03d47a081e1199e3cdc7db84691eb13ede3088759001206ac7374f378c2220342348968999f0a8c1ae80f507a6115c0928f4103c20a3c79b8ccf1eb31c8c00481ab1d85333e4ca82eb1eb2176c1a88e350af2160c4bc82630b663344667801d0a0a1d727b3c2811ec70bd416c4f598eb600240d58fc89e6f0d7439a80091e6e0a1c0d582d911260bd47b14d3399a238d42bc89798b6e143439d42a381ea18441e98f4103c20d444bc85e105463d2c7a98a51108a0bac36c8e3518f61aac2c18a5716f62d5c18489c507ee09cc6994f539ea62144233886e9ea711bc2348a789df73dfc5614b5785020f4c2f985d906ce131462b42a392f203d430881e1054625ec07a81e11d060f4c22b812516c20d442f08f3905d638d439285790b0607fc7b38b5705b217442ea828705221c42712c39f0b6d0a8e30881e1054625ee2488a1b08de20ea248c46708d220d2151c35103c20a042f086111e820f4c4bd82a30eb2261c71a8583124e290a151c1e11e820d4479c897b05020f4c15187231df61cf4493883e854707847a0897b1ed20a042f08f3907a6115c088835105d61bdc71a87250c7615e40ff82d905de32a42488df50a1a389428282a31ac538967a98e30892310642488d73014204fa4bdcf69050217841e983510eb620f417586e10d723dfc4938a4a92f325cc07a81e112f63ce41e98457024a0d447ac896312d625544bc8e251ece2d5c16c85d10baa0a1c148839f06cd389625a835103fe344471286c492f312d42f2896d1ebe3dfc3618511053a1b1435884ea901f203c4bc846f1029203e2338469101d3d6614080f51e723d041e983510e6a25ac77d873d124e25b277dc4191c2d249e2f98e8a90ab11cc3488709177e114e77d8c9881eb03d42298a2e8d87160c7bf86c31b81214e493845d1251124e249845d08c62152249ca8908d2214a229c0f508a60d447ac8611144e28a422e84731f6e3ab424985bd121228b47e5c56b1e4d3ede62f835106d2285c1c9839f0ad23e247938a2c8b7b317c2de8f889f0715a47934f598c223d627adc30105b13d6607a8f5908a60d447ad8567096a289c5198a2908e63c9c5168fb30af23e0a634cc691be13ece2a686c31cbd3e0e07a845318be0ad415f89b7115614e47814f7580ca018c004830105120b627adc0f514551cf62b38f7f0a221cf27acc0f512c93c9e7bf86c31a813c462ba867a9dfb0c3c6fecaa51c552d961878bc1154b37f435a49999ef62032430c2eb1f6d1cfe23688608e230ad44df42918a02142c29c81dc81eb184407a871108a63c4462f873f06d60db41dd839f154a0d444208a3b1332296c52285e5079a177c1a88ee91dce3bf45b286910a1a0a441be86bd096213724cccf8913311cfe1a88aa5149a28ec4b78a450e7e3c4e2ba89129dff0c44629473f8bbe1cfc4a782e91dfd) (q (ReplayFast.packedGroup 6 0x190e7df89128b0b0ba448642a385d2190a0a0c61102820a8c1b5450b8a16118422e8a788a172aa42338a7285470a8c4b980f502823b4c62f850b0b0a268c606836d041601641dd8e111cb609842d983eb005200824d1c50b0b0a010407a814105463b4c1a88d990ace058472d83091a7e0db4143820b00ca018c16f82d919720c040888d83147e2dec356868d0d7211242398efa82c303d44d181609b070104769835105023ab472d8d3f04161c546c14d9981ea268c0208ed306a22ab455e861908e63cd44ca8e5b1a7e0a1c6268c6705b2178c08882ef1b17183465a8bbe8b0b142c07a82a302820f442c2408981120b626c1cfa31b0516166c285e106a217f45288567096a362c36c86e10d1a28fc2c28a489b1728fc22e8a488bfb3ab476182870bf9361617489169b07360c22e86c31585360e3618ab28e2b17cc26285d88bfb0c4c2fe83f70712052416f4619955a117455e450b81ea0a8c0a083511316142c2b386191e6a35644c585e10dc21a3451f8a4908e611145df85c102222334655461993160d44430872503fe0b844c588610bc2159c36c86ab0cf61a8c7ec898b07e228fc52486190e2935a61808c7c8c3310641d486189ab701dc021450b82820a8c4c580f50a163cd41708a51132e0fdc74b8ed3197706cc75a4c7f8862030a4cbc3131d81262e4098aa908c621ba409c45d08d2219a39ec0f51da636d46c5450b81ea0a8c0a0881714a10a8e0a0836b01ea0a8c0a0861118be0d444c58007050e0db4032806307760e7c285820b1976268c72d8e11061216cc0cc850512ce25ac2b38c7f16f6265c35588548a1705044c5836d073e0eec0318065050e03d41518ed318be0d444098d690ace142c1848c7f1ab625b22a8c5290aa1142e143856706da0e7c031806518be0e2439e8d830b9e174c285896c9b070fdc0a48c7d17e60c042f9896c9ad325ac1b683bb050e0c4c2fe838905be05246b44d5b9d5e12d40ff8c711a2236142824c7f896a3dfc2888d828a17142c4728c711eb51cf61a8873d0d86106417783f9029231f2472c5d30b9e356a409c14113160db40318065000e03d415186110bb60d4440b8999102623944b584b518fd262e07a81411da6262c6cc8041134634fc1c4816182c226526ccc0f502823b4c4c58c0d054618444098f351e76132c2b384b51d820fc420c85291be236643734f3b92d63b4c606831307ee3ad474bc2811d2e023c16f498b81ea0504769898b181a3b4c79d837d1a7d3cee7698e219c420fda79bc14907ed318e16f8c6305b53b0e76985fd1d860db41408f749d8717f41b682df023a315a4c5c0f5054605043088351102e2664409896b0e4a07fc4c58ed31d6b3dd41b6498b86a203d4151899902821844409881711ca25ac39281ff1da6262c1ea8e9693170a044c5841919aa0b7a4c5c9990bb63e9c409c813102a118c4c5481388ba11a44094607856a0b043ce42a382820a8c1b54495875a125a246c48d1436118451a448d88ba119c50c42a3891a03d40a08607092a0a8a759c4b512f1125630884b50ace12542f289798a52109c26785bd984217ea24ac2c1190a1eda151c4b50ace03d430883510b7a300c79a8995107620e41518473057e20fc7d987f30af214e47aa42e18bae0f54170849505bd16f625a856701ea18442ed835110c2300c36c86e10d1a20ec41c83d10b0b11142e4863c891b184407a86070282123475a85851e6a268c70882611f9116162ed83510b0a28dc520890f127611cc17486e119521a341778bbf088a04442e2897905b916162ed83511d5a16f42fe8eb3056a0afc1608ec308e63cdc174856b0b093cde18988830f2214ec78cc0bd1cf116167938ca90b0a26fa761c90d148626ec17485851b8d3ad607a883d102e06e4761448d81ea123460189a3146e11745204c039072117441d49a386263ad2246c5ff06a2268c22e8a371d5a16f41b68a39073e160c7bf8f270d8a123424586e91eb2300a4d1c5ff0bb60d445208a351d5a16f42fe85e5148612dc7bf8f270d861b1421d89a28bfb17f468a4f03850238c2757c4c519720b642e783011ab707642854d3f9d5e3ae265cc007050e3a2c16c85f30601181e0a0860706d531fe65d897983fe356a303c61101ea31fc0a084b50ace0bac2ed8351199e356c37b8e3503fe1a542bc8607132a25e413082bf115e22b42398bbf19520444466c2ef05b9181e17583510bb6333c71a85790ace1b6435584b50262181c1e888cd061200e2466c3890bb60fc420c8df5008614347cd46078ace0bac7ea88cc85c3175c1ea860705c131fe0a0836b026203d465c8611199e31fc69f8ec105823a0c3dc8e9707aa02cc1fb4ec186fa0db4118806500c609840258cba9bb7175416c4d3f82623b4c18981b9036630341fb82b5057e0b0444d878b01663a5a667c46308d228d265cc0f50262184465c8c5f06a2205c49d85db05d61b7c3608f7f0cf61c1c6678e5f148211cc51b4ccf8af2292c52082eb0bb6109c6fa82bf1d06143478188b0997303d40988463146e205e1898ead0e2b0e241b68059008519362378fce8c871b6431ecc7b0d560a54667803887270f4c38a42a38a223f147bf414181ea3d040f082a3028218f479b89731d82178479c835110c20d9c1c9839f1f123e3c2b48f8b14ad18f60a0897301ea05041518f410c86) (ReplayFast.packedGroup 6 0x199608e8c628c7f0a1c14480088937181c24d89c48c4f053c0a980750321161e233845d1391126e15987c0806700cc1e9812108b607841ce83b107ee0fc41ff816118c60a0405b8419190a11c41da80090e960acc38f43b598c6175426e80090a1a01746f88c7d0dca0bbc38143b186260d9a1acc57d1cbd05ee15a88d4806724841d8858700660c244a6817b06b22334313435999720ed20bdca5b197226320b0c28709821762019c9210762161c1e8847107e20ffc0b0894d0c7e13940198359147d00ce272803309360ba4492895106ae09ba019c45d07ee02dc2f2803305d205ec1ab826f12861cbc25e899c8c7f25341d889210b0e29ec4668d8b147d05861d889210b0e0b14522863f09ca058455b894f05d2126a31fca7b14b5161e1898c6f159a30ea1d8c6a7062632e41d844e589ca15a42b5856512450ec63538313129a0ec42c386278bc2361451f855306ae28922c3ca5b07631a9c1898309076a25321acc5870c4e0ba449b857d0762109c1ac46278bc2119c160864d190a1f622c3ca710f8615f41d983598a5e39d46f842e186ae2ffa0bdc653124500ce239845d0bca178409885530dc21bdc655803306ae0d6460886a9084e397c24b8499058215f42c3806d0ed2189a0b0c5e102620584213817b156a24d4174864c82f717942f0847305c20ba437086f71956380c60886a9056a0b040ab8e5f092e08e403682f302f6199431f43b5931a0ed45dd4751896e160c6d28dc0876b117423983b505d2241c1ab83ad084e0dcc6b38496876b11cc22e85e50bc204c42a986e10dee32ac019835706b230443548e5f0b0e109c701849705821d441da8626931b178439e81610db21ba42138ba5132a326c52946a7924232ec353898d10c7218c2b5856512a1263656688cd919a15a42b58924919b253c2bb8a848d4f1a9c65d8a3e8d4f32ec4a6892108ba11cc6c5849b05d21cf43538d3f04de0d5c48346a798de23341d486a30d4e1a840e7861b182224542be86090c1e16842df82ef0a1a153c26e81ff1bb5126e6c5847308ba178436f86e10dee1b04608868d0d52233424d855306ae2a1c2be86090c1e16fc2e082ef0a9e305c0ff898c893711742f086f70d5211cc56b8a850762126c24b841901e20fe405e87ea919b31bc1c383a9092e10641f888cd07f1362e239845d0bc208a45668d850dc2304452d85531a820d5c5404d838ad6159447d47c3885632143e14d3f88e6248c1ab83c117ff0eb45ff4cbd8be6075c25e85370a0532ee490894d0c2629ee5668a7b19732d5c63fc5690ad6241a537c9350aee29ba5abc9130aee288253dcacd045229ec5ab8bbb858232143da4b5788e62d5c174890712222d8e1ab8f2696af11cc22e85e10aa61b841ab8c111a82287a566cc6f070e16c426e85d30baa3cdc6324a7b9d7a14ec3af84dd1347174c2608e20933b002414385d89307130425e8e3c929b253430945178afe145c2d0494d946a24844a68a45121a260c1ab8a1a9307260c4cbca49056a26ea4c1c56b05d217844c18995897a3c0a4c1c48d16c525363ac831318de25342d88f98929b0c4c63785b109ba174c2e68c65023a324a490c921073a2eac243894980c205c463e4921851a24824a1c47304de248c7c18948919b05247d7455388ba1b8434686df0d8211cc5df8445022217142e08553195607fc46649218282184a473c9e108c2272a46ac2c10f45112e088844a81130a04044486395ae15c44a7481980120a1c745464d884e193240bc3ad18e913962728a830aee2532326c52f1be9190e0bb8e0289cb15bc2b8892085c311741704337866e15c42b68942866f2b342ba894c85c332f44a6428f8bce34720a0c61102820cdc1b5416188ce11745374141828225bc0a08a5b01ea0cdc321816105c205042728817051e265c1fb8e97174913960a08a4482c3190c02080f5066e19340a08ed318be058455b8ac5159e11cc22e8f35132a08c472d85ad0b66098469f88d5033214b42828bbb17fa139456941618c86010407a833702823b4c1a885e502c2396c69f828704160b7c16c811105de291451d84731b15190e3268141066e1cf4321481788d21174431473d85d2244a321ca5b0e7a291421386428e7b291422e8a3a8c9b0cdc75680f506263b4c3268e5b05c21cf41fb8e9719750b8676982e104163032326c81707a217f219bc611066d154672c86e6827f05dc09f4337828225bc0a080f503c236f42a88f411032193452d8f3907a63d040f088e708320d9c0328c5704160cda473c841148a17842348a4d144215cc6fa82b50a2227045ab8a5290d70b5c153464d8282296c1a880f502820f4c0f08457022215446de85e11e82206453d864d1e7221ac20c842b1e1121ae1a880f502820f4c0f08457022215446de85e11e82206453d864d1b7a3662326ca7710d6193449f48198ebe00240d98c7f061217846de8a45108228844898491075a386a2a8c14101ea0f4c0f084570ebe36f41ae8f41197229146c1837d00120a1c4c189a311ce26744d4881917de15d4234855093471d7c6de83d3134610646b980c301ba36d4757c5f11d1536d66258a5b08323c226ccc64308d22102321c6431499260e0928cd1130608c2321c5e10c85360e07a81e11e8231fe1e98c7e99730f4c1898c7f87ee31fc1f849a38bc221042348a5b149a))))) (q (q (q (ReplayFast.packedGroup 6 0x15f4603852f0a322aca4bac3cd08e624fc348868f0dd21a14351841b10920f8c24b83b3067637c454349218142321a47cc27b18c9225e3468446909311cc3b947c381420a623bbc28d07691dce18583ad0836322473f471f8d221a1473f4701861239fa352c465144d19fe1ab8a168cfb0484380463785be362416d454b8242152a2a9c257115d152e1408c648a8f15f42f686088a1719ec3838608876b0ed400081211f6231942eb84bb88b612e61ce8366887f145c6d8886c86eb1bb435f84ea82b7242c51c8dc70b0612dc6d2402f94da2122000c001076a00cc4b48d8b02b6259c38f892112c60f3418583ad005e39fc1ab8683131a34f20adc00100662592051cf1f0889000628583b5000100be18583ad07c60dcc33e8686800300cc2a38a6d000200bc17480a31272253c49283cd06ae106c1858ee081470ba461380a3079a10742398f010d4a1252051c2e91f0d00be2f0802f119a1bdc34480a314e6106c18583ad07d236b470c80a102e600d40aa40a38bc21b8460886f70d2a24fc051841b061634d2051c5e1150a274c2a985ed08e609cc21f854b0c1100be01782b5014615dc2b488f88147273c2b588f0805f0ad44dc85e10dee1aa420e8d351bea11cc4f440018066151c098891d00020ba46728940800329b42f082c50dee19fc34486950f8627c453c87770ee62d5c5548ac5112e09cc18585ed185230941ab83751b32056c25d84b9001a028c017863700011f0e3e18a6d0bc21bdc34482b5139627843ecc30b1cfd151e2a387d913aa0ad454647d992321f641748f9312611f662f0897515421f6453549758bc23e5415a87d913b5246648c85770ad224b248cca670ad624622a3cfbd1529142e019850b1b160a041da854712d2259c4ba869112de258c1ab8ee892eb1a1473f830b12c5151e019897512fe26144c0835708e60eb44bb85fc8a170ed42a3850a94df0f3460b489794f22d5c5548c191589142e0198a6f0a1623342f082811b0a2a2444b8e031599386e0a7815300ea011a701c6f70d2a044449f8a3e9bab03541574897919a178437b869505020b7c16c811105de24fc53988970616106c70983cb1aed2a2628588cd0bc21bdc34a803314f22d5c5548ac512ee3062537c8cd0bc22a3454a8aa1126229ac17487d894c30f3460c4a5f86162862424c84908ce117452f484994c2118454445478bc20a041da803310920c245378a6d0a8e375428685f91aae319470981111c06386c48d8e7f1c43320449f4e1b8cf634d43738c9b1471380e536891d1a6a28d26eaca6d1baa10746f88df50dce39ec48d4dd5923a3e8253bc5c11aed29be2f083b500663de45148a2f144e242450b83570ad6154a2a3c2e90b0a1cf4483890b06ae151a48dca6f0ad215ac48d493f879a375248ec93f0ad215ac48e493f94ee15dc49f48499092184a6ddc4c10d4d212614088490b9a13043538c6f8032006c1554849850221240d781990bea0b0464e8c6e9b6b36144b94cbf88462ffa63ecf4912a92eee2b88d1c96c70a1c16c4ab7883627c244bc5e1156e24e455982e91b8d1f0e15a841d1a090ed61da87c316c631942eb85d1112d2d8e2ea84c118c5264e232845f155126462138a288f870b6c16e82870f85225e2ec82d30c7e016c02e8ce6876b184c0908119023a2eec1da8bab090e01941cb83a518ae0e142db81af197d0ed630989910232048401983b513262d8c2e885f505b20c0402e86a7035e225a5abcaa9079a2a521dac613006603d45ab8bbb1322046409085cf0ba6175c16c83b51b5e1a9c0d7819918fa0e141dd83bf0b56019c28182f5112d36665548a9508be0f9a6c5cd8b1336106c4c44d8b884e10844c04d058842275a63ec5d70b9e184c01e837f0dc634142db86490556101401043b58c262eec2eb85d30b9e0484019843707f60ff463e83850b6a16ac79e8d8b035e0ed26c5c1bf03320aac44bcd671dba225a6b3ccbb1a7f271415888b899770afc15a889a98fb05240a38105002e1b8c0d786a698df1f0461dc2bf0f152ffe3f1841b0fad2eee30984db16ad2d8e08e81611c7a3dc43534b5796ae264416f85d5050e21225abc033024204645ab848717560e5c1c04b57823a03d41c085b109ba174c2e68e7119252b360cd8c62956b36ec6f84a7b857e22aa538c4651d8d26a622f8ede934718fc16c499d88ba2a323e1c7c30d4d265600c80170215264668a805d04221a9a1dac6a7002e006c0fe403392860ed401983d303c2048422d839d076100ce3098033076a0c4c1e88c8512d2264c4c8842708521e6a4c8c99112d1264e73085f1189a1a9a4c8c963075a26444d488cd132626942398b6293231c7c4c884970d4a1ba464d896c932311cc4b3498d88e626424bbc11118c925362ed867a8e8712dc2bd854e8bfb117424b8ecb08910ed601985fd07a6078409083f107ee11c420c80b701820ffc0b08c630c7e0ed43a1494384f6235606082988bfb184c01983d107ee030411485fd1286212426e850d050e0f441fb80c107e2106446a897292870f441fb80b70982268c62b893580b6121c73848d59be21b9c0e7892112da25bc25b85831b4a2352490cf7d16ad23564b68ed912dd17f62fe8acc8fb30d5c2a947c380ba08623b4c17302a9189e31382db0e5f058c0a7471f88ce11744bb47038c7e0b6a353c63f0012) (ReplayFast.packedGroup 6 0x235646a826f865e056c000867104de126c49d85f50bb6243c4b58a3705d2179423989e9195523064608a3684df28ac1378a3690d70a0413d849b9d0625aa197c15b000229420adc49b065e056c140899689370cbc0ad827b12d10cbe0ad849b10d60cbc1408ba4865f21ac197849b02b60a044fd82b3190a1faa197c86b02b60a04197849b174921ae0ad849b04f625ba3b5c2e91eda2dea151c5dd0545126e537849a8893153438e844889370cbc642815b0502126c0ad827b12e5056e4358c85125a1dac0ad8f32925b056c524486b82b629142b3832f0ed6056c435828d0b0a28a451a845f1f5121ae3b5828d10d51dae0ad876b12d123061e98121123217d44ba476b91aa056c3b58a4490d72a0c4ba476b8ed6056c4b4478d85720b0c3d1476b925a21ac0ad86651b2a23043c684210ed61c12460c2c30f6d1e3646084250f1922763c682bb113924b6536886b82b6266c46a832e84671724223415b8466056c4358a8b08e61174489873d0aea0ad44968ca913820bbc6a54a8b90d629be2b385e51d6524b6654849b05de24b24c0c57d1301114e1e686e70dca1a3c6088453088d273e0ff81cf123914ae2b389ce846721ac213852b12de08cc0ad886b0a5611cc4bc85f514de27a464c4a6f8e121ba47394979990a1a967e98796846721ac29582330dce39ca119c9650d5e3e72037c23300de09620adc86b14de17d40ad83d11232048448585e50aea38c4258897882b729bc435852b1506259c48582e90aea177435285f50dbe1b0415f82c11476056c4568c1b0f692a0e332812107ae36e416d8c6308b6121424182f5000a0d9c77980668d4f1c543534a6f90d614ac39d8975824229bc6dc486b865e0f44541845d13e214ac2ee8a8b0bea24644b98d850dee1a544ba8c7110d52a2e1978c850a562a2624d897295070cbc54483d10bea2a0c48c463d8bba1c1c384863d0db52a26541832f0c6e25240f08a3e9507048451f4a6f890a18da295c8d5065e29bc2954a818ace2612537c67104de28ec20e8a6d8bca159c29489848a5714ac517492d8bea0222295c32f084e24b42f289850a561d544558a67981e0a624f4c2ef011123e6180824d04921412197c00114a20cbc52446bd84e617b435e432f94b628cc4f8832f1b6a17742328faa8cff17d464e432f949228cc4f4832f147e325423988f902220c3c33f49f18aea159c4a749e99466271452d832f13d23a940888465147e2cfc49f49e9865e09ec1778c65022228fc2328473127e32d464849d3967623724c0c52304451cee7948966844715d42ee873b0446260436749cf8a56261230ac6150bf524b62ba8567125926162fd86e713031abc6f5467f947e19fc3e0497f80a21a6423b4665800e19922c2c58512d118f61e5863c92ef0a24631497588e6117416c82df05de044465585c1182d088e25a85a30446360448e4337866e15942b585671289214e23288528e831d0448ec4b50a9d246e174890e92332e9c63148c598a238aa35bc2e91caa089c32786b68eef119422e8a8a8e03106c1878e7e8d971b7c25a8ddc8cff107c2fe4671824231922f7c4b70bde15ec0e684ea8c5f343c38e854c8bfb1c7c53745558242189a1e7c41b1df90ed62ee873a86ef1b2c26a435588e231121a9c3111bf90d3620884130742121a000c3b500020cbe09088f882630d445ac40e780c60f0a066c2b90f3902b617781ff1a2d028e22e80a28067095c2d14001806600043ac80e6806702b400080330eaa039a056c001015a28ec1378a5a815b00040568613019a1d5c073c27b18ca047461540cd88e609bc073856b0836033429a85b1129617ac6a087070d0615540988e7e84df11cc1e6846504f6107413786910e1224fc64c811105de3a92137c68512e9039e239841b019a14d42d880e714ad04c61a883090701039e6a08f270e0e0d4434187010701033620d847308ca09ec6328111127e1a4434786850d4639fc24b8309067a0ea426e832f1b7502b601980ad145202b451a8a45015a033450d850d061629242108e7d1be10336000827b015a24746328111023a286c1ab830b14c226a434984210d82260477d40ad8066000413d85fd015a24645138a2f0cfe11cc286826f1e4e03342138df10dd22152066ca9d0a6a2a8a056c5fd0a1a00cc017800104f602b451d841b08e623143738df10ee62a12056c5fd0a1a00cc01780010eee25dc48d827b1432106c098830b075a28fc6f886e70dda1b94377866f0d06073c3398c110d520dcc1bb83e307d21d441a7834d093a0d541a983cf001a039c06680ad0c5e19c24bbc5fd006600bc000850d04f611cc20d8773118a1b9c6f88a24918b1a3c4bb893e8bfb00cc000827b18ca044408e88c51232289c5178a1708e60d5c1d68f270bfa109c4c08a9c918b00cc000827b18ca044401788c5083628ec1e68e2104f625d63e183e4918b0004462891b083609ec632811d1302000413d8a3f1472326c37386e5039e30443a848c58066000413d8c65023a231408883cd005e11cc49f86910d2a1a3c37486850e1a1a8c6a0841b10920f8c24b8309067608a46f88a80918b09ec6328111005e25d451d841b08e624fc348868f0dd21a8c24b83ad150a23145414975805e09ec632811112ea2864017827b18ca04444ba897f130312f47338c2a92ff0eb41e08595147a)) (q (ReplayFast.packedGroup 6 0x26fa659cf5f12dd152e2a589689953051c04a8104829b045c057817f0299309e2fa83d912870a142ec44f789ee16240c3820d0412078425f8c270b4e16ac26e81b9037a08b437e81df12863ae400b802092870fbc0aa815302be3c9409780951285309e25f8c271aa9212601788491491322615f8c7d8a3a22ca614c15502a605fc0974c278b4e13da612c0d5186a1052157cea3090e05bc15744f7837213da60dc0410709306606a82a4974f385c2fa85d7054d2e966b28436956f2adc4ef4b8d932228cc20d8a48932310844c84b8b830a12ba4fbc5eb13ed21264f48848857b25cc45c82bd0f812cfe4e288b916770adc3e04b0f93fe0bc44db4b0581b2358a4f4ca3f08e6292227bc187041a08240f081bd045a27a427b4a8b961e07c40f781eb160927a61dc8a8b0b36077c0318d2f054a02344f44adb8122024c2ec4a8b8be602624f4c153012a0a924e9c05900c606420c1c1831e1902661428e13013a026404982a919ee053227bc18703c206f4106820913d213dc0048e430be60ee227bc1bd09ee274c0044a83854e32cc17f49e9830e08341048c570b3525264da89b70ee626e20c3c1e1097e158c1cf81b9037a06cc0c385890b1a077c4a483650b5a08c44e9803b0012019c08f83db090a115a4e9c7d3077125e63b2872905721d1a4a4c5ad1c21061e0c3861292870a941dc4849944a28fc3b98a328c470b0461d454b9cde292223ec96912ce258c4248964830f12fc2b1839f03c218440dc81b3030e181c31183650a9617cc2c98e4308f9152e308839f06ca152c2cd805d0012047c22b849f1d723552311c4bf0ac60e7c30881e10372061c30381b30c46166c27b87d308fa0d9246acadb1af91f4e00c805b05fe0a9223ecd23001211f408f803b02a111f6033811b08fa002438ec3db08ad1a9e24080d9082d188e30881b90b2615020c3c0411c220d84120826d00aa061c71b4607837206f41dc454b873e173c1ed800900ba390c2cd43b9834e0ee20f0c4bf041e157c0f081210c460b74126817119cd07860f084bf041e157c2b1839f06c90ee669f897283c312fc107855f0082384412085ad037206cc13680530102002408e8150834f32ec63e418185d2314a044c0010c2211d420c81e10112060414080011bda0f442fa8e311232394435381a6811311d404483b9084228ba1dcca5b0113078419b8475077210842fa8a310a4617946f586ad011230441778d8e877328cc23a81e1066e152c20c81810bba36d451f845f0dbe1acc7558a5c83030a040008121030231dc16f8c6305b60ee40028fb88303048416f8c630302084438e454b8832152c00082810eca17d414c808918ca0bdc17a8145029227a221dcc4907090786000861103c210ec4a1860712f110ee21d81e108ea1e4e21086c88c7b10842168792887709ec0f084751b2a088a151c421085a1f4a111c421085a1eca0f0c3370446245c52d84b51b6a17744a489d303c225cc51f89c504e617b431e8a5d0a8e0f4446a843b0545252652d84b51b6a17740008a6f146625cc51f83cd08be1b6435e89c4830300044a48181095d273e18788c4912f0f3422f88968447245c52d827b08ea250c519800114de28fc22f8d950446108c3f642238afa149411149758be2140a4accd151a2d21ae5c68af306622e2a332c41319e6103223ac0010c2225643328475139e0cdc43583f9061237c437386af09a921ae4ac8665066e25d423a80bd10d63c8c33241a7899204640a28149034e3d8c4f449598a521992303cc850c0d21ae4e783370cca21ac23a896f096a25641e883f106123d5c26646a58c0e1a92533c12108b519964e7847514ce0a0433283d10bea394464949e984de27a20f0c0010242078416d8c6305be31dc460847b000a36aa533c47510d6321454449d38eca18fa4e7c475085e00024e4c05700aa0c024aec02703f921ae4a184748a57144c56a447590d614ac13d82810e7a000430884748c2b117c23589c888eb273c295828104f609c44358a8313a6177439d845f079a185423a852312b9185625a85dd12e2255429185e90c29273e435852b04f60a043644985847e0c0239ecba512dd14ae29586718c220002295c86b066e14ac338873d0bba25c451889cf14b22454174845f079a179425a8ef48e7b19c4435852b0a460cdc2ee89cf14ce117c4c2873c94cf0cdc545473d92de1cf46fa452b866e21ac3388a8b0a56117c4e7ca3b147a15f429186cd1be20bbc37389cf05b114ae59d8a590ec217942958a67116d2cee2918acd9dae37c2545ca8b145d2aa62be8db31be12a2e51889858a4625d62f2898490d70004308886b12e923562be85ed0d7a309436287090a9a10f42a3486b800229bc4f8827b146628fc22f83cd10d62352541c2810bae00040908d3908fa35a402e863e94df11e46dc4a6d8d5e3bba4baca5b000218443388975146527a6257847f06da0e124bac9f110d728fc52e845f079a21aa46ac30f12de1cf46bb48c18232252244bc8970dc121ae18785251bf91dde653899e8e3b00040908c6318ee0014033835d08f618d22bdc30f0a5a3952197c50f0af6088a137c3bd0772019a0adc71d18310006000815b148209bc0ad8001149909be197815b000221ac0ad800104de1174460815b000219c43bb426f865e056c000826f190a2354496cfdb12d5) (ReplayFast.packedGroup 6 0x9ec1178627037a0a6426b8001029216c475285a71a8a365421b8299029206d40de874f008e014c3ba89c88e9f1d3c636835f00b6121c6d7462784f6052c0a386271d4a0b7c64a817f1b111de62138d04845f184426e822f097e00023bacd9918551d3e6be814e8787046c30880770e9e0ee41408041045a0b7c0908772845f078401d80410c2208a426e85d5098208b411782df023a0f0a3b8c60d192227da3a7c6111992000208dc61102351cc62f089a682372e344c680771a2a06d4602805d0236085c25f855f0b4e137208dcd15131a08f408d87308e97173c6168e4f1b5d1cc603b816f0baa35a426e80531da6315c023416f836a388208dc98d1a2a01dc0da821d047a08a45ae83d71c7230d408d84371b2a17442ea8d6909ba0064286841708e239143b887750ef21d3c3a58e070e61046e71c83d7007a01dc11481b502de046c26e416f8baa17347318d95053210340b780b501b5046e00882fb0a1a169c2d9824f023611c46dd80671c9e17446ca8b3f1c8b187c3ae85830ebd388614c80b512f2002211ecc870fa608f268ac0771c42332625f84dd1992345271bc0d50cfe357c12481de91270af4311c6230f2e0b0c4494e2187721f4c2a5898d00ee08a40df8d3d0982066426e850d1c4238bc1dc85cf193a0a9c15e82ef0c46250c1f586cc9c4306fc1dc83d70bea31325aec4bb16ba011a08dc3d71b5e046a70bc24d0b39380e28e8a04926b106420a41d18b9a174c0e889349b6712fc6d98d44978f3b242ed8bc705720bc413b8883115622d4457846516792f1e4e089b5137623bc65d8203075a2f1a6fec2e5196137ae13c8e2e84cf37c43728c1104ce187c64c8cbb0572348a6ddc47100c205bc0b5816503be053c15280bb167e36066f8861f0dca32ec60882b91a463242133c2670572263a68ac5a70abd33d648b89e914b63f2c52b4c578b620e024c7c9b908e626ea4c6c611037a263c25f84c1008226321e1cc5700120f0c02e8d2e86530ca4593493598ae24d40044ce7986e1bf42db498f808206f40d9822d030e26361dc87d300121dcc25dc3db023e12ec22a845706ce047c62b411b85f600441278067090a046c22b49439be2187c3728cb318223af415f8d4111651dce2a5802f08fa212453d82bf115a22a4133877287d726342398583131d03ee2e88e430c7d01de1f5831300ee18444a18001008e12fc029805500b218fc67383650ac6331c10a80c11856303407d8eb899cf0484718863697fb3ae405b80fb823a027c0a780fb0c4d0fae03b86111af20fac5fe822d000216246a24bfd9af2184466b8d1500010fae6bc80770c221b8c68a80010dba35141f5827b0b4e365421b8dea87d701dc3088d15000235e46634267915e11cc45640778c2201da11ec0b5185501de5fe84bd0a6a08f41f586dd04ce0c4c023805300aa016403b8eb90b6e001c0da85890762339c0978e1b07da3602133c23d07d61b745fe85350dc6099c010801d1809099e11e83eb0dba2ff429a81bf033a066418a803d1b76099c2db858f077217cc1538cf5055536ee0cc84bd0a6a16444ba43eb97fa12f429a81bd0366345475c8e430b9e360211ecbfd047a0c4c1f783eb1b76011c0298dfd037e35a414c4dfd800e06747574dbb847a0fac5fe84bd037a36061dc87d307f717cc69e85d8847b2ff425e85350be20fec117807704ce164411e850287f72ff42f884bd0a6a399c21b8d81037a06d464a86dd0b6e16440ee850707f636e66b485d89b032ff42f884bd0a6a399c68a81bf000e066464983fb0a0d3456020831497fb184426d8d15044236ec0da8db91b0237f403b826700ba35a45fe80089bfb088436e86e30b6e37ae37e80209b731b7418980c1008e386c029805900ee00242db811f1c760d946dc4d819b76345411084370176360403b826700ba37766b48d949b03345411086dd09b636ec6bc84d9036a360466b85b7053209fc6b48c5700ba16726d2cda5146536ee26d8d1504421b746dd8313008e01dc2db8e3b097e06fc0ce8e310771375629988929b77136c68a82210dba1b8c6ea807704ce019411e823f186a36ea654c43701a202bc654809e9bab345411084db0dba1b8c2db86fd07721f4c69e81bf0332008433f84369b8f348c44d4da5938a29245058e0714b5360610e8d811a8929ee53d89649b17015c02a82fe9a2b250c36e8d1500ee011c133831300ba019411e823f1b4a18446e38c059ad230ac5fec0b50531222e6c5853311152cc65fe8b311809371e61a86e31b7706fc0ce80210772375421b4da58b6634526ccc5f51dc5222e28e888a9a2b136c4a186dd0b6e1b8c6d281b51a2a36626dcc4bf1b67158c0cd8d809b4b1b8c0df81991b332a2c4414d8b929614844474d818ac6163410b4d7d816a0022663c4bf198e158a6b4c27d04fe002269ec2831a791f4e00d805d0fa535964a0841b126110060318c3487fb10041fe85d890a7253c4a5890511d6250449884b70bd609d42f088531bfd358e06881049a7f18f45ff4187830e157a4a1c4d909b606cc0de804112860f446ab4943877217d418a8c851c8a250c0044d3d850a00221cbc397078534be2ce85b69a470bc44514d158496077a679c1470292043a673c3d308b605246b94cbf88ce32fa672ca0b05e2271265fc3ad09392ffe65f8bff08522a5265dc9c10b06))) (q (q (ReplayFast.packedGroup 6 0x2203bc00500ee0ee40518535097a17cc0d98e4301ea061c0f080990461078671684d30a0502660d985350be6390c07a825b0131061e2f984bd030e082404cc099001103d61408e130012027404981528147184403b80051126028c07a83b90fa608f40f082311ba2066c3788245054a033c00441e18772028c07a8077000a1f4c12d81b3057a12e207ac0a311260ee400280770c22078407a83850b6a103411840f5850203d45d582df081b374407540a391260ee40028077081a08c46e8819b09ee028c10fc21f0ab3091460c40a380ee001444984f7081a08c46e883b9041215640518d450b4e355c22d8f2518311566206800500ee08c427b8209112618441dc87d3033615640c18f1d02a915661b1877289ef001403b840d0462374444980eb077110361dc800504b610346e785b3062a13741cbc5d50b9a2a0a15ec8930772312c15e8396881b001430881e10b66355c2068a670ee5134e2c48591043d12e62da8384818f05540a8808f018d110e4e984d31a5d103625c80f4847b06cc25f818704123b3c6df84db001208f40a683c3877633321cbcf470bae38da15ec39d1756060c0a8427d89760022133ca9d0b062a8211ecc1b0b6e33ac2ac8442837f002408e870282df034404f412f93ca35044f340eb850219fa051c4f71a89001600280a30182321c4bc8c0481470014042c085190a0af2042cc850c45001603b8085000a184409780a3000208f40758b3e825f01dc04280050c22028c000823d04fa03ae29a8d9504ce17447218ca6814712f429a85891272006c4ba4005897a14d41dc862701d606fc2f981d9000a0aac15385070a060364202859110320bfa042c0850eca301405140858c222e340518611010a22ac16182b90f6632544db4085810a04bc0518c87016a06d42fa8e47001104be0518077025e05ba066c0cd11360abe15d878a82df00040b7826704fb033466e8882819b0b0c06642678176325c6ca802904fe042c00c8c2a82df25e4653412f814601dc097816f0bae174413e827f1c7a10347278c2a825f10dc6dd827f04f636cc1b08c28810b028c03b867d00020e5c21b812f13a6134c042823d04ce11c40b28d81032214340408e2084cf364c684874f0785021603b80a30cfa0e5c09789d309a60004017808504f2321c05080b513ee0c5413386890dde37c428685b709ba16741258983055e0742133c3e507d20f3452f40858002099c286888b19ba26340088ca3010904be21b800102aa054405a802b0e96250c097823d086e00043a783c31a1211c46c0850d111633744c68011010b0214545494380c2018c073816b02ce086c2ce8c451bd62f1a1cbc0010176325464b8d9502aa004401485d70ba209fc4c68c29010a0e5c6848e27189632da1cbc471072e2f1c2bc85a70c3e2a2c66e888a8cfb028c25f8ae90cfa35542d3855f0336085c02e8c048cfb12fc051827b191636ec6ca874b005637ac33e81450e3f3a940b186368cfb01dc0a881190e9e0f0c6a2858d0b1616ac4bc89a68787312c5d584148147028c3088b8c8147184405142ad9e8a258a051c3b900ee152c1e182bd1466119415680a30002296c38f8a3f1baa19f238fca5b14661194239867d922e15ac5ae40a3998e0d441b08a3f079a11cc2418de70145120e38f8ee8855b152c1e18a3308ca36d439882ad0002296c46686df0d82295c48b8a0b0b0612dc6f442ad878628cc2a58db50e62212448b8a251cde19f42bb82ad06a236ca1e1c731077229ec1e184831876224c70188551912250c6eac4711c5132266448dd49c07152c23285e5079a11cc4a1888b1baa380c17282bf1d7a09d4459856b1c1130ee53d854b0772331c1a8836110aa3b9c6ea80eb058230ec722c1bf1b9b066433f48559e2a259a241c3c314f6152c1dc807700020a0425f8cc71d9e0d44625835f06c23624184848307963d1a241c4651a4e0f8c6f886851baa215478a43c38a9629ec23287310ee619f47228893077238a4238848312860d9c4458dd51c0619ac1e18ebd0222080c6e64e4587721dcc33e87d3097e332249cc9391c89089610182249ce711e46c94e7188be118450b4e0f817a383a737ca3306162892733c96508d6258a730c5890abd0f0e2bb856b144105266d9814906ca066c1e14e5982420542728c5f11dc5329e6b48dba96bb296c5198a57141635042ef82e5194d27de4fb812f16b9391625f85350b12157c393c72712e924e66828c2a90a724c449c83cd10a538be7178a9508ce29aa717c46508d629e2156c3ad08ca0ab2712c577075a119c6d64e219c7616da6ddcd95086d325e05d8c96985302ec6144d89890e2eac68ac17105b5341608e80b502a5074626081d099df0dac1b68ceb8776389266ec8b5115e22ac4518e071135332669e8b28998b259473f896698af2424232890c985b11942338a1696bb05440a980810176064238ec11f0e392ca61eb8e2e95d312fc2d98d5481cf015407349a7810e019a042c085134e2f1a4fbc061198902160428cea934f38ec677498d83360872075c19d037d037e57480eb01be2be23a7c167012a036a313c007037d135e227816b0bea04bc04a834c8787019410b4149897e157c2b1858b06c9046e1718cdc80ef01dc08d814901820fdc117c5d70531052608d8893017a046c03b8b28823701dc08d86110786) (ReplayFast.packedGroup 6 0x166a247cb37169604d45a9448b8916234429288d6891714c42968ad088ef09342cc40f181c203bc0788af88883015403183c4881f0d4422a438f84ee0b3a1c6c16b025103a60748173168e392a121c2a10e9506860d0824303b90096046802501b50e2e1c8838d092d0dd64da82b512c50dc606a810c86df35a400480b105310d6e13c83079b9a38da182c5230ada0bf62ee8d1d0b7e1c4a164c0c1190d0b1e2f385830c1109562eb85d1082108de2be8a6d1cc908161d7830d0b42383474041cb8a460c3c21084d518423c1a0cbc4c30a0505f60ff811a80df0e2c0ae806e80e319d42fd40518b3a267a018c46305ce19ea00ac59f0a8a137c2ca84b703ca15f42f285db05860ae417e83751b1e0d640ae82550b461b3c36886d7039e1ac40188b590a9e13a4275838f046e00540f481cb00e2080c179866900a20edc2a08c0718662cca038c23702ba065c36d844100e219ec163820480e30c1400a838f091611dc34b86990cda19dc028864106b60edc237837102fa01c212ac5e50afa12dc17e8d8f06b205741ba82b90bb6095c12a81e709d61aec35881cf0da22d642a78517071e123c0cb862d060e110423b86970d36199c33b82f306b60b1c1b7867a832f0b240cb8205881e08121bac4b70afa179455485fb03ce0dd249cc4b50d66133a49acef10a991b2e2ee86ca923b2b3c445c5731509218610982070001214e0cc81dc8437086c10b81a90ab9212625f855e9033130c69047738ee61c623bcc7350bea04023b9c2c10e691da61a8855c8e970a7c5d9473f803a006c00c8b8916ea139c5c0470d88e6114a378cc111dd91b2623683e88d4315e4366467d8baa1734155461d9b3e308471945b38c3a17ea2d3c5f31c8d167638384d78d5e2c2a269cd21041e376a24ccc870385124e2f58b48890f01041c3440d8ace24721f5c2eb1ef50e5e39f8492865321844cc42bd8ace38aa12ec5e117dd07862ee8f10834b177433d415f886a0fca042c08515ae15bc54240858aca15a4543402f88e63242002c005037600140dc8611000a00bc29d81af02be021418984dd0ba60fdc05b81e1001102160af81e1010a0014017853b035e069411484dd043a10dc731800901ae11f2127cbc516420ca4597421d989630dc1c041a589b206920fcc0d71cc5074606b8dca834b00140d780850012025423e416f8be6075c08bc0d705550276160896c812b34f46cc4085805e001429d808506263c62042c15f03c2001429d81af013a13742e985d5010a07e40044085800a14ec04e84dd0baa174c0d78085005e0024057816f000a14ec26e8117012a17342e98229034a0e041dd8c37090e07420fcc0af023e05ba04ec4d90139069662f8c49082d05fe06782aa825f03547d685d71abd027600281af001202bc15e8005005e14ec0d78009015e02140af809d02a6053c1bf817f02e60024057830907b20344127809f069a34f420c812f034a060c190858f1e79069612e85910b6d04be26b86c909ee11941f584990d461a843418c111cfe331415a812e813b0014017853b035e002404e809b012a04440af8085043a134c6cc809d013604440578309171a0bec2ec81a50be207e42bc84d7171a1b2427b83eb0bfa0e5c30f43eb88e610320fcc309171a027404d83eb06fe32a40fc85b687d70e140aa83a902e60fac26bcda510a50fae36484f708ca127435186a10d06304473f83eb081a397a269c0050a7600bc184835119de0de41b68c5f189207e41cf8f3d126a3d1c67a86c9135228e4206851d166110364c782b512cd0fae27b83eb0b3a04bc15a8cb287d70fac15a8cba857b0f6c08f845b1af2054a127c5cf0ba2027a0d2c0af012a042c08481f503f2051c1c28155077616ac1278182810b00bc002853b097e02140a6c31309b90216002802f02be14ec0d784bf09ba36cc6bc837906be06940f08009029a019c0c182650109069612e858d0b6d057e01780050a76000425f84dd0626057c21b847d034a005c00d801d03fa16d401041a5850212fc0d78d990011057e000802f000a14ec25f84dd035e057c00d80eb0349057e0df863f001202bc08e82df02a6053c01e837d1c46162c6a241498c7e0024057811d07b205ba017c00503721844002802f029206bc00081e1001202dc70d80950136321423e815f1b16357a13ec073008d07863e981a48293001401784bf0292078478187d3199107860178c8508f9052629d81af0292026400b801b00be07f41b285ad1a8900be7a18611005d031e7388a1908d6289a017c0050a76355c0d782bd09a600040f0840d018e00bc3e9827d0bea3eb406a84d7069a05fc0a8459d8e1a1aa438386830d9213dc2328a71093202843b444f7932e25a2017c00509a606bc017447d8d4a2a2215ec0050a76355c0d7843709a6000418a84dd0baa173401787d31e3a0af20f0c4d30002001429d81af04ba0c540f0802f834a09f4424802f08fa265c15a898f1291134e002853b030d110e22f8d34872f147451c41e189ba07cc1cb41918baa1734154415f808e386c0aa815f0321031e0f080c700ae110a206c0471af6388215ec7d31c36324c067811705560aa40ea82fe847b0f341f341e1818e3aa42214187897e355207ac17105fd028e2f98506813318fc04c40858046021a03bc779156d001600281bd010a01da04ccc0d17fa)) (q (ReplayFast.packedGroup 6 0x4b604d812c9b130bc464840718a5e01c25bac5e514d92ade05980088b9715cc2e5467788be2ada0acc5eb02b119462328ecc8c13159430442258ad6089225dc00709750226265808888eb132c23a40f784422dd2012c0f70049052e2188676808b052c022416782ce1942624c01719252ffe2ef8dfe97d30e746c4477199321dc23a0c5670e810d4e2b38352879f11941e74be78bb637d235ec5e10d791ade2ba86b68d4f17d4353493f88be24fa38ac2830e2921962948864964b1cec51f4b1d86fa0c5a56cc4511891173e2e78ea6864f2b645ff8335065a0c9c58f4ad995b22c741a0833916492c765f3834716392b6656c8be88db7119c188841d0db5380e05f8ca89bef119453b8e84997b15e465e4ba7863a07245d34de98dc219741c74de78bce144628885751a39377e79c84549bab177c6984dd1817a043a6e7c435189d172e23585ca8fbb177c3ee47d988421f62628c2ed0ae21b625fbc5dd0a2612cc2b98c510a2d13a6259851309d11a6e210869a95b32b645fb4dcd87a63172554c56515511b2605586c88cb3133c32c8dbe9b9725c456bc9c3056a2972569cad315aa160c56b4ad38afa15fc56944138be2104a25bc5671e25056625b858309d5055e0ac8157156937162bb89e48b37158c2ae82470b352c0e2bf8b02924f0f4c6f6842f08f239cc680808f1b5e13d418f84af0c8e341c0278281124e312a332c4bd1fad17be209808d0cc9146e28d85ee9b7f09d417182948c8711a432141a385520aac12481a298df05a4180415b86ae056c2a6477584f21dd2097c2ef08e204ba39ccd3d1c891cae1eb8d428c6315d435786550e72133a277c46508360c3c78d4497896216fc6fb855e892b20c42e98d4c88ef1784232841f015211dc2f084650152195a23bc5c91a61102667f85628807119c24a41d9849a05c439582ff050217d4637824d02e2054417f81211d460764308863083b309340b8815105fe1cac08e84770b1200240ec85f5050209341d282ab0812125c20184ee88ef09340b8815105fe048475183a50c2211da6ddc3d306c21d2c1fb49cf8ace273a119cc990e0e197c3478233059d369640082e510593666176890c9b2f0bb417389049b0300746b44d7f8bbe35fa6bdc007018935e605a8e88994b329415e4d6f8afa103269dc2030e8534d60498008872b11fc2578395082934be05f83f31a2b0f543824cf58a9e19841664cef811e04aa022c075008933ae1ed8c2a993b17c40eb8c9d0bae17541fd4ac99d3a33ac294851d159133ae74e8ad10a57132c74e852a8b7b267429485bc839715b40e54ce3898e20c266fc00703811b2e2b386ca81a7034c1408eea99bb162440c458d8b1a338a66bc3111d01334e13c8d5f01ae0022667c5c108da34c2666cb2703ae076400480b109312c9e13c867e8fbb11b40538d308fa31f743e84ad997fe0cf4593414395b2050a581c56d0a1e12cc2d08e0d099903c60788b02998b0f4c2f28d7307ee106465dc30914d932de1a886c299670f443584ca988623542653c2ed0aee3ada60ec2ed0aee00dc2378c1c8e8715943a1417d8cba05f254ac20304ee0bc417282cc933b14a426a4993841e158a44bc009098e0854418c3610ac50e1e418846d08d22a52079c993133a2a5203cc381070e01e402140ed8bbe225a072c5d50b9a0a9a06fc0df01ca03cc0764ca38f3a0bc43d5472186f635ea11dc5950b360e7c2b141df84761c820d1c1a303bd325e06a8104878f129c1e34c898be23132472c28311ca1c5261dc06300aa0f1a614c0091a7a13fc6cc407b80f600a2603c01b03320022601c19903ea077a1b6c39d06d913d61bc8f3e89df13d42774bff97fe2c841988bec97ff0c941958b2a97fb2ffc3e6c421085a109c3e64bef818a321a3d8c7b112c60b045124bc7884a10ac5474b8985ca09dc6e24b7596660b944ad4b71937a0bc45014b6b91de0bc447f4b0396d62c0c0718b7096d703cc7264b5d99ca2d2e587841d13760bc45004b49946621140558972968f34f46af4b378bea1042599c2e905c623fa598c0ef01c62daa0cbc589032d2be616f816905b104a604d812895cf365c73f40e9968e03a45734ae988da11bc5324ae587a23f5a55bc3cd014e0f92550c3570e49123e572848e9513177471a43ef87de0c62542c56908de19ea541c45b071a1152538c75908d21c8a536c5bd0579283629486409063217c232886e905f20c4231845f105d20c6418846d1419297e1c4838506120d4470a4a39999e300a4fbc009024e1c0a4f3c4bf041e0a246908cd705be0e7c0938364840b149410249e585da11a433d49d386220af24d4c24d0abd269e2598dde918b159c462499990de02ac54a47d1952210ac3e847dd883a10943ee481b90be02a440d498f883a10943f044498ad20d5c2308448931b17b417882e7169d260e6c78979994a39924a4c4c30abd1136107821503810db6226836c92870f4c1f9874b88b63a3422a422585ca089236dcd6f1d611b5e10582de8d630c4c1f84095812a002231ac3610c691a6e185846b0ae614a47a7469982d6345234bc3d30502049c669467787a219d62fa80d5082519b62398e5e8cd310d41fc466787a234ea320cf9d084216f2316c2f104ee0b32304c57d0a9d16762618e608b3316246864517861a3a0226fc5df08da19ea24bc59919be) (q (ReplayFast.packedGroup 6 0x1d5e00587748eab002c75c4753801635a2137c00b04dd1d360058d3c8c7f002c31f470380161c0a3a3c00b19a91cfe0058daa8e6b002c668462580161892396c00b18791ca60058c2a80cf002c03347238016303238cc3051a411c1629186030622172c2df85c1154a003a36dc5bf1a391b5605d8da08d3b11ac18880170b7e17045528e808b97172c758444b8082121c0a98351089518ee21287dc8bc715b449c43c3801612fc1b08563042a3b040058361097e158c10a85af13ed084e0058d4d024a0d8463683bf0786163410985608b5f002c6a6812706c20b5c20445a9841e376c4c945a7842a0b62288c00b112d14162eb8a6689ab0e9434e400980160022254c00b062e3534093889689470c142ec43c7851209ec0614305801633fa121c4311ae5064e058813d80161c12080c00b0c6634e41058ec081bf002c6be405f9e0e14bc6d8848a80bb16946d885fa80b7300c14c40539842142200ec0c107ed006e2c1874080330c246c340178ae61b6a005c76500161cd40808773003603ac3e9400b8486002c3948505002e1d1c15c8764802f169c2a0400b8486017402d80530036006400b81bb036e1d6c13581fd00161c6406f801d01e2062c06087550daa108c1878b8f01c62c8200ec0df0376002c38c824300a606dc396875b00be007400b83ef0326128c187875501821c8c02182ed027a0c140718aff064a0f1c5b74305803a006400b8aeb06562db209ec41904861d8400c801701de0384571813d060a1d92251c019002e2cc457983c581c22bf20c9c1bb01be0fbc0058719078a06dc02d8cad0c75037e00587190032005c06f8c090956395a005c2430ec206ec3ad856d0bba06dc396805d0032005c2518c8b020a26543a68baf02e6106417284a908661d640c983b31c4a36546d6800b0ea6175422e82030eae20c43af44a980be014c25444a38036005c121805300ba06dc13581fd0ec206ec3ad856d0a4a007400c80a1017e02ec3aa86d50e460c3c23684d50d6a1a241f484191b5e04342518326878b1d6c121876100be014c00e8019002e1d4c1e28317061a0ebc700886a8a0b090c02e80530036005c394826d15150be614f829d16f10a967458bb684871d9402e805b003a006400b82a50eba1474282874702020ae415d87350e521c64288874d05f20bc41218b8715e22e0439f85a906622e0a121c765054a1d7428281010e6a1d1c15c872905761c64288874d05e2016c02e82f90a3a007400d801704860a845db8b070a760cd41958bb5176210c418c45118a3a09ec6458c831b2a06ec05087550e461d6c210846d061e12cc7a881148a0b144472442a580ba016c00d80190a0a1d1c1528f7305fd14162888765003a006c00b85e905721ca429c850703fa141472084c30b5e1d6c3af80210a52106454045118a2217c43ae45118eca18443ac84270eca1de42f185d10bea1d1c15c82bb0e521c640db8d950e5a1c8c53882ed0a2206ec3ad4e999cba174c6a14e798966143c2664e09842a0b7a702c20f1a920b742ea828102e219246904c298bba3bda565c4691a39234e17282e7100d148646985210a5a2b2a469c8d10a26234a607cad317c9300e2eb83f297f70c342de48cf862639e227ec2eb09f9122e2b78e0482c3058477243ed95b60fb464941f5850a352a001c003181e321a0eec48b0a523a6429988ce8057005c0cc81f50052077402b8c03185200aa5fccbf517f60c9460044fd8d9202ac704402b833207d40148057180600ac00b81dd09fa0252015c1f50052015c6018017005606640ee8bf909e60252765ce6301293b262ee85df15353b1e60683f69d871764760c3db001108d617389ab046a228a75ec9bd14a20ae4458402d8fe6207c15c8844801b00340164bf983322fe41b781c29d6f0ae44e14eb581260322759cc390b353ab64c9839f1a413aa64b182eb106906263838eec8047008c0c480869d4f1efc16089709d47131c106855e9d3b083c1184ddf8ba6377c77c4e97898e2ada689c86d1a261d0a746c1411a4934366868c4483bb00a402b81dc9d170a845c34e8587ae1042741cc8b190e0bea73ecf2f08da11ac4284e7b928e2544028894a81170d8c045413785f618fc31b408b88f61162016c08b026e00b273ac46b06223d4466b4e718ba217542814c1780860e12492c92514fe15dc4a349258aea15cc49249f193e2251c2b58ace8a2f144c259851693df17ac239860c8cb7196c6f248c593de259a2e4c5dd11890b3e32f868f059e172460b481b90361b9a654cab7195139be20e8de49cc334f400484c71c61393e2ed852911892c1661a8b04846711cc1194c2f985e1572726cf2b12cd392e0ff89489c8f08242b04e458a5222c2721c4630f6934366e48e629873164c68642338226118c11949ad9a7a30e240ec953103a02ac4d64ca18356002261cc5f519422d1a4c4c3d11871206e3418de48f371e6c40d80a7014a26223cdc7d70f1202ac3cd4e1992b632c44aa413b89be1a8c2ef830b075a106c6bf849d0276386240ac465102938d66088dc09c5b3dac2368fb49c572b1c20f8aa28fbf1f6c2b387de9c4720343be82c1108938865168583145d302e6808479181538361eb8c0b08a937d61ba8a2498170f5c6fa8d9283c7302c0f1824b1091382632d82949bff24b45284df59a0e0c7a4abc42712ad) (ReplayFast.packedGroup 6 0x27d404d81bb000a087401685330fde18442a447ef85da220a2a4c9f5013606d425e854904f6335464547c39b8e182a2a4c9f5043a001404d81bb005a11b4299822906121d4c3f787c3113e15ac43f409b813627d410e81a7035e12f4221c5f10ec1026e2fc89f51c4a06bc308800504520c2410e84430a9215e411484bd0a1a17c44ba809b1aaa304c1bc85b68a93176c3f882b5102a1fe2221c329072e110c40e82b512de1ff42b5854911c6120c470481d90fa15ac40e444388861cea3fcc5db056a23744b7895b0ad61fe23f8c81d0fe2202e2368a9682472db4091845a8ffb202c2b582b511c6238446d82cf0ff9202e2ed880b0ff220ac17382e30ff920ae15a844311c1202e415880b056a236a405c2ed05d2202a415c2b50886257a40ec9b112de207441547f190fa15ac3f8487d90fa23b23f8c7f10ff221f646c87ff103b09d427e47f985ca080c6bb85c51bb11fc64a988ed103a0ba46bf409b87ae2dbc145809b08b51fbe4fa85f104520c2400284bd10fa06d43a98b6f072e1fbc46388a70ff20b3c46147ef8fe222043e1856b0fde2224167888691030b9c17287ee8f871f0c6bf47f191021fc4452856b05da110a43ec2b512de21f44488e0711293a1615d87b89237246c4b549f593ea3a067248529043a39860db8ebc9caf10845154cc3856a25aa4face611c92330c29487dd13e9345610e89bd057634524face57043a14bc4fa82bb0fc939866618e491ca614bc2948a4f0a52395e72b890f1f7614a452685290c22280c7038a409caf087429489bc9ca709ec64581ad016224e466a47cf885a10843e749e388be278a724c529043a126a722c9390a05389610e81a69bb709f40aa4a9395b603124c7c3d903a1103e6a0840f1efd257614087508fab263c549842b0fa9188e4238c7c843b188c4ae821d184e14bc28e8a54984f12f46138c7d835e0022630c7231485103e238840e96f33c844b2421d8c220872521cab702bd287e05b83f6908f12fc613459192160bb441c41a381ae068a0edc5f30b22076c281421d92ba188c0dd821d1bb6211a0e8c5f503a1211e28e809c843b376c5f5895d0c46376c10e800512ba06ec4ae851d108e20fc516896d1486287c175813b0aee06e448846239bb631f2132c2c30fe5087610e82651bb625740028623035e2de406b800896f314345bc462392ba318406b87290c4531862fa874d1c4908761328ddb12ba0014286843706260f4446785f509ba33c410e8c610eca035c76d808f034606e42fa82a9135a246407a4c7d8a6631f2720c0b10e51389615586d3055138066ee838889830c4c46784dd09822ada132c95d04ca2e962188cb284cb25746ed80d5000a1434132830716f306bc7128b78860f1d34183426592ba376c2fa80050a1a1d3470081af0cfe00240ea8d4b07b238945d280f502e2377413283a51c2e12fc0b042658a1a16dc1328ae304c20e7460b4e25989630dc673826504c2305a700c74d1bb60c1a6eec3bf0776019a6edc95d0e9a12f42f9850d1c26309c60380a30555027604e87ba909b11ac4264dd18ad20d5c7c54db98a3a292a6d2c90f05ca280a63cc2eb01563752619cc79184d257628e895c8fb71f6c20e87ce92bb14a44ae8a4a951f15d44f248ff9b4a0b9c17688fe94c711bc531458f88d62a3a10dc21b0ac11406619810c8643163c19085009b630f4c2ec4daf85ea0bdc0334dad8ba634e41f94d878e46361a6d5c4c50ba6361e55b83f29afb2db422a4d7986320e024aec95d198535a62e984ff082d330e2998e4492bb1f4c66187d312b9345629487b8862f0c5c67c40a38ba61014051495d83ae17cc286895c998714a4496495d84f2345415382ab1b1605b4661895c902b11b440a4d3d830a374269cc0b9001105fe142817e9a6b02dc5c04d2f88ce11945314d2d85d625aa68ac1b7050217cc0eb82ab0dd604f267fcd8f149933ae3968c868fbb322c13d81ad036e265466a88970fba130c05c80b119a533564ca8fd6815b1b9460886e7039e35bc0568d8e99a709ec6328c8b19a3023c0624ccd84f6352408e8718859f0b9c178802f08e6044c167870687bf1acc1ef4aa5886a2a92664c42f19f108ce1738232995b0bb40f04ca988f23a12650c04102a1327610187409927197c6584c6d88e6394a620cd71124d30ae0898463185530f60d0897498571b8432e8cb0984306140a78167021130360c28155029e1b8c0b38106828700dc0a14c098d5a1ae42064c058172300e1e88896976302fc643418b80ae310202cc05900c6062a5c7c31707f1054e0208153023a1cbe0d88008845f030411743ed82d21cba005c00b07d92e060058ec68c2f002c30b4b7980163b2a5b7c00b1d852db60058ec0812b002c04a4b4780163a5a0b0c00b02c12cc60058ca895ff002c7304afd8016324a579c00b1a292bae0058ca0956f002c55b49ad801626b209bc00b026d1ce6005873895c7002c7cf440980161022552c00b1a5d29c60058ccc93ef002c67549a38016334a4cac00b1a6924e60058e88912f002c75747dd801635e23e9c00b19391de60058db88b1b002c2c6477580162d1a1fdc00b07f51dce00589f68ecb002c696476180163b923afc00b13451d760058ddc86df002c1b741bf801606fa0a4c00b0291060e00581828133002c04c475b801633223acc00b1809)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23fc6468d3f13e60b9420e8a0082c310640b087cc8c7b34e46a8422f87ca06dc0968603001618f400087dd045e27cc3de81bb190e36940508e6515021ad42e08dd68f7b04b40db83e50c7a000444a85e9025a06dc1f2863d0002002c3ee822f13e619043ef422f85920304117889507ee17a41848a6d0fbd18f60db812d0f42276a1f2c3e50c7a36dc111463d87ca06dc09688ff04f60cdc31e84210f790f960db812d0c06002c4ee88ff0fba36dc4f981bb1b4a399454086b50b8217a434483e5124222524f9c90905ca27fa4eec1b704f61e844ee8c65023a04f24eec12d036e18ec13d83370c06002c0dd881d150217042f48b65136d276e4ba82bb13ab1df4176879092eb207c17688ee9103366441d482593560b9c40f47df837636923eec91305ca281a3e7c9090f7b0bb441b47a3861a29b236dc83505da241a31dc91305da2102151c7bd05762702096c1b703761e8409686110c760a8c25b86db1c5a365413fc27f02791b6e005899117cd18ee70182a2898b2dc42ba8b6a866f0f446f680b9112d0a8e151861102590a8e19b82a311b638b219bc2a317fa0cda151c8db054617c451c87531b62131444042a385460cde25b88248547106419b82a302c309ec0b04337885a109c3ef42a38c7610b421387a2825b0a8c3e7812c85470cdc09682a30016394c70186db0bca28c422f8421147a293c2fd8e730c821b9c08889f91926284a36dce030fb90cde09682a3066e002c2ed8e530db617943708d1d0cba10844ba46db854604b419b800b086202fc1fa8a0f0612314c36d8427157504b63d0812c92eb25d44ee412d854604b23eeca4708ca28c236dc33700161b6c19b800b0bb61c4c52747cf8be6075c0bf813c85471e8415147ad87ae225a3d0c2790be6075c3a0c2ab01ae04f2056c9c1015a26f2151c00b0c260a8c7298a0f0f5a17943a087a113b6072c4f947a18bca347c5408b708e83002c6f886e70bca283c3d08741039628ba3d6ca0f1ca6108451785e50afa395c4ff8909161e3272151c613066e27543ee8a950546002c6f886e70d5e1eb44de89c11f3a26da3d6c00b1be21b9c32f87a10e8228bc22f8a3b1ce604446588a068f43002c6f886e5182217943cf47418cbe1abc7ce874a85471084216863d0f9e0a8c3d087ad040617a4178857d0e812a5600585db0dc219745f38421085a18f415187a1152a1eb24eac5f1085e0f446f680b90bde360444b482580162f9a411c82308da117c412482393aa118c411482185761ef23d2c2bb0f651e7e5b88cfe8c77176c370865d0576205a053c5db0db21aac33d86e70bf616fc2e085e90c7626dc66b8d310f3e029c410463b8bd217044ec87a50c7620a2502c2e314092a5e7bc89649523000407b4a758612112a386c6030e192826504897094d300046d24145828a12ba531c36f000e04f252aca591446031c51e8dd114a9283e05f8dec92eb2a7c4978a95141d21a608f8e728327064c645485d9d6e22da42cc85908ca11b44344859952211a442c484d92ea2ba442647fd8ffa21721eac3d50ffd287e1738c2a9407340423c84f51bbe13724fac96d05d620fa4f1cd2d10792176534846f10b9275e0b48648824b04944eb84590bae1a624ebc12508b5271e1158d168e5b1cb464545978b2e07f24d8c9e313b1215e52084651455212e425885692ef174c50f87648b1f34bc2c78a7490af298c42b497595d22162462c8c51c31203e2a482b5101d207640e883c92bf1fbc3f94953937e0ad44b64911907e0bb4488493b824e318a476c12712ed238e13d87508fb72f1c3ed48e19b220a6246cc8e105ca0b8c46c48e191da0ba44a94817902e1e72463c8c7139611ac4eb48db835a227a463c46708ca271a461cb4d08ca13da453c4711a1122960b8816d0829227e3a980df053122564d582e511dd03de59980f711b915262a4846908de272a448c87d05761df423687b290fb207c23689b69017202c4eb846910451fd623484670fe9212e236846b1095213e15d881e8e971d2c48448178f7a1e4454a87aa901309ec3f8c95918de31923a5c9ff152a28ba25bc4b712762932388c29919be03122fcc2b9114515264108467104d0f5617482ed10110c8635c875080170c841ea81bb0a3a14cc00588b2891f0aec3dd43d58a52002c6dc43b1861635fa190c51d001625b4005851d043a1c42168c3d50e5108a613b820302260b420b0cae5098a36b2096c9c305761efa07dc4bd0be20f440b0409b897a0532005c87d0016213c297800b043a372a005c00b043a1fc4740800b8c2217e443e809b1122002c10e86a4801721f404d850d097a002c07d8ae4801721f42a4887d000a08a4184850d013612f40a6821d0bb6002c15a84f706ea237440b880c801721f4002809b043a08a428684bd029a01242f883d108620c841d8874b15ca002c626828b012e0954096834d02ca123c40f4891836a221e3a988819a720a623a5c3d10e96090a43fc90f149a2a54501487d9c9221f42948d1490fb380c04d481d85da243a04dc81d013627d4427c5330a5e06ec45b482b88e20ea45c5481d813608742978dca902b11b463c47fd88da11ac427409b93ea087404d87f1837206f40d3409b93ea026c3f847f993aa11844e347f1843a2d340dd85331155026e2fc809a8a9306d425e85f10ea617641ec80088137) (ReplayFast.packedGroup 6 0x8a400d8c85003a002c3c280c702620af23c2cc85001629bc07b82bd056a399a1acc3290bd21e4c68e41398036283c695401d827206f400e4243857222a200ec139003a090c114801b0016176c7b483591a561b6415c86ab036e146e75e88ab13a622a21acc1b70c22208209cc01d048617a400581391a562d341ba842106b104e63d1801d0486006c11484330016001415e80c71a0211e41eb8f39171621d47878a02803b1e140de87851056090c11485e90036002c41c801d0bf60ae441d401d8bd2002c37386af0272007428d8a0d143920ee2108a1282731abc00e8a0d0d5e00742ed883d1cae04e451b451b8dce1abc3ec86ed0d7e073c2198d0108f20f5c1a88f3910ea2d640db851b13a6292a41cc61104511e164158243045217a4005876d1d5210842fd86ed0c3618443a28784905704c40de801b045204c430881b70016208605d85e90572217475e8c8b1a46260a3ecca31149e274c51141318452090c2f4801b00161e8c00281310f2617ea098c4330c02002c3738683039e04c42a38a3114461f6451e45478dca3044376861b0afa151c41585a08263340423c83d702623ce443a413194de3404504813111211e8e6fa82430bd2002c66187930f45090e12182291992006c6428a0f0016249c308866f857a37d41b9c46f08c220e215ec8e30bb60ad433d896312e21b3c3a2424384523324184801b190a283c00586010c063aa449386110f0a1d141d786cf0cde0dcc1ab873a84530af45c6882118fe21fc4bd801b057a2204213883b121a176c30284f70cc602fc64182430451220647f83291102107464187ce90ff0af400d8c85132120864c3887f10420af44bd8b8d0832006c00580bf037a06dc1fa83090b923af24c3c87f10420af400d89870572284c20e81b7115d284e0db88aa930f06dc0168c83046921fe15e842709ed208615e8821036e21fc20e82b9115d21fe00d81b7190a0ae445548218036321415e863b89ee10745a642bd8bd2002c15e8c7f0c7625ec410887f1a3a213e63f85e900161b6c3e785fb0dce1b9434781cf182223fc13d8c65022229842c883d7024e225c427487f904221b6701801a904318ec4bd82bd18fe17a400589f31a3902b615c80ac857b0af40de82bd102f06e40d347a5930e25a231dc2bd078f001430942bd8bd2002c15e84b7078e290450e84671a3a29a440e43c78bd20f1a15ec2bd001618ec73041398d0604e46f243598ad2347215ec00b057a17a427b8cc3169a005c1ba42bd8bd2006c0058c8512f60af42ed85fb1a3a1b9c1ac8f4c857b006c64285e9001617ec37386af05791b560c286d480df06fc03780088f1702f415d8ab68e93117c41c451b946228b428d88aa8e8b15f424546b18d6206bc3914475835e318209cc68f08da28741ac813914c10fde66183ed941a2d32168c31305a20fda1e3c00b15010d6633d8a851ec10af654f89e285770a1c10582af85be2be467742a3830a368421a8b8e803b0074515428f83720ee200ecf6f142d006e151801d0f3a10b400d401d803a088c00d401d851e1a940dd801c851f0aec157801b0832002c3dc84b7051e33246f68309057a1ab415c82b51822197435c878b0f2e205c0968c8d078e1d443dd42af8d4a06dc00e428f8576006c21387b680370a3c3ce828f00360b0c44d428f80360072056c8af1156220c45182e51d0d01be08e83ed026d007615c82ae8037006c4e0887f0036284c00e86a5025a270c23a89bf0bce02b4436401d8c22007400d800b14261a9409688ef1376207c4ba89bf0ad611a4147401d8d4a06ec00d801d00de1a94096835908eb23bc4e189bf0f4a26aa1acc475137901be00e801b03ca002c1108df10dda1b9430d8c110e8a1d2403789c2803b184435281bb0036284c0008895003a1a9409688ef137626dc4df89bd08ca379a00ec00b00361a9400e830903762dd44de406f8aca15f45548d1f06b201bc2d0401b8036208255dc56b0aca245251aca1706ae289a502c56b1d0d25b64848a31145a34ec4ff48e38aca15a45114891940a25b200dc01b10ff06ec35242c18f220b0446e47a58406344a00dc01b1d090f7640e84b709be20f200dc01b14261e94005856707ba0aec44889d517cd213e47f88e31221006e00d8e84891f12dc52588e310fd006e50986a5025a17a423a82bb091e1e443d58ca30406006a3d2c7a50d4a06dc2f4800b096e0aec7428a35109e275455d8cbb19912aee56587b6946b32ec00e4229946a08a45004a9f9ede3aa254ac56b0ad223c2548c09705310076579801c942706dc352484f909e1df24fcce6d148127ce548832882a703040a949dd886a34f24edc5cd1ad11a7620e869c8a4321942904989885e2622318c2e90c6100562b28014926b15b473c49298bb63b22490c4651a4d1f7e20e8df68f7b11bc65345b98b72333a326c565126919062ed864c82b715a40ad42058ae6081228fc95314ad08de2b68236802b147c00a416182c235921a9c46b06a50f3e2b383ce813714dc04d43e585d223ba0b0cf81084e24a2096c12d02c20f9420c81b70c8223fc6ca85d7189e10844f946419ca605821f2c161025a002c0db83e511fe1f740dd8c951b4a225431dc5e915010f960db8161025a002c13d8d95037618ec40e85e5150108be30186410b822d920b0c12d036e0f94117841902c2)) (q (ReplayFast.packedGroup 6 0x2b400a835307e625d4396882486a7005400589b707ee26d42e085f706a50fde50689b687e71b54044889487bb02b45a6849b045f179450640ad80ee006c507849b002a006c03b8c8505a2002c2e48309199101de00a801b015a01dc1178ba510161d74461422f80ee005411783f706b311944dd422f90da0f7203bc0ad002a006c1f9822f002e01dc1f9822f037a00541ac800b11de123e2b58be687ef00544db422f802a0fdc005822f076a26f2117c9b71376107411789bc87ef21b41f9c01500160fcc24784f70c762d341fb881709ca15ac47744e5877234743ef85e70612254c26ec4bd0a6e1372247c3f30016176c24d8b4d139e0fcc5a6863b0936002c11743f3815a006c5d283dd89ee109c00a800b1be61abc73289bc815b005405683dd0a92031c25d872909ee119c1ba43dd802a26ec1f983dd002a002c4da89b7061626d44db85690fbd0d661ac81bd12e90d660de835887ef205c4f943f3815a005400d800b07ba0fcc05f81bd0eb2320c54a83f7083235cc2138827139623dc4f089af06ae044c10185ba87ef0f7400a80ad00160fcc0de8a9517cd0fce27b83750ad20fb62138be687bb02b400a83dd0c0e0d621eec975037a0b464aa82eb103d02b600a801b015a231c6428548818f161c47340ad802a002c00d80c7015a0f742ed82d10dbe1acc4da8f6f13790f761ee8c8310490f764dd89b5137a1a744db40ad802a006c00580ac86b3000444a40ad936a02b44de42d18ace15a44e640c7802a006c00589b5137a2554056881f05d60c342e440ad93761a7464289b6802f02fc1684015802a005c05681bb1da1005e00a8a4d018e12dc056891300360d6400b88411c0628bc236800b0bb6184452c8c5105721aac45a812d1b3e294a00bc0150036031c05680171c0628bc0448185017605540a7811107ba117c3378a3a87bb005450380c70fba244c2ed86050cc637f21acc015148a031c25b89130bd2002c2ed84270bf61b9c1ac89e510810d6600d875d0159005e00a8a21015a031c2f4801b0016005c1ac8a2f0842172a1acc01500362a9476840178bd2002c5228467002e28bc64187dd084e347209cc6af0d0613342e283e6818f005405681b71da102b600a873c803b379473f80a114e9005600d85db003a380c06380ad002a04e415c835907ba220c01685f908da37e21eec01d0036380c06380ad002a04e455d82b906b223fc09683dd08da210c400882d107e080c2108d1287bb17a400582bc802b005400d801d051f390464541398036007400a81bb015a031c70185e90016184415c802d115e22ac44187ef140902b600a80c7003a006c05d81bb191e02b4219818502aa19bc60640ad818e006c00e80150376001455d8c8f1c0617a400580ac802b031c00d801d1c0617a409c828f002a184415c8359141a293c1ee87070f3d0d66455812d0e9619844b64015851e006c09c80c7003a380c005827b0c220ae46458809016231940308cef0f5a064c0168ebd1156005423683b4851f04e406384b700360074701800b051e17a447f8e2d171a3472147c01d0272031c25b801b1c0617a400582b9032600b445588af0fde3a1a09cc0c7003a006c05d8139086606140aa866f191e308209cc01d0036002c2f48e03018e12dc5c685fb1502215c3738a691299031e00e81bd003a398400d801d1c06031a098c46d0e91041e68188e0818f031c2f48a0c818f0ae4509401d803a17a400d800b018e04e455d81310652041c1478ba5056a2d34406846d057b108468e428f856a372c66188dd101a2604236846312ca1cec0b3cc411991041e1948abb0bd2041c5d28e2d0c763472098c0c70bd2006c0058c850262006c64280c702722aec2f4800b13e613dc7438b4c826310cc6e58b4d026227b209cc817003a031c2f4801b001604e415a8dcb1986178c2be870b0c160bc44ad83ed08620f441f98b3102ce0aea114c43119f104e62f4801b190a0fda098c5650a8d031e00e801b001604e40638ba50262184419485e9056a13dc5a68a0511b904c600280c6820f0ca408385e908620f441f88309026104e614780c78c2204e4005801b018e041c2f489e3141a1db2083c5e9020d04e6005801b003a031c21883d107e20c240b386110bd228e409c8e4f1985059e1e883f1061217a4620813189ee04c466141398f4a278c098c42714d9031e6428611018d041e27b8b4d1986159c74340c78bd218ec5408cc2803b031c08382b9003a06ec454401d801608a4063883900360074023813909ca04c42ed86df0c36059c50782bd025a1d1442e42bd8e8a2952098c229018e006c00e8047141e04c43e741079072059c11480c700360074023813909ca283c00585db020e1b7c35982b90fb2146c09682bd06b228744c08906820f1b6c2c88357020d059e1eb822908f2006c2198d011e7221d4063801d008e0d4441c813909ca283c00585db02ce06ec00a86df0d820ae47bf88b2802b1b1c488801512bd059e27281070c0a1b7c37083b50cc61b04608848e820f1f3c36d86c7103a0c4470a40478866061405d8155029e09f4083866f02ce011c02b89c912b119be2198d0108f21c845c5435993a628dc6e88a4a857b28ac51a8e21151104c6210884e818f0074063883909ca002c0988d2b06b104c600e80c7065220e4114800b1992249c33740c79072) (ReplayFast.packedGroup 6 0x35da135cad30b2a14f45648be484ab15b42b98a86839714f45648c0e826b04d40e58a9a849f151c546846310bd04c60988352842f0c240fec35100f1009e531802683f7158c10b855c83970c2c1878a7e826b0c341878a6a820f1b1c40e86db0e0a1f3a077c2ed108901463e887db00a21f52070c1771491029e26683870e421ddc37c405b89660d0a013c0ef00b6009c66d862900aa272403f876d036e06ec0fd86110632095408380e11946029a070c25503fa093c070842d19c9029e0e580a717422d0c09a8b9884ab09ec6458cd10c6d093e0fe81071ce6093c18c8388849f23fc18d84ff0b9603820fec6eb01b5038618f874906762dfc0708b9c814f18542fb405b80b609ec64586fb01de029c0fe80c5011e18dc16d869902c6095425741fd80b6093c64540a780b609ec64581bb035a06dc0778401018a023c63286370daa1844030826b014d016e02d8344814f14f42cb405b8376016c18c80ef03fa12b4053425584aa311420a813d1ca230da053c1fd014e016c1c180ef018a1284049839504ff1054191841083fb029c193832b00b603bc308853d09e213e454940a7836e03bc25580a701c709fc14c40a783760fbc02d80a7070603bc253832507120e046ad81fd1895029e02d8383083203bc3088d7b014223fc27f80a71ce6023c00440a785f6172c071873d014e1f5c1d887c8814f029c30ac52f0a521f922e5cb7119ca14a4053882305e220ba02dc401049e016a198cbdf162e0cc45ec4401885e03be0db80ef0eda334c3b680ef08020d1417d80150b963a4c0158bfd0b7227122e5c2fb002a06341c180f119462ff41c387950f5e1ea43f58ae1171110063b6843687070a5c27243458ea60a6218fcb8301c22e7a127c1ad1a7103be0db824e81c7038c07780e115e1038e5b480e315f5093e3b6831f0ea60a64062808f09ca06ec18c818d17fa10dc3a981bb035a1b5420082db04360d1461885b1049d0c7e0dd876d0632172c3a9829909ca10dc062808f0126185431b8699187632bc18f83828c2b1db45fe81ad03761d4c27284370efe0634564853d175218543a543438bba1c4a192c2fb064a0d0c651421b986a1bf462580650435162629c859d0986162439345cb83761db421b85cb0ef62ff40d68319031a1d4c00482990daa023c3a78401826e1004452474f868a30c461b80f10e9e093a1a2c781068a03c43a7c1f70e9d1e0661f81fb0056339c2dc8bf9137a144c4df45cb831a06ec3b681ad0ef62ff421b85cb0eff1d4c36a45cb87822b2429e8c0117522e4c07085ca8ef71d4c272476d835a221a3b2c7b508e61eda3a7c5b90f3909ae030805504d51bee3a786fb05b51d2e17d818d19462e843df89f900a21eea3a4cb8701c22e823a2c84b0ffa0144426473d8f9611b422f8780873b0e742b045878b0e1cf458587e68e7b161c5858aad157a2f0c54d47218fd22a7420f8ac28df338ac3f6464d90f62b5455c8ac705da17ac636459193b619ba2c3cab31bca2a7227fc4ff0ae215bc2b6891e89ff13fc4a2857714f913fe2b98575124513362b8857515a10f165e781e717710d2e0d8889e868b0c6419543438b220f1219fc5d314c60c1421b81d0867b234c6cb883283fb0a5c0d6866f09e213fc0fe433984f22a4c27284cc86671934208432b86720d0c1a5833f068a2c7a127c24f178a0ccc2c343258df20c94195833d17ad1be65ea8b1106622f4a36ac4c30cdf3944004466198961bf46a2436586ca166a1a0c4c315c90ce61a1866106820ce4596466196460d1c5f8464d80c61be21a4c349075a0ecc45e434991920ebc45d434386920d0c19d833d165d0d0e5958343180118ee2c48c3d0b390c965898325162918560708b928c0f2ebc2b145cb8b961f841d787c48bef1fb429287e6878b2c041e280e115ee2bd22e5c3ad07661f1a11dc23b0abd085e123821683971e1c3c187890ef61dfc2f481ca86932fd45f68349164116ee11682de8b7316e4150829d170916e65bb8bb48b23038c2c8886a878b0f144354591867a0cac5c84587978a39a22a4c30f1ea22f022a3c46d08be219a28dc5dd139d13966218298899b13fc15544758bbe1b7c359830f099a17146bb440f8bea10cc06a8ca887ef1d943a68e3087cb0c4c4bb41459bda33246808e7308f2249c27a814486e70dcc50c846310690d4e41b8463144d0a8e05e82a2815b21c40898aaa80ef22ec23787f6808f17fc207401b8b72347200ac015138200541a980ad10fa01dc00d8433008e06141f280bb037605540a786e319e50f960568077008e0d4c1dc8b4d08be1cec1eec86918f902b600a83dd008e002c05683e5037a25d46c18be706a6005421089b687cb02b43ac8046815b00541ee8353001602b41bd8d83169a10845f343dd8c2201da1bdc3e512a90d4e03b801b141e006c023807708ea0ee2056c817008f01dc00a801b015a0d4c5078433008e27644d8846b08da11e468089cd10522e2c0c280bb06f60552023c07706a602b400d8015141e21f42198185017605541ee804701120fce3378c2087bb061421986d507ba11e46808f3f095d0d4e24d80ad00ee005400d800b096a10cc1a98b4d08be11b439d881f08f234043088b8b06a2372c1d4857d0c990f7630a87f886a73214664881f08de118c1ba8c410e7502b600a89bd00160ed403b801b07ba))) (q (q (ReplayFast.packedGroup 6 0x17942b9830d084e16f23a2c35103fe158a33fc8b105861ee20e9c1d30cfd014e0298e328e83206c6f8473d9e6625a2132c2650ef91c9e34d8a7a89c7035433f8d4b0e4e09240e984e301ea38f420a472781aa19fc6a58109049233da1fdc4c307f51c8e261863a82170184122810a8e2710945f344ab899612aa0a2c42f0289114e22f84528aaf155c37f42ad855a2892382c427080513ee0a584fb0cfd05ce0b98c968dfb0f4c1fd46fb9e4625ba04fc281023a02bc0678c15013d1be62bc87688dd72fac37546f58bf61b9c37281cf18221bd468e43998bb619ec3738a770bf50d961b2805908fe12bc1cc8c2e8deb18046de8aa712ba27d21fbc2bf11b907461e881d107ed0d361e884310bea03541a646db87a21b6c6a846eb9bda0f4421786db83a2030a353c957190a109c0bd41bb8d4e06ea363c215013118a631488e90aee25f2353c5710ade23c2326c2eb05d21ffa314c56f0ae2237a30ac4210b95181e66c81548bef108473f45cb91560ae44db45978362037a0f9c1f311710d6e001835a8b0f24342b58a448aaf000c62e454798961bf42b043f588620fd227fca5b0ad6245a27cc0cd167d07ce0f98a5c889b000c22644eb9812399226bca2514b60d5c51f433f989a33f2173cf4b1239093e001885c83e7095c48b41bb91f615dc4e841b7836e219c2308850836f11bc2318a728023000c00840778fea01da0d6c5d30ab9057e0d88886827b1e3444e4027804e22342bb88bc820f1c8c0af40e38a1a33c400540278ae215bc4424003804e1e8400140ad8a4a11d2028c84505ce282a001c0e3015a04f401381b7037606b404a805100060c1419f4051804e06b40dd8547027a009c0d6827b012a321c4ca80a1037606dc07180ad1a720c1427f810719a2035c4d681f303ee0b7c16d8d4d03fe156c2ab82ef05ee01446ee85b680a3093c49480ef065639ec37b86050dbe1a2432786b3044e00d426b864d00a2161a26bc26f07090cfe0448a50865f083c157421b9746159c762421990f611a45634143900e11a44a0413d804e04f40dd8596827b009c3b681b7020e135a09dc87308d22af2096cf2519ee0542071c8db035a06ec01380950992038c13d8027035a0254096813d024e0b7c2ad866a825b038c013827b035a06dc6458219012a221c0dd80ad067e184473e80ef0285038e096802704f21db4071813b037630cc10d84eb0cfd086e13c8d7b09f104ee01381b7025a038c056876d07ae23fc0dd89250276086c73986a71b2104b601381bb0b2e038c09680270bea09e40db810709fe031427281d50126357c07a821b082d04b62e58027176206dc05688cd190e028402481bb025a0cba2e5c02704f2038c71880b906090ec62ee86f4825b1844096413b9ea621145128a49027628ca0a1c92902862972096c18d1ea603bc096432f86e62974528832f14ad0e0e4a785c9128d04b60968916828729441c18a32825b211451280e1028502b60db81bb015a0ec429c812d004e17cc0eb819687630ec40138597835a151e619800889af236c0d68c87018a086c26b44ff84f217d43a043b1835a13fc1d8802689ff009c0d680ad012a184419f44d7990e02542718edb093e0cfa0c9c2ef0d99042e2c6855e820f09e46b08b2701aa041c0ea80b107b2027c0c98f24820f2c9c0e98305012902b60138279015a135c0138279015a06b408384c91c61041e01380ad190e02e413c8106815b02b4085822289f3132459444f181ea357a085c027015a10642fa8b27021613ae0e98008821702c408544e381260742085c0cf02fe00ac08544d7825a130c71843b19a72321a083c3051c6102b63b688db004e09e4056810703ae13945a8410789ae02b4013821d04f2138c6458bef035a024c04782db18c60bbc0838d4d02620ec42f3891117cd0ec62fd83b11a39041e083874517cd138e013821d11fe138c0988be689c71794013821d0bf61b9c0e784e309e213ac27c846d107d13ae013821d09c617ec275854689e3009c10e84e30bf6151c37386af09e221341b081ad099e12c40fd44f1804e08742fd84eb9b361b9a271c8ff042d0cee25984ea815b064c0564325874a166a056c027043a0c9419d84e30bca17ec05686e686770c9409888ff042e009a192c4f1004d085e10e8be683fb0cec0fd40ad89fe1a0c347832503fa15c454c8aab015a085a0fec92b1266200c73f8113061207f468743258d1e1a0c2b68575064a24bc49b82179a1e085c73f4547907a11b451544f992da28ba278cd61164e075407a8f251b250c96192856d0aea044c49b44e389c615b42ba890289c724042b88a1089c3280423289fe89af135c2b88575149d135e48a856d121d133613b85ed0bba181465582510cc611c41e58f85071d12b60ff8111092912ae7a5888a81df03bc48b41a9855e06a410c44a78bba269a200cc4b1b92349210ccc63043233ba070c7c101c221121f7cae30b6d0866030821915f10cbe52d832f122d0f7e23885791d310ec637386c7103a135c488438394ae28941888ef687030b6457c830086a7312c37e855c8677001c541432b899a25442b6894686470c8c48b40a7883233e2028c9291a7e01440534327898630e430343258ada15d440241cb802a165467281ca86470b94505406580ca3672013c8db004d0c7e27184e117650c6e36f8d7f07be) (ReplayFast.packedGroup 6 0xaa453d8421061e0c645fa430782fe08742a58193084e0aa42ec8a7a85530f4438a8b3084bf082c5b1417f832617cc0eb817f15d5064e18381930866263c5754023877a00fc12f8022832708740c98c850552152c2888a7b008210746f886e712421abc2e283a1861e0452154c1930c260984154834d9c2207d40ea855883eb06ac0a481ab008204b40fa80088553064c64284d4832708740c9854b17d629ec20e85d8832703542fa8117043a0d341d0861304c2064c14080eb01a60aa40ea8ddd05de1a842db4193954e08745f583a11c5a03541da8453135a064a229c96f140e21045178275061e13f20c9c0d517d608741d084cd08a615e427d81050056064c60c44fb81aa33dc3ba44cd9d6a03d43ba44539d461dd400483d901eb0bfc07a806316090e865f58990869b2fac10e89910bca17ec37386af0d06114c2b984cc8297199c0a583a108620d347508165183200ac1b844f3947219ea08bc11709e6132c62d44f38c2a13ec64381170a7e147c2cb84f28ca317d413c81b109ca268c36982aa8a7f09e426580b9180614fa30acceb09f7045c4498117043a132c27d854b14f626442ecc30f1be21b9c35786830ca215762e2811489f714fc3a684fa8a3f132c08b853e89e709e42f984e517de2d4404984f30bb11446156854b0d3a29ea278c0d716a107de06b84f11db5045e2fa81ab03ee00243a6811684b31c5c38d825889ab17944c8821d0bf61b9c34186af09aa1336266899d022a17fc2e284b307c6299226ac57317f51336187830d142d13162358a2888a7367c4fa885905f91136391852087d70824708403d870a15742b1803d0c2d0f5608e82de84670c141198c5900610c96192855c872f06ac69a8aea86ab289c22e8a288267353c2e9813285a30abc11942cf8e3a002215dc6d91e620d0a157c11d015e053a119c55f042a0022099c3611cba18d4090812509a900c63b681be801f14a42ee84cb001e00540998003005a0abc0188235057217e469188ad185608cc2b688af0c222172018c00f002a132c09982af0006033401680311c06172c15d841d13750aee6f886e70d1e26e44d58019137500c60998003019a283c00780310c2a37c2018c6e7002a132c30882af006104ce00a800f0e760aec27b847308ba04cc15a880d059e109c6f8861f156a1b9c2bc82ef195a134c46e4133857613dc21384cb001e0aec27b813305a21cec22e8473002a37c455a86e705de163440f8cad11dd0b4639d845d08e61a945538427002a179430f8ab51a3a15e42628ea3166104ce007873b057613dc2398015169a10747738df1156a0d4409982ef0b521b3215dc00f0e761a9400a85dd05a20d5415a880d08c610845a686111b9615b450f895b199237b45988309168e18fc15d8ae506520f521aac00f002a1a941aa83970c22372c1f58cc91bda0c244aa881f168e18fc1758ae507ab30a428f43978f260b421aac3d5001e0fac35281a70bba2a9c36c86ab06aa2d34664839706123954477435588420b46007873b0d4a069c00a8df10dce197c16882b5101a1dec2318cad11ba083c0d5863f18c21d7c3bb8d49169a09345af84531a4210cc1aa42d1801e0f541f582d117cd0fae39d8463103d0f562b686111b950e5e0d58b3082671bbc35486e70d1e1a0c1cb813303c232b41ea4019822624fa007c3eb0996003c00a844d00320f4c6a681270a21113600a81a7089a164c67181c08033005400785e507d6000c5a680191b9615b426684f70b260ca474344cd802a35c41f5401980062d341f5801506c2003c2cc85930a3e0ca430884f70032107423282b51bce2372249c1e70925003e1f584cd002a0d843bf8dbb12863494184841908e237c430f86e70af21abc72e84b1001e093e1278dca8eff005426685e507d61dfc001802d10ba172c11a846d0ada34746b883d7169637ec6a1477f802a13342f283eb1b962a9c5a6856d1d0e35c427b477d83620dba266c3eb099a05ac00a46cd883a37c43738655154e25544d5881f015609d414a44cd802a0fac1b0859911fe1b34001802d0c221df415c85f91a4622cc45784cd11051df636680030c2200b43be846913751df6366800311de15d41f5801511fe0d842cc85dd0dbe1acc3be46cd91fe00541f583610b32147c30884f700320ad44ad880d0d9a237200cc5e511de15d47438b4d003211a440f40198aea17746f389a708320062366c2f1099b11a42ba84cc87bf1b341ef8ab4806317744dc89c31356207c2b6803089cf2f6c2738bb68efb26fc477804d11350b3e4ad8969059e259a2c6c63f1a3505ae1b083d71c7219ac6a1816b0efa0e1401f80670b1a391a3bec5ab1c8e37723bdcaa711891dde1078380895312a4109476d842a1d7a3b4c58d0ac11d3e1a88fc08e9737746a3466d8cda1be4222459386c2264c2d485d30b5d04ce3ff88f711e623d420e8e6f127e04cc6ba43f9841e20642c9838087d70fe41f580030487090c4da45f7861e17da1fcc52907d6000c1fc81b106de03321fcc3eb0ae6000c066802d08de1d2c17e8c5308320c2418885cb017e0fe23a5c02d12ea0ae43f742af9916113413d82ae8e93367c71a86ac87d70fac1ba45bd86120fd21f5c5290e920fac2de84f687d7069c352846f0e960fac0d5869b18c22d323a5c573061a314a11bc3a9046d1d265b0880c8b7b)) (q (ReplayFast.packedGroup 6 0x4d412a408b80a628cc2658ac9065609942368a2503ea21140c280890242027c045823283eb07d451942938996086c1878c5284cb11ac188818084b302e4308825884ab132c564825518a509663e9832100a602e42658ac9061e10cc20781f518a6086c12c85d709c507d622f8a3e83ab0c3c0c04197832e23ac1728960832f0ba41718904815b15b405640b980a6000c30980b9032628cc4088db50fa60d3452b897309660a4c5c68a250a2639d205cc0530326184c05c81d50642000c18781970966144c28d81f513362b145fb8a79069a05ac4378b57015609941f341f580a6000c4b9819700a6184c19080b90326075418784b30a26146c20d831b0ae60c941a682650d9221e473f86c903e90d36130834c83eb07d40b58866864b014c512431b8a260c3c253419780a61f4c52b40b98fa60c84029821f061e014c001831b0a26065c4a085750171065e289800300a6065c192431b8bba2b0c4a5830f083615d418d421f88ca29220fac26107d607d20eac26103a638bc1c381f51c2207541038209043d0d561408d1a864b11940c040c58be6075c06243218326014c51942c3861e28ca15dc57f1bc10a0e28784b30ada0d0a132c6870d66045212cc0d51a1a3eb433a8c4b064908e66088320845f16341078d491d3a05a401f8b1d0ed1065e2ba891683271f4c5f5405b8a26016a0c0c5dd0172269c4a5416f8356361a098c5731449011e0238a56817317740c089a7134901b62ee82ba80a7014c10e813100da000c0c9826504720b0c441895f0aea02e4455846d0e2502e6029806d0006064c11c82c312be04c4132816f04f208742fa83d11bda332405c8309032e128c456822f116908e6098806d0006064c132816f04f2014c10e84cb0f2227542ba87111bda332405c8309032e390c629422f88c617220c9c13100da09e4001821d0592321c05080df033e2ca40c982c3115622b4212874083271ecc3da82230e8105be098806d0006014c10e816f04ca064c3738df1045e1f343c887b713aa0f442ba8469068612c46f5422f858610ac45741938bba064c1618883151e22ba0c9c5dd0f222a3c3db416f8bea04c403682790006014c10e84cb0592321c05080df0de6067c1538b2905de1f346f88ab50dce1d9434182c311563794456406d8262224c029821d00da064c194821702de2de4160857504460a0a10bce23112611b45bc816f9bda1bac061874d02dd064e0988053043a1774160857503262de410b822f084a1e5c17486d90686314c63d85c707c20a52117c2170326014c10e8354842f04c40c98b7900da11ac22f87b11c9a35c411786fa8327014c09882c100da08746f68cc9014202dc1848193032e393410b87b108c206042168796830315d40c0421780a604c41608aff085a1bec04487970f5609d43b5419795fe05120c9c13100da1794664830900a60b0410e819282af1844753406d826201b439e842700a60b042ba8e2308d20ca410b406d82621cf4029821d0536055c5bc87cd0d3a11943d8823901ee0b042ba873d032e01b4726423980a604c41608575043a0a0a0abc1310e7a109c09883971c9a096402982c10aea1cf410e829b00db17946f88be708e61bbc17282e90c3e2ad463483c90d521cdc399838b047201b40ab862a872f09640298131058215d439e821d07da03dc4f982810aaa02dc57f42598262014c39e84670f621174726811f0df612d421383d1058215d4449821d032e37c437386e5039e30441cb895b198a011c10180b7013a35bc2a78ea70af2096208fc3d11a9a047c57f43978d5e18c472a80a1061239dc6a84283861e0e6212cc5f303ae14e4722413180a6132c09881c7964e000c37941318996014c0fc825914f6071c2078283065204c41cb85751f510a0e12c81c70bca103c21984cb00a607e453d80d5043a061408480a110aa0f3422f84210b65071e265805303f2096453d821d0a96107423282830652071c1cb42838996014c0fc825914f6152c232841d050608741cb857505fa03dc1748281032e37c43868966872f0fdc441435586aa15d44848391861e37cc35786830aba0f8a1aacbe7159a2a5a183cf0b06a90a0e265805303f2096439382ac84b3014c26581c503a70a0c0e941f987a217d42ab41c78aea0bf20cbc1330111064e2a885fa82ff132c0e340c58a72065a049c185017a376c4ee40538126014c0c9817f0362321c13c80030bea227c5f784e50ca22d4404a83390b22127c0fc409380a606c444f805302fe06c46438279043a057c06284e50126268c1778bfd086e2ad42388b368327057c029417f99d6014a0bac0d70ee9045e4c7800880a7045c449817902ea045c10e809d0c223a9c2b6817f16f21084187805282ff15b42f38cc9061215fc30e850916061ab4196869f09d105d608b889302ea05e60eb874d09e22baa0bac1170e7a109c10e809d0966326c37386af02fe045c04e873d084e326c37386af0966224c10e8175032604520bac117013a1cf42138c9b0dce1abc28b87b1043a088444981e51c4605d475386db07a2179c2598a81022a1bec184816b1cee2bac3a6808d065e05de6af80f5935a03d20bac469084e326c37786a90dda186c2f3856d0766194c24e85a10b4a0e440ba817902ee160412c419386120e5a0bfc3a116f1045e08b821d0996064c0bf83070866) (q (ReplayFast.packedGroup 6 0x3162ba85dd1316181432788b903de282c1128a5a8173132c290406d808e132c0e38613008e09e40118053099617d406282c9190e028406f86f31d22067c1538b2905de03cc036859d000227c419181a506861c1c05c406d81e6245c2ba806d064628cc51f8c67079a27a40888e9b088d031602382790046132c388805301de17d402382790046132c6e6898b122e15d4062406d86861714259806c81a7040452b406d8e42375454e404780a625cc06980470c22011c09f806d030a008c02984cb02fe0a8c5198113055a11ac0c4843306e200ac075411380a6008c09f806d0996011c0bf82a3146629740c280411b420544050812d08be28fc089811f1d7d04b6519817f14ba15b40c48121147e0f34161837707cd01b60118047099601b430881dc81a7008c265812d03b901b6023861100a621144088a5d0ada034c51980ab08da01b2069c13f00a6034c08082a914ad04b6308804682170d4420440d38046014c45c4047808e016e01180530a5a22e2023c05312e6016c011854b0c2604fc029814b02163afc0238281025a304434686b90bea03ac6a580d304920bbc0ba8a3f08e618342e0844506a20d5c1568ddd183505d609082df0e9e19aa096c6ad1cc9011e011854b00a63c5c75f84b50ace132c50583b5099e196422e809f0d5a028451f8c110d720f4c02387150931042e011805b0c2604fc08582810325042e0a5802300b6184c09f80531e2e321408582ad1c5e05d4519410b81aa01040bb8d8b025a092433e810a82ef03543ba414b8046184c02d854b00a620444228469029605dc1408023027e064e66e8d1b0da603aa0a5c0230a96014c42284691022052c0bbc3b51d7d052e0298023108a204402d854b0c26052c0bb8573055a05ac5058a33169228fc6df8ebb0031052e0298023027e184c02d88451022152c0c98573055a05ac0a5419388d201b462980a10b79062678b8a5d0ada177437b8695076a01b41a18c551d7e02842e2830914660c4415680410896387c51f4179919611a43fd4177870e2d2403641758ae63bfa09fc023112504e672d8c1b06120d44241413585d211da094c2eb0c85047e11b8a5e8227010418c8e1e820315b4293857f1f861b4424985a2818b0d0c2588e3080b705fc011c0c50c22014c001802300b603144088db501ca282c0618a5b05020984524811f14ae0404089411f800605e46da4113896a160c6a08707039e10340ff82df1c22044409087b1089228fa080c47108e6040451f40c580b6008c0018053102229746da80e514160a040618a5b0c2603140eb8f73167205b417a857d096a149410287b1008209bc52f40c581ca282c52b852b0189030e14080c31a9103961718972818b160c30087491b4613aa061c11d15d502e62df84b51daa1832056cac708ba2ae2045cac708ce2a1a02dc05300b6022c519861100a629740568a5b0afa014c52d8a5d0ada17740618a3f08be02e436c40c3896a15b468083510a9a1b1405cc6ab1d5502b60298003004629742b685dd061e14940568a3f08be314a056cd011ae20d443d8846b09a1022e02d861100a6016c05c8145147e296c66483091bda10bc52e808b14ae14ac05689351c2a1ab421e86f08117000c01183d10116030c38a87548173016c308805b19920c24217805314ba02e452b852b096617ac2bf89350d5a304434f899f1dda308c19d82ef08e22e9a05cc3d107f502962be860b0a4a329202dc053004602e402d80a50502027c52b85dd018a296c2b382390dc103160018a33013e295c52480c50aea15cc48b87b11a92346c2c9811105de28fc4f78cb5127d031618d8a32815b159c2ee86df14ba14ac2f140a580a6282c02d8a33013e02e452b8a490bba17ac0528a5b0ace160c0568a890a1628fc1a888a6814b014c01180b900b6029452b40ad879a11cc2f585dd18da03b41658250814b000c2f58a0b1466027c2598bfd015a2fdc18d830f0f6215d448b816b147e0f345ff827512e5016e05282810c26014c00180230172295c26585f507a23c0c06281130f6203941e88a570996131c254805b0aea026448b8261065e08bc5c041138996014c0018023017202942fa83d11e0603145fb8a56818b2924233846908ba1ec47118a3f0242299c1b08bf30991029602980b914ae031405280e594b6159c02d40a58c26008c00180530172295c0628bf70f6229240728a3f08e6016c2ba87c112e6282c48b842904c2047c7118113193e02946c6813e823f0104708820915d604b40ba40e587a2350c6a6811f090a04a46838176818b000c01180531492119c3d8851308d2388c22e8a3f0bfe17ac08f8a5b0b06366c35d870702b2182c0e482ef01ca1d6a05cc0531492177405c809f026a031452d85670db21aac3428053018a296c2b384ef146504d605c802300a602b652e809f17fa02b205cc4cb07a217cc0bc8556815b02b4519409f843e28ca045c285011a3e5a011c0b90c2202e4011800300a620440c287d314ae064c51986030c02297428780d508660e5408482c3184a028409c84710311008e05c861101721f4c2658ac904b2022c0c98053146604d404f802305260a041078d1b15f20bd46d7826f06be35e209aca3303ea11b42358845144a06140208e58811702e430887d304b202e40c9800309962b24029832b1466022c0ea409f8996) (ReplayFast.packedGroup 6 0x4b601184f88183030405e811e825330444f7411f804611f208bc0230029044e002819b038a000c7484101898614d431d40f59a9217544c9403d86c2353c31a81250ba6128401e403385da00ca075c5df1eb9039605e818502a9037e05e866881ab1b9c372868f182219b2062c2d51b510186030805504d902b6589832d162902a600181a10702092468b4081870208fc68b4053810209b2023c05719d1008e0548047004612f43ab4023808e014c01140a9808e02a400181b501be1d5a054c04706b6008e0238003004619fc5284047808e02b40d980ad01aa03940548e370bae0312072c0a91125037e2e980c481ab12f43a6866e819f06cc00440c58bea1d340d18008815b02a401180ad14a102a60628611018a033c00280cf015208740628047004637fc5208c850fa60d342138a2b1496163c50e8e33075a0c2c37386ed0dde1a0c33986a907d20d3c65f80a1003e05ca067c047037202a40118dff0fa6292c41e8a41043a109c71986e70dde1a0c35480cf143a1c144b584710cce28ac18586c8819f008c06280a9043a011c6ff87d3149629042138e330dca304406a85f517d628ac067816b1c4e11c41638a4c818b011c0dc80a9043a184c011892d149e10cc3e981d314962cc4515857f08422e54097861e8153011c0dc80ea813b039478b896080b7159433d404780b61ce4023805b0fa6037a045c4350d61016e0458023125a03d4002808b1d4e022c4498023125a309c04e805b0f6215fc2f2804700be10840628b7880b7022c10e80a91be21b9460886ed0d7e1b9c0e78023125a0b0444981e505362e54776815d00b6188c37d40f58116011c0ab804701160b0407a87b10aee0ca410e8e2308de2f9c2ed867b0d9e008c4968893043a088c2458cbd0dd503d6045804702ae02a4045804706520b042f2821d0ae2085c68e40a98116008c496889308321ac42108b78811702a404540f3817a0c4c33440d386c2331a054c0eb184e034c02380a901bf074c21981168153011c0758db514ba245c52b85710a3202a43d883af018a1cc4519846b0575031621781d08153297452b89171b6a122406f8731146603cc71180a908be0f7451f40a98afe17ac28c85710dbe1bdc15d850b169e186c34483b7075625cc3b187670f8205742d180a90846094c06240f38afe17ac28c857108da137c62882bb0a162d3c3678685076e0eac3b187670f8205742d1842304a619dc4bf40df885e32ca069c611008d03166f2897e812b07fc60f406d8b0615ac285405b82b21d0c02d86450329016e69d874304020bca023c05b0a96008c02d8047148202e452385850e7a087400287d301a638b44c8862300da24f42478abe80db16142f385871a39016e045805b0c26309c0d78005008e109c10e85e51be21b9c37686e50d7e30440368095097e031429d81af0502025425f84b10ba6179461383290bea08742ed8c7d01ae0aac6af89ad03920bbc17b8c99022611c423984f3082e242c18e856b09da2aba036c06d00b503164bd8cb90de9016e0238427043a008c48d892d018a03542f28df11d0e1b9437784b718221aa43e9805b1c5211c43828ab51cbe287417785790322397202dc023125a1f4c525821d084e37c43728c1100b60a046a582ef13de28da02dc7d303a6016c00440cf907a25ac0558741146d02b645882bf12d5011e524804703ca022e39c8892803302ac00c8c811bc9011e02380b90046022c46b88d1000a05e2045c023017202b423284690116008c5288005035e0e1c5988e2281172b4410c808b15460f943ad40ad815a204c0028618808f22e406780eb01ea03cc00280df0fa604040d7806d0502011c63141139c72377470b83ee81bf2ff421b80de820312fc3ad40f5819e03ac1e98623035e1d340048e130802035c4d6893b03ed03ce05c8a5c819f033c4b940df831a1e6c06580e116a5033e45c8db501be03ac06784190fa6263c63e40cf8c26033c0d78009108e13fa067ca3f0bc219ec38386a30a7606bc0028473080628943a68009019e3e5c07988470eea0bbc655860f13de1704133881510ed03ce55b88ce81d7008c52840df8172297406f84290f81037e0118a51000a388c51f8473122e037c2b5862314b5037e2f081290f8103662b8891681a70aa45f540c5804607e451540b98b3e184a05ac4bf1cb9028e298857f006715c46e9803280db31f402dc0d707b203d43ba4047824e31f2011c0470996008c029ca7106b5008e02d80470046132c029806d0696321c05a82790de62d442f98afd18b6028a036c05300b6011c05c806d190e06c44ca827909ca2d442f983390b22127c20940b980a6016c02382790046132c388806d84f20cda029c05b00a6008c3088a5d01a622e202dc04700da33ac02d804704f201b40d880b9190e265406280b5112d0316062804704f201b40d880b90daa321c2fa805309ca0e1c52d83b500a21d8419c84371cc5031602382790172301464340b9808e01b40d88c87132a17d405082790046014c26580b90ca202d4251852114b6027c3e08a331492107c2a440b9808e057c036c0470996071c036850d0c26011c13c80230bea031464380df033e066c0cc82a70556036405c81db0b3a000417f40c580da008c0238279099602e4388805301de17d40118917008e09e426583411b9a031464581a91e05))))) (q (q (q (ReplayFast.packedGroup 6 0x860098023085e32cc0a286111bda09541e884710902128467780211b92101c25e8c4d15b60022010c015036e021401082590e0601446728067007e2b82033c67b19561c1c2f6860f049227ea01fcadf065a2b72010c0151d2a04dc3818ce50159004e308825504b6059c6f68cc9085e0f440098b1d06f2008421d8c5f009d00866f6802307a200842f884c30682313456d876102650086664825b00260de458e842f189614f4010806b166230fc665401384b637b421782550046004c01f81cb08fe1204033819d1d6630e42e684c7168e34e4065419d8046095412d81671bda004c0e5848119de10bc09b8703002a3394135819d1b5601aa0cec5f11bda0f4456d87790339072e12d8cc906fe10bc12a81671bda008c1e884af009e33b4208827f188a17c402c80650f160d4c0e540138046096c664842f070a12844c4825f0026083400a425f84b60e1412a8167199210bc4c4801316be083401183d10012090c17d8ce5191209aa106c3050ac60834004425b80d610c418b425980ca2724452873f130a08c2109c17f0426268212acc8500d506760118ae5033a0a2a129c1b9027d0946680847909ea3ce402742498afa28546c489fc8487002431f86d6847b27247b2423984be000211bc21b010a074c43140cb846e032c61a8dc907a20cca11bc237019507a611c81e703d22bba11ccaed03da2dca11bc3d10bdd08d62a98888840704841014233823a0c143af89d70abd010e1748042845f008c11a41f5804607d2112c0230485088e01185ca843f008c4a9421d80462172016c023005908660118374842f008c4cb421380463a3a064c0910191084622f823c819b008c0664205800e2baa091c007024505a60118d66818b05a406241ef80462c920eec0230d4d029e0538bfc836711340ee412f825e2c640f48bb6835336bc1aa401d8d061a3c00e41a58ad21a2a0c6cc1d0e8a1ef20b2c02309ed050e12d81b2827715c446a40d381a60d8419389f7034a116a099c7530515035e0c2806a81530f4c6ab4079802a135a036c0231be9010e2bb86d8805700ac03683d7042500ae021806d0056184406b404380da00ac3088133004601e41b080a90b62010c1c440a98152010e13d804300ae1fc2054c01504f602a40018389077e16d40148003151622e206bc133031a01e2036c0d700da021e701806a80db04fc01580d707a60c4c25481ef0c7e300c30880d707a60c4c25480031d1a11c40c6802b026618fc18480870a1a16c41c28c17006a015c011825d065200541c0806d03fe34cc0a186b70275021e06b83d30c220c4c2548003031a18fc7468699005604cc19481ef00120c240d48ddd04223d9c00a8a57002a021a06bc16501ae08540c0cb6d0b5e1dca036c9f10706060452b8acf0bd601b20b2c165005607bc63e8318835300ac3088133182e38ec0d441ef800e23b20c6c02b031a05020b2c02b02ca0f5c0c6845b024e049418c41a9877e3e6c1c2418d87ae12141b08ad90c7e24642fa863682cb05941b080d7042a35f20b2c1651252184404f8309005604cc0c6800b01de27c436f86b302ee2dec52d418d8c22027c184802b0266008c0fa817701de27c462941659e820496394813e810f021c4b985131d1d021e00a808681af125467181a8810f296c52886390b9100ae0158087024e2bac06b802b040a00fc092816500ce3d9c1dc802b010e049c39741658056342a06bc02b045a0812043c45b0bae1b5c5b6402b8056085c2288c67001100ae0b28361042e0db41ae8451000e0a243b9869905be1cfc39a8207007e0efc7008137031a1d6c2fa80d7010e136419f802b1ee5063630882890d32001c3b98137031a1a5c3b7875a82cb085c1ae84511ada32840b287351c22319c10380091bba02dc0f742179e822bac397813e840b04941c284b903663772101c50505bd05ee01189c481bb0374035413d80461f8c09e817b00061e62096c203040a2cf2035c12d023d01a6034806b1735038e18480e281ab0f3406a42098046372a00ec3cd0039077e0ef808083f3272401441f5801e3af20f8c2891a92010a027c04f095d032614b80c8813f07c40fa829b002a027a0f8c1f103f20884716820902660c1a104c30703ea07c427081d586c2180c17881d50af23a642b0847103fe3244660862c83eb008c0fa42058afa17fc30182cd19ea198c2df870f1b1d080605a857903a90746090820f03a107e604f81f908ca07f60118b4d0006172a0fccc571c5a008c1a584f683ef0104682872e826704cc00041f586b226da0f8cc2d098a286a0f7c1d30632396a0edc5030a0e0e8c5aa41d7851200220eac5ed0c060bc430587070cbe18b42568cb083a7074c0028041019e02bc30341d3837a047a0e8ce050c65012e02585ad0e31073e1e683ce839309ec08e85bb1a09071e10582150111071601180648367081c11841a9824e00220d3c5ed05e231b20d2c1270e51068e25f836107ae0f0c0fe419f88e63ba437c850a805f2b9c01741958eee346c1268ccc8327044c2ce417780463af2056c33102ee02b2096c0030259064613d8380810309ec040418980462d320bfc023093505e617c82a482ef0d1c19a8bd682eb14dc6aa417382e21cfa0aecbad03d22c320acc02305f5055e01181a6829706f409fc023077104be0f581f1160d00de413803711ed) (ReplayFast.packedGroup 6 0x9ec07c404b83ee012a00fc5790afe007a081c10303dd038e2bb83ad18ea038c5f341038006003445640ff8006346410789c902723d9207ec4c7000e0854143807f10622d9a07ccd9500d503be1a483c1179103a600188b8803b11cc00e40db8aea04d205dc6c501630f3435e403b80760d541408daf1a923ab408e8304812f15f404b404b841e012a03ec1bd0046000c391807c812f1b143848fa51add025640f80ab12a901fe1438e0880fb008c00a8cf1061212fc2ed8611000a00343f98883115e22cc0c684271152326c0a686e700a21a0c73f81a3115901ee0b1898480d306f412940618a76052a02ec02b17d2050202ac31f09cd01460c48003001a22aa017c0030311009607481050f81006e12685ab19f50046055865b0529003600d82b900a217b40f28023001a068402e8c6b005e092c00889491a2e339452e802514b606f452885271305014600681e50046214a012ca5d19ca282c48b8bbd14b5007e4a48a56801b006c15c82b70f8201a402e801f00460bec64580b1127209ec006802f03ca150c0da866e803f006c15c811312e60794006802f0a86079400f807b005e0794012401f801a00bc0f28051027e150c00f8055004b0184012405580360ae442281e5027e00bc52e807f146611b42ef8543056e1f0401186e30206322c6728a0b045e2cd41c78663037a0364302401f80a2006c15c8845001a079409f802f14ba01fc519846d0bbe17b42a182b70f82007c0118109021a16e428080b100522e3402a84af037a11c423c891701de04ac2b88cab1d4a3392030c1bd04d1014600f802f00360ae415b81e50f8204fc05d81050dc6181a012c01f003607a4150829f160e07b45d6401f801a007c0178060803f006c15c802f14ba006c15c800d03ca017403f8a330bbe00bc03e82b70f8201440118097004a02ec49c884508da0a5c06d8917003e07cc0778571012a345a06dc01b057221140de81b114a22dbc2b680ff16be287c7528a0a812f0d1402e407f80360ae415b87c1141e006c15c82b70f82320c286802f03ca29242a183b3037a005c3ac833d04d2245c0f98491078204ea03ec5f100d30794006802f0a8101860f2854080a3023404b829900b9007e0f2802f04d2006c15c802319ca07cc0ae400d8036007c0f581e7053a00340978c3f1795003600f81eb0036003415081e703ca008c0288a8b16fa00940308a910c4d01860288a8b03ca00a4028801f03d62a2c03f83c503ce006c1508b7d02da073415c802301b603f45e88a57065a17c45e6840518910146017800d03ca09a2006c2210036007c150829d03ce07ac15b811303ca008c028822b045a2a2c5e58b7d168203e4012806916b600341818b9680a3079409f801b003e0a840f381eb03ca008c02881391d062a2c0128b7c80a3006c00f829d03ce07ac01782b903ca008c0bc812f1796009403e8299048217545f2855f1ce22b4a00fc131003e2a2c01781e5004601844c28131003e0142098c1e5027e04c4584801b057207940118133004a322c17d8ce5176d04ce0988b090036079401181f902f104c600d82b9005e14c452e4051825e0794545802f00360ae4089802304d225cc4e38ce4805f006c15c82b70f8201747018611028a0174099801b05722944519830f0a5a0adc3e08023171a292404f872d19ca00bc07f8345014202ec2a4805114b611d40b58130828b0174099801b05722944519830f0a5a245c2ba857b0d6a1a243088b8d013e0fa423a80a119160c8a09cc2fb1392077a099c01b0572044c4b98133036a0dba099c01b05722cea00dc01b00bb079409f401b80ba0794035817b0a66179400d875d004607d44128611037a08740da88ef18c215c4111887d0579006e0bd806b0046322c6478c83014207d4016887d044618440de8421043a23bc4ba8571003501760f2817b0a66008c01085db00d601744e18177027e00544dd8005037a12fc213802d11de37c43738dc5044a005c11180d5034603fa02ec1330a620794011813f02f606f42f289bb11de0ecc213857104ae0172099c1e502ee00840bd411383ca05a207fc02313720ae451f40f584e61daa067c30f0311012e0e98e1104c2012a065c5df188d007600e81390d4634a2056ce0f00d502460118984810b047400440798006057c66f4067841e16a407a89d70ac101664ad8003114500fe13d8194804314a40118067002a179401f809f0312059420e80590412008434e8df104321b9c34185f703de0f7c0b5802b16d50166291856d00b1019e01f80030446108401f80030446027c29483908043008401fc02300d6321400740218046088400780150c2600fc0c98020807f027c2ba8221171a00fc54b85e50a52016676b85fa807f0b94007822100d6000c64785f911290086035800f013e15d411084cb03c21c1c0108003191e21940898015013e0bf41a18b5d092d008604f81650312087c20e8de6802709542178cc91bda004c6598611004212fc06789e7012202cc7288c0b06c90086308842f1bda095401183d1002a0514010803f095e013c07f8647082209fc2f8805900ca0e8c3c58ad319ca2c6c5f0834717c500fe0108023085e004c659814506d600543088ded04aa0f4470e8441131233bc046803f10ea09642ca8ad30e06339403c8bdc807f008c1e88c3708161994626863f0265)) (q (ReplayFast.packedGroup 6 0x384402340e180460c02053c25304aa035400a856704ba00ac0778a390dbe1bdc35986a90056040c7ec822901c2029c6ba81648017002c4cc40178016005a074c00b01d1007e005801e804b002c012413980161f0209bc00b046d038600580e0826b002c0bd41338016295a04ec00b013904c600582e6825f002c26b4125801612aa091c00b0c71045e00581f28227002c672410f80162d22085c00b13d1041e0058db4820b002c6ac40ef80162042075c00b043503960058a0a81c7002c52440df8016297206ec00b14490366005897281ab002c52d40d180162712066c00b13bd031e00588ca8183002c49840bd8016250205bc00b122d02d60058904815f002c4d940ad801623f2054c00b1089029600588be8137002c447409580162262045c00b1171022600588a080fb002c06c820880ef0b5c79640718e3a040a02fc3fd0b9d016639581028017008c005400f99ba083c0d4800f0a8e0d7c2c583bb074d00f622a8102805b044408e82d70216343a013c57300d9005e013801702d20a3408f81ab0291009e528828d007a047c013802d0311009e21a8026807b15b402c402d804627140118ce51e2e282c14685ed14a2177418786110412029452d8029169e1b840be801e8053117c235810303aa01b200bc029002e0a3408f8a5108660a346c28023005a00f202cc611041100f60c28155029e043c13e80890466071c6398030805b00b45378102805b02f40c480a10bba00f2014c28d023e06140118a510bba065c3088ce505f60cac2198027031200a405080af005a040c01ec45f0db21a1401bc30f042100b60c486110656294423c8d01095e0d441d4802d00da03ac235831119c100b61eb86111ae209ac644800880530fcc30340279c1e0412010ccc1071d005e308832a802b05dc0018212801f0d5410781a90c4a0e72005c017005a1844005842702c9002e00b8027001e00b429d806b0372184401b84c1000a203c00a800b056a0082005c00f005a184400b8027006e25a429d806b0982002c25f8c7d00520d4c6f886ef0d52037c38284710862034420a403780a2003c00b800b005a009c01e803712de14ec3088df1097e25a406a80a8807b003c0168005004e06e415a864d0c22027c00580171be21b9c32a868300a2025455840378a8a0052016c015004e005c00784bf005a00dc01e820901be07f42f2830b075e15bc2108071087e017c18e821f0af214dc79e403d835e31840354037805a009c0078037011601aa01bc00f005a002c0138017006e10840fe40378372082401b895501ba1e5c00681fd11ba00f407b8329009306141578c7c807b15c42f285fb0dce2eec26f845f101a040c01e820100b100de1048037075217942fd86e70372192c15a88ef05d215c45dd804905d212fc1b08831070a07fc01a8226806f17942fd81b90dda186c01b82b511de0ba42b88077177500de2f285fb0dda186c01b85ff00ef16842bc80b50093040c22f8050806f03743cb81b911ba17942fd86ed0c361ba425f85db0ae22eec62885a105ca15e4406895b030a0b42016c00f0016005c06e824f005a17a415a879712d2109c2fd86e5182200dc5d2809f0ca611cc03e8102806f002c00b802d0bd20ad44b484270bf61bb430d824f0766003c25f8027037218a42d0803702ea15fc10f4037801e002c00b802d056a25a4213824f0766009c0dc8629078203743cb843f043e14dc2188c00805b093c00b800b004e003c2ed802d0832109c4c881dd0d6225a44e5880f104e0f040dc8037075e15bc1758049168a0aec29b89ea805b093c00b8027001e002c016809f013606e40d781bb17ce01dc1d984bf17ce10fc46c8443043d026e016800f097e002c00b816503fa37c406a86e50206304403ec3d71ab901de4b482e911ed00b6127800f004e03740dc802d01362e9409e87a70f1e0ecc2b8843e805b009c00781b9002e002c0dd81af03720dec5f3880f018e0b3c238861f0af235140048bab016e386a005c0170a5e0824007800b002e1474013821f005306bc0dc84bf08861622013c157002f003c00181bd022e06d4056800d019a179400b81fd084217ec3728c11004e0014308802d0f8615e44248baf00ae062c01480091c82358a016c00f00060a3c066402780060874056800d0bca005c0fe84210bf61ba400781bd0bb61d64016846d18a2220a00bc003019a003400781b5037a1d64641801718c2257c17d8dc700ee01f4134821d004e03bc320823480fb000c06680bf022e01f426d83f4815b045c001800f0a1a14cc297807d116d00862ed881f137626d4477897501c5003e0898021001e030405681130042030400a80510d3635c406fc06d00060892060c1130a52040c06080510842370c2fb40c18226003c06081130042003c00a806b086a373c072818501be0a8c2e98b1d0dba053c2b18107095e0854227411382fe000c0bb410d8a1a06ca069c19903c502a608180a901a606d40d7813e81a700240698cf1000e043418a40d3897e0d8405a8831048e066c5b680091a9a350c0918127074a185c0fd874b0b3502a6081806901a6061c0548125000e221c313410d966201aa054c4bf01a6061c37e81af18fa04342c480a90c26290c035410d8c7e3d04093810c81a70d840698327035e0602086c7730d3204da084c5a70ee5041605e8c2081f3) (ReplayFast.packedGroup 6 0x12c0008133005a0702000c0670c26004c0c98000805b019c0038051009600ec0098001009e005403f8031005a1a44355804d0115001e03380130002014c57f8007013101be006808880cf03e405740638afe04ca02fc013012612da02ec0230159014e04c86c7046601fa027c013016d012e00181650026013c0258003031202dc00980010c26001400a80db027201fc0a4404f800604440b281890026184c00280150006041c01d80b70aea11cc076403b809e00ea025c00301b100ee01d805300fe0174025800880bb01fc009808500f2127c252807502a2053c13e8009011a0abc078813880a7004c0298faf00f1014e01d80530026017404288c1094a0544041862118ee1cfc381405d80263eba029c6110026018c03380850102175c1a8806f07360e7c16d863701aa04dc63182ef11ca1b0c099403b80260004029803b00de020403c83a50359014e43082df05ba17544d4403b8026000403f803b02a2053c0df863f00120b7c038804b011a0abc0b98079027201cc2ad8adb07fe03c201dc18300d5004e02e86110172046408e80a700ee0b5400980d501760bd401d80c31d3a014c13683050e3208ec0ec83fb1d3e301c02f40bb8c921c62009c0b900ba029c03b804f0232044403480150046261470880bb002612d42b380dd0afa0d5c317805081770174058c61101bd029e02e80130172013c02e861100d202c468d82d901aa03ac10380bb00d2005425a80b9009e0464088805d0c220144053815b0c5e03741a8826f183502ee1e680508163017403480b08173017406b815100ba01a42dd80b184f602be00b80d880bb02bc03480150162035402e804f024a184c005823905ba38fc16d81ff040e175c2e885d500f202141a88f3908e23c9c68881330d820344148870b0bda35aa058c05d009e083c16e800b0c25017602e80b90162083c16e800b01bd02c6057805d00d2005406a80b10016095405d835701b902ee75280d905ba07fc71f84b51a22034405d8050816302e406f405d80ba184a00ec45d0836007202ec11100ba03740058069002a038c06380d5096a031434886930d8206940ff8d1705b2036412a828100a202c406840c788e6002c66e85a909a604cc1a885790bd62b045df40c586ae2efc5308255145102be02e8612814f15f406f40a5837205a2049c13700d219c2040c04f01010176005858d047201740e4800880bb002c2c68239012602940eb805c814b074c18c84868127002c2c68153014d007e0ff801f131902460998513002900f603a81fb00f200f4003838c810b115c081408188b2040a03cc45b020501d61b0810280df0d8c081406788f6040a032c1270205013e090810280970f6c081404787ae040a008c2eb0021010e2f080428073024c03540358c12368c6c7402b9eee034200dc02b024600e401a802b02463324217801b06260dcc07d8c0a803700ac091804706e60f4c6f6842f199239cc680847904a21d1c0258e0d189618fc10a804f0212006c424406180060292025c047006b0dcc01580350245011e01581230073059c0818463015100d621783928057014423680a8804f15d405b400f84ea09cc057400b801e002c03480350c22009c01580a704f6054c57c82df00f204aa013c023001600d412d8255008e094a007c00b006a009c01c800f00ce01a402580fd007e050c74e81911a6d00fe07e837d00122e0404781f08073098c6d340278046002c013813f007e03fa013c1b904b5002e032800b006a1844177806f004e01840c34027802a009c2ce8133002a12cc04f85eb01ba014418883b1007203bc35681d11822042c306406f80ca002c01a82ef01aa094c098807500de04cc06a8081025e1b0a040ccb7040501be005806501aa094c03a803500de0484101863305be319c79c81710502070c29c88f880df00d4005806501aa094c03a8081010a03140374085806a020e31f82de81030a241ea4075802a01b40778d53031101be03289390cde081409f4065806a09ec16f81b1010a00d40058023008f020411e400b8016011600680e8801700ac01a8611008a002c6508e11018a16d4070400b8016094c00a400b8056040c01a8611008e03542ce81330a2612cc0678189022a1ad4344870100160842023c6110a8a01d2005c00b12d100d610780d505ae07fc308809100ca094c00a80350206011c4bd80ef0e4a0d443354047806a040c048806e806b18440ff820f01aa02440328253002a011c16b80450069011e21c848d00da03bc550403588721234129801501aa054401a804700d901960488611041e0b5c122800300460c04032817101ce033408180c7010503361b38458818f035421c847306d20b8400680a48123184410782d7008a0bbc65080750006008c041806b011601a400a820f01aa00ac0818473041614b40e7809112f21832048c5ed019a10c431e4083801a031a03ac02b020628e406a8253014e03bc00a825d0ace1b643428165002a1c040c4406f841e0b5c25d8242808f12d42b38357034a0c3433c404582c602440ac80470c22058c022818f00ea08c474e81ff05ae0b4c03780230e3d01be06a8253002a12d42b3825d01de048c1a18dd90a1a3f1a022c083048a0bd40a18e11008a051c633806e8107020c03540e18096017460d4083838a060a023c61102c6020c0c780e1048a))) (q (q (ReplayFast.packedGroup 5 0x3a940328d1703fe09ec00a80d50026011c00d88970266160c01586ca806f01a401280090c2200040b280130152004c00a80d50ace036401b85dd003603bc36c868500a20c3c36440378836062201ac023008a00d40888069002a009406a85670012004c06c80ef000218444cb847301da062201ac0010012004c00d8069002a009406a856700163a9407785dd0db21a140878037031100ae07780030116145427540258012002c2c64009804600e44e4801300d200ac1078015003600947b280fd0c7e00246a483f9011e04cc64580d901de0a0c56b4025804a004c42d40258072004c0158035041e3a7403d8985047e2be40b68e6b0192009201cc58d005500d631f820f0eee346c57c8057130a09347b28e9d007e1582015c00101be01a40118035002a004c07780030116149c13d80d500561aac73240358046037c034801501aa12d407585dd0026006c36f86e10db21b046088c7b006a03640548051007202ac14a40438bba2d3c2e08f04806b000c13d80350bda01ba01dc1bd01b100ae06f803b01a1009e023808480230014025861100460344018828d0002043c0188273051a0ca400d80b7002201b40158042802300c414680a9016e04fc000818904e6009c5c68010804f00c41398023051a0ca42f0801b008e009c06a856b0cad00ae63d8294804f0a34194801b00ea01e40328c7d002a009c015404b81be008c05b8031009303442b885e1051a0ca400d86d918f60004139810f052900ae2f086d918f600aa01cc5c704e2170c01a4031808a0362000c0390096000c1e880310092000404885f10dfd012e00080230062043406a80150a5a0224024809b07a235441f880a1061203d4043809480930124035877d027d0126001816f023d000603580010862354470180b315d604fa000c031002a0f44043800100d6321400d86ff0be204cc2598027068500ee2f68096806300c401cc43100d500c66a8806b016631f405f813e800303dc0008328805b02740098106800f01840364005805a000401884bf000a008c01d800700a2117c2ef804f01be03442b885ed0dc21a340cf80e30072022c00180d90566012409c40398076001c02885df08be013c00280df0046034401880010562028c06c813304f606d436a40318076001c028845f0bbe004c02f802d0dbe186c37086b9182203540028023079a000406f80d10afa17b46c782ef006204cc25e85f100720b647288c7103b631f428681170b4500e6000802301a209ec14480d9056231f404540318ea209c4705402d802603e40834005800a0002003c0010026001430980390002001430980f300d500060098067000e) (ReplayFast.packedGroup 4 0x18c5a7400d822600640728031051a00b42f0800701be03442f6800d01ba11ac0658b4f0cc615e42be857f023603547258132801b074c00b800c803b17b43708b4f0cba15e42be862d1c96035200cc611001b04d400380450e62006404e80e5013e038c33d870705e2069c6f4800d1b11006600580108027008c089400d822211c401340078026003400c8069002a15cc0034019801a02dc2bb80068027008406c8013005e008c0158025002a159c06a816503122e3400e830f01521b2400c868101a230446f180588043004c3be806a802700ac0178013004a00542b380d50aea17fc0608161017a0c3c01a8599026612cc2f5803700722ffc1e5805900f211c40888023058a18045b580ad00421dc201cc27700b900de2f585ff079a11cc73f8bff0bfa1a041658128806b0d442418074805f009400a8575005e004405a401d803a010403a8dee805f002c072402580d2008c0088035005e009401b402f8022004c17d811300621844006803700721984099808b0a7600bc6d980d300aa0d446e087070d1e3ba410b40398b12040201bc0d50ad602da012c4bf004900d60e983c70c2200d4146807c806b1d6406c40138026037a015c0b1002715c400980b6804b011c01e40138ada005401d856d014a0052005c0690012009401a80370016)) (q (ReplayFast.packedGroup 2 0x3542be8005015201442ef80190036001c001808b001e002405b85310065003e2be80a9003603944c68134801b02ac14685df0dee1a245a7899f0b8204cc1f38309027e13740218014800b008c0028031051a0624003801900620a34016800f01ca044c00685e1051a037c06880b7025a035401485ed003a) (q (ReplayFast.packedGroup 1 0x2a408285e10006006c00386050cc6002c072801f0c59000e06a80050036001c02885df015215f400180d901de016c383800d0026006400480108007) (ReplayFast.packedGroup 0 0x10032037c01180050062000c02480b6800700c401180d1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30162 : (runProg 6 (evenMask 217) (s30162,get4 s30162 0) p30162).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h63 h64 h66 h69 h82 h94 h96 h97 h100 h107 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u127 := (R u63 Z3211 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s30162 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4924 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1027,(R (R Z5514 u32 32) u96 96),Z1027,Z1027⟩,⟨(R u107 Z2225 107),Z7844,(R u107 Z2225 107),(R u107 Z2225 107)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z368 71),Z5059,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1274 121),(R Z5745 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u107 Z2434 107),Z3707⟩,⟨⟨Z585,Z5229,Z585,Z585⟩,⟨(R (R Z1604 u96 96) u127 127),Z6788,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,Z2660,Z3879⟩,⟨⟨Z788,Z5375,Z788,Z788⟩,⟨(R (R Z1971 u110 110) u118 118),Z7258,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z2832,Z4743⟩⟩,⟨⟨⟨Z162,Z4955,Z162,Z162⟩,⟨Z1076,(R (R Z5604 u32 32) u96 96),Z1076,Z1076⟩,(R u36 Z2256 36),Z3351⟩,⟨⟨Z440,(R Z5100 u124 124),Z440,Z440⟩,⟨(R u28 Z1349 28),(R Z5784 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u128 Z2488 128),Z3758⟩,⟨⟨Z635,Z5264,Z635,Z635⟩,⟨(R u107 Z1808 107),Z6859,(R u107 Z1808 107),(R u107 Z1808 107)⟩,(R u36 Z2676 36),Z4058⟩,⟨⟨(R u65 Z849 65),(R Z5406 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z7459,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2899 u64 64),Z4803⟩⟩,⟨⟨⟨Z293,(R (R Z4987 u32 32) u96 96),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R Z5632 u32 32) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2306,Z3475⟩,⟨⟨Z485,Z5150,Z485,Z485⟩,⟨(R u28 Z1410 28),Z5844,(R u28 Z1410 28),(R u28 Z1410 28)⟩,(R u121 Z2542 121),Z3801⟩,⟨⟨Z677,(R Z5296 u124 124),Z677,Z677⟩,⟨(R u36 Z1833 36),Z6990,(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R (R Z2717 u100 100) u124 124),Z4302⟩,⟨⟨(R u82 (R Z913 u66 66) 82),(R (R Z5439 u32 32) u96 96),(R u82 (R Z913 u66 66) 82),(R u82 (R Z913 u66 66) 82)⟩,⟨(R Z2077 u100 100),Z7668,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u57 Z2940 57),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5029,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1221,Z5710,Z1221,Z1221⟩,(R u62 Z2356 62),Z3594⟩,⟨⟨(R u28 Z552 28),Z5200,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R Z1499 u125 125),Z6585,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2619,Z3840⟩,⟨⟨(R u71 Z736 71),(R Z5338 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1905,Z7151,Z1905,Z1905⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4458 u32 32) u96 96)⟩,⟨⟨Z967,Z5481,Z967,Z967⟩,⟨Z2151,Z7790,Z2151,Z2151⟩,(R u62 (R u57 Z2972 57) 62),Z4886⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4937,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,⟨Z1053,(R (R Z5518 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u107 Z2233 107),Z7852,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z389 1),Z5066,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z5761,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2454,Z3713⟩,⟨⟨(R Z595 u92 92),(R (R Z5237 u32 32) u96 96),(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1712,Z6816,Z1712,Z1712⟩,Z2664,Z3883⟩,⟨⟨Z802,(R Z5380 u124 124),Z802,Z802⟩,⟨(R (R Z1976 u110 110) u118 118),Z7264,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z2852,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z4960,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R Z1102 u18 18),(R (R Z5610 u32 32) u96 96),(R Z1102 u18 18),(R Z1102 u18 18)⟩,(R u36 Z2260 36),Z3386⟩,⟨⟨Z456,(R (R Z5116 u32 32) u96 96),Z456,Z456⟩,⟨(R Z1390 u92 92),(R Z5821 u124 124),(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2498,Z3762⟩,⟨⟨(R Z646 u69 69),Z5270,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u36 Z1821 36),Z6867,(R u36 Z1821 36),(R u36 Z1821 36)⟩,(R u36 Z2680 36),(R (R Z4138 u32 32) u96 96)⟩,⟨⟨(R u65 Z856 65),(R Z5413 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2030,Z7484,Z2030,Z2030⟩,Z2910,(R Z4811 u124 124)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5005,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u71 Z1172 71),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2319 u61 61),Z3522⟩,⟨⟨(R Z491 u66 66),Z5175,(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1458,Z5854,Z1458,Z1458⟩,(R Z2556 u97 97),Z3808⟩,⟨⟨Z683,Z5304,Z683,Z683⟩,⟨(R u36 Z1837 36),Z7049,(R u36 Z1837 36),(R u36 Z1837 36)⟩,Z2722,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z917,Z5456,Z917,Z917⟩,⟨(R Z2082 u100 100),Z7700,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u57 Z2947 57),(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z5037,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u96 96),Z5714,(R Z1230 u96 96),(R Z1230 u96 96)⟩,(R u62 Z2364 62),Z3610⟩,⟨⟨(R u28 Z558 28),Z5205,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u62 Z1518 62),Z6744,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2634,Z3860⟩,⟨⟨(R u71 Z745 71),(R (R Z5345 u32 32) u96 96),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1921 u69 69),Z7193,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R u62 Z2780 62),Z4541⟩,⟨⟨(R u28 Z978 28),Z5485,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2162,Z7799,Z2162,Z2162⟩,(R u57 Z3022 57),(R Z4896 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4942,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1060,Z5574,Z1060,Z1060⟩,(R u107 Z2238 107),(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨(R u65 Z421 65),Z5074,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1291 28),Z5769,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2461,Z3737⟩,⟨⟨Z599,(R (R Z5242 u32 32) u96 96),Z599,Z599⟩,⟨Z1729,Z6848,Z1729,Z1729⟩,Z2668,Z3974⟩,⟨⟨(R Z809 u96 96),Z5393,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u7 Z1997 7),Z7273,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2858,(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4971,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5614 u32 32) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,(R u107 Z2272 107),Z3415⟩,⟨⟨Z469,(R (R Z5121 u32 32) u96 96),Z469,Z469⟩,⟨(R u28 Z1396 28),Z5829,(R u28 Z1396 28),(R u28 Z1396 28)⟩,Z2507,Z3778⟩,⟨⟨Z652,(R Z5275 u124 124),Z652,Z652⟩,⟨(R u36 Z1825 36),Z6881,(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u36 Z2685 36),(R Z4246 u124 124)⟩,⟨⟨(R u82 Z895 82),Z5427,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z2044,Z7597,Z2044,Z2044⟩,(R u128 Z2921 128),(R (R Z4827 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z5010 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R (R (R Z5641 u32 32) u96 96) u124 124),Z1182,Z1182⟩,Z2336,Z3545⟩,⟨⟨(R u107 Z523 107),(R Z5181 u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1472 u61 61),(R Z5860 u124 124),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2584 u18 18),Z3828⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5310 u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1871,Z7077,Z1871,Z1871⟩,(R Z2743 u61 61),(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z942,Z5461,Z942,Z942⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7728,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u121 Z2957 121),Z4863⟩⟩,⟨⟨⟨Z360,Z5044,Z360,Z360⟩,⟨Z1235,Z5729,Z1235,Z1235⟩,Z2401,Z3644⟩,⟨⟨(R u28 Z565 28),Z5211,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u63 Z1566 63),Z6755,(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2642,Z3866⟩,⟨⟨(R u71 Z751 71),(R (R Z5349 u32 32) u96 96),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1933,Z7198,Z1933,Z1933⟩,(R u62 Z2787 62),(R Z4582 u124 124)⟩,⟨⟨(R u28 Z990 28),(R Z5492 u124 124),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7810,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u121 (R u107 Z3058 107) 121),Z4907⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4948,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u69 69),(R (R Z5600 u32 32) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,Z2242,Z3333⟩,⟨⟨(R u65 Z428 65),(R Z5086 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z5776,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,(R Z2477 u64 64),Z3754⟩,⟨⟨Z628,Z5258,Z628,Z628⟩,⟨(R (R (R Z1762 u66 66) u97 97) u100 100),Z6854,(R (R (R Z1762 u66 66) u97 97) u100 100),(R (R (R Z1762 u66 66) u97 97) u100 100)⟩,(R u36 Z2672 36),(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5399,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u71 Z2013 71),Z7368,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R Z2875 u127 127),Z4792⟩⟩,⟨⟨⟨Z268,(R (R Z4983 u32 32) u96 96),Z268,Z268⟩,⟨(R u7 Z1149 7),(R (R Z5627 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,Z3452⟩,⟨⟨Z476,(R (R (R Z5125 u32 32) u96 96) u124 124),Z476,Z476⟩,⟨(R u28 Z1403 28),(R Z5835 u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,(R u57 Z2524 57),Z3784⟩,⟨⟨Z658,(R Z5290 u124 124),Z658,Z658⟩,⟨(R u36 Z1829 36),Z6900,(R u36 Z1829 36),(R u36 Z1829 36)⟩,Z2699,Z4274⟩,⟨⟨(R u82 Z903 82),(R (R Z5435 u32 32) u96 96),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z2058,Z7625,Z2058,Z2058⟩,(R u57 Z2933 57),(R (R Z4832 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u32 32),(R (R Z5647 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,(R (R Z2345 u110 110) u125 125),Z3568⟩,⟨⟨(R u107 Z538 107),Z5193,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6041,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u82 Z2596 82),Z3833⟩,⟨⟨(R u7 Z714 7),Z5323,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1885,Z7113,Z1885,Z1885⟩,Z2761,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨Z958,Z5467,Z958,Z958⟩,⟨(R u121 (R u107 Z2125 107) 121),Z7778,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4880⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z5052 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1265 121),(R Z5736 u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u107 Z2428 107),Z3671⟩,⟨⟨Z577,Z5218,Z577,Z577⟩,⟨(R Z1600 u96 96),Z6760,(R Z1600 u96 96),(R Z1600 u96 96)⟩,Z2647,Z3875⟩,⟨⟨Z773,Z5366,Z773,Z773⟩,⟨Z1951,Z7225,Z1951,Z1951⟩,Z2825,(R Z4714 u124 124)⟩,⟨⟨(R u82 Z1008 82),Z5503,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7825,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u28 Z3091 28),Z4917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1032,(R (R Z5515 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u107 Z2228 107),Z7845,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z369 71),(R (R Z5060 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),Z5747,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u107 Z2438 107),Z3708⟩,⟨⟨Z587,Z5232,Z587,Z587⟩,⟨(R Z1605 u127 127),Z6789,(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2661,Z3880⟩,⟨⟨Z795,Z5376,Z795,Z795⟩,⟨(R Z1973 u118 118),Z7260,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u63 Z2836 63),Z4745⟩⟩,⟨⟨⟨Z184,Z4956,Z184,Z184⟩,⟨Z1078,(R (R Z5605 u32 32) u96 96),Z1078,Z1078⟩,(R u36 Z2257 36),Z3355⟩,⟨⟨Z450,(R (R Z5102 u32 32) u96 96),Z450,Z450⟩,⟨Z1384,(R Z5786 u124 124),Z1384,Z1384⟩,Z2489,Z3759⟩,⟨⟨Z638,Z5265,Z638,Z638⟩,⟨(R (R Z1814 u97 97) u100 100),Z6861,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,Z2677,(R (R Z4070 u32 32) u96 96)⟩,⟨⟨(R u65 Z851 65),Z5408,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z7463,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z2900 u64 64),Z4806⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),(R (R Z4988 u32 32) u96 96),(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u71 Z1167 71),(R (R Z5633 u32 32) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2313,Z3498⟩,⟨⟨(R Z487 u66 66),Z5168,(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R u28 Z1414 28),(R Z5845 u124 124),(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R u121 Z2544 121),Z3803⟩,⟨⟨Z678,Z5299,Z678,Z678⟩,⟨(R u36 Z1834 36),Z7007,(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R (R Z2718 u100 100) u124 124),(R Z4306 u124 124)⟩,⟨⟨(R u82 (R Z914 u66 66) 82),(R (R Z5440 u32 32) u96 96),(R u82 (R Z914 u66 66) 82),(R u82 (R Z914 u66 66) 82)⟩,⟨(R Z2078 u100 100),Z7678,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u57 Z2941 57),Z4851⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5032,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1224,Z5711,Z1224,Z1224⟩,(R u62 Z2358 62),Z3596⟩,⟨⟨(R u28 Z554 28),Z5201,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u62 Z1507 62),Z6714,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2620,Z3854⟩,⟨⟨(R u71 Z739 71),(R (R Z5341 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1911,Z7163,Z1911,Z1911⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4461 u32 32) u96 96) u124 124)⟩,⟨⟨Z969,Z5482,Z969,Z969⟩,⟨Z2157,Z7793,Z2157,Z2157⟩,Z3018,(R Z4887 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4938,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R (R (R Z5519 u32 32) u96 96) u124 124),Z1054,Z1054⟩,(R u107 Z2235 107),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z392 1),Z5068,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1282,Z5762,Z1282,Z1282⟩,Z2455,Z3715⟩,⟨⟨(R Z596 u92 92),(R (R Z5239 u32 32) u96 96),(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u36 Z1723 36),Z6824,(R u36 Z1723 36),(R u36 Z1723 36)⟩,Z2665,Z3884⟩,⟨⟨(R Z805 u96 96),Z5390,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u7 Z1986 7),Z7265,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2854,(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4962,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R u82 Z1103 82),(R (R Z5611 u32 32) u96 96),(R u82 Z1103 82),(R u82 Z1103 82)⟩,Z2261,Z3388⟩,⟨⟨Z459,(R (R Z5117 u32 32) u96 96),Z459,Z459⟩,⟨(R Z1391 u92 92),Z5825,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u128 Z2499 128),Z3763⟩,⟨⟨(R Z647 u69 69),Z5271,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u36 Z1822 36),Z6874,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2681,(R Z4182 u124 124)⟩,⟨⟨(R u82 Z891 82),(R (R Z5418 u32 32) u96 96),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R u36 Z2036 36),Z7573,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u128 Z2912 128),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5006,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R (R Z5638 u32 32) u96 96),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2320 u61 61),Z3528⟩,⟨⟨(R Z492 u66 66),(R Z5176 u124 124),(R Z492 u66 66),(R Z492 u66 66)⟩,⟨Z1459,(R Z5855 u124 124),Z1459,Z1459⟩,Z2560,Z3823⟩,⟨⟨Z689,(R Z5305 u124 124),Z689,Z689⟩,⟨(R u36 Z1838 36),Z7064,(R u36 Z1838 36),(R u36 Z1838 36)⟩,Z2731,(R Z4362 u124 124)⟩,⟨⟨Z921,Z5457,Z921,Z921⟩,⟨Z2083,Z7703,Z2083,Z2083⟩,(R (R u57 Z2948 57) u61 61),Z4860⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5038,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u96 96),(R Z5715 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u62 Z2365 62),Z3611⟩,⟨⟨(R u28 Z560 28),(R Z5206 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u62 Z1519 62),Z6749,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2635,Z3861⟩,⟨⟨(R u71 Z746 71),(R (R Z5346 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7194,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u62 Z2781 62),Z4562⟩,⟨⟨(R u28 Z979 28),Z5489,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2164,Z7801,Z2164,Z2164⟩,(R u63 (R u57 Z3029 57) 63),(R Z4899 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4944,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1064,Z5581,Z1064,Z1064⟩,(R u107 Z2239 107),(R u128 (R (R (R Z3315 u96 96) u124 124) u127 127) 128)⟩,⟨⟨(R u65 Z422 65),(R (R Z5075 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1300 28),Z5771,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2463,Z3738⟩,⟨⟨Z609,(R (R Z5243 u32 32) u96 96),Z609,Z609⟩,⟨Z1755,Z6849,Z1755,Z1755⟩,(R u36 Z2669 36),Z3986⟩,⟨⟨(R Z810 u96 96),(R Z5395 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u71 Z2007 71),Z7288,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2864,Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u107 Z2275 107),Z3427⟩,⟨⟨Z470,(R (R Z5122 u32 32) u96 96),Z470,Z470⟩,⟨(R u28 Z1397 28),(R Z5830 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u57 Z2509 57),Z3780⟩,⟨⟨Z653,Z5286,Z653,Z653⟩,⟨(R u36 Z1826 36),Z6883,(R u36 Z1826 36),(R u36 Z1826 36)⟩,(R u36 Z2686 36),(R (R Z4261 u32 32) u96 96)⟩,⟨⟨(R u82 Z897 82),(R Z5429 u124 124),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨(R u36 Z2047 36),Z7598,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u128 Z2922 128),(R (R Z4828 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5013,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1186,(R (R Z5643 u32 32) u96 96),Z1186,Z1186⟩,Z2339,Z3563⟩,⟨⟨Z525,(R Z5185 u124 124),Z525,Z525⟩,⟨Z1484,(R Z5864 u124 124),Z1484,Z1484⟩,(R Z2585 u18 18),Z3829⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5313,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1874,Z7078,Z1874,Z1874⟩,(R Z2744 u61 61),(R (R Z4426 u32 32) u96 96)⟩,⟨⟨Z945,(R Z5462 u124 124),Z945,Z945⟩,⟨(R u121 Z2115 121),Z7769,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121),Z4864⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z5045 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5730 u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2404 63),Z3656⟩,⟨⟨(R u28 Z566 28),Z5212,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1574 u32 32),Z6756,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2643,Z3868⟩,⟨⟨Z758,(R (R (R Z5350 u32 32) u96 96) u124 124),Z758,Z758⟩,⟨Z1945,Z7216,Z1945,Z1945⟩,(R u62 Z2789 62),(R Z4665 u124 124)⟩,⟨⟨(R u82 Z997 82),Z5495,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7812,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u121 Z3059 121),(R (R Z4908 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4950 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u69 69),(R (R Z5601 u32 32) u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u36 Z2253 36),Z3335⟩,⟨⟨(R u65 Z430 65),(R (R Z5089 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,(R Z5777 u124 124),Z1341,Z1341⟩,(R Z2478 u64 64),Z3755⟩,⟨⟨Z629,Z5260,Z629,Z629⟩,⟨(R (R Z1764 u66 66) u100 100),Z6855,(R (R Z1764 u66 66) u100 100),(R (R Z1764 u66 66) u100 100)⟩,Z2673,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5401 u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u71 Z2016 71),Z7442,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R Z2876 u127 127),(R Z4797 u124 124)⟩⟩,⟨⟨⟨Z287,(R (R Z4984 u32 32) u96 96),Z287,Z287⟩,⟨(R u71 Z1158 71),(R (R Z5628 u32 32) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2296,Z3456⟩,⟨⟨Z478,Z5141,Z478,Z478⟩,⟨(R u28 Z1404 28),Z5840,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u57 Z2525 57),Z3786⟩,⟨⟨Z663,Z5292,Z663,Z663⟩,⟨(R u36 Z1830 36),Z6928,(R u36 Z1830 36),(R u36 Z1830 36)⟩,Z2705,Z4286⟩,⟨⟨(R u82 Z905 82),(R (R Z5436 u32 32) u96 96),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z2059,Z7630,Z2059,Z2059⟩,(R u57 Z2935 57),(R (R Z4833 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5017,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1212,(R (R (R Z5648 u32 32) u96 96) u124 124),Z1212,Z1212⟩,(R (R Z2346 u110 110) u125 125),Z3570⟩,⟨⟨Z540,Z5194,Z540,Z540⟩,⟨(R (R Z1496 u94 94) u125 125),Z6513,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u82 Z2602 82),Z3835⟩,⟨⟨(R u7 Z720 7),(R (R Z5327 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,Z7126,Z1893,Z1893⟩,Z2764,(R (R Z4446 u32 32) u96 96)⟩,⟨⟨Z961,Z5469,Z961,Z961⟩,⟨(R u121 Z2128 121),Z7780,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u62 (R u57 Z2966 57) 62),Z4883⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z5054 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1268 121),Z5739,(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2429,Z3672⟩,⟨⟨Z579,Z5219,Z579,Z579⟩,⟨(R (R Z1601 u96 96) u127 127),Z6784,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,Z2649,Z3876⟩,⟨⟨(R Z779 u32 32),Z5367,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1954,Z7233,Z1954,Z1954⟩,Z2826,Z4736⟩,⟨⟨(R u82 Z1012 82),(R Z5504 u124 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u107 Z2217 107),Z7828,(R u107 Z2217 107),(R u107 Z2217 107)⟩,(R Z3092 u64 64),(R Z4919 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4934,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5516 u32 32) u96 96),Z1044,Z1044⟩,⟨(R u107 Z2230 107),Z7846,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z370 71),Z5062,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R Z5748 u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 Z2440 107),Z3710⟩,⟨⟨(R Z593 u92 92),(R Z5233 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u1 Z1672 1),Z6807,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2662,Z3881⟩,⟨⟨Z797,Z5378,Z797,Z797⟩,⟨(R (R Z1974 u110 110) u118 118),Z7261,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u63 Z2839 63),Z4747⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4958,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R Z1098 u18 18),(R (R (R Z5606 u32 32) u96 96) u124 124),(R Z1098 u18 18),(R Z1098 u18 18)⟩,Z2258,Z3375⟩,⟨⟨Z452,Z5107,Z452,Z452⟩,⟨(R Z1388 u92 92),Z5819,(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u128 Z2490 128),Z3760⟩,⟨⟨Z641,(R Z5266 u124 124),Z641,Z641⟩,⟨(R u36 Z1819 36),Z6864,(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R u36 Z2678 36),Z4082⟩,⟨⟨(R u65 Z853 65),(R Z5410 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z7464,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2904 u64 64),Z4807⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R (R (R Z4989 u32 32) u96 96) u124 124),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u71 Z1169 71),(R (R Z5634 u32 32) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2316 u61 61),Z3501⟩,⟨⟨(R Z488 u66 66),Z5169,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1447,(R Z5848 u124 124),Z1447,Z1447⟩,(R u121 Z2548 121),Z3805⟩,⟨⟨Z679,Z5300,Z679,Z679⟩,⟨(R u36 Z1835 36),Z7029,(R u36 Z1835 36),(R u36 Z1835 36)⟩,Z2719,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R u82 (R Z915 u66 66) 82),(R (R (R Z5441 u32 32) u96 96) u124 124),(R u82 (R Z915 u66 66) 82),(R u82 (R Z915 u66 66) 82)⟩,⟨(R Z2079 u100 100),Z7680,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u57 Z2945 57),Z4852⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5033,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1227,Z5712,Z1227,Z1227⟩,(R u62 Z2360 62),Z3606⟩,⟨⟨(R u28 Z556 28),Z5202,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u62 Z1509 62),Z6731,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2623,Z3858⟩,⟨⟨(R u71 Z740 71),(R (R Z5342 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1919 u69 69) u97 97),Z7164,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u62 Z2774 62),(R (R (R Z4462 u32 32) u96 96) u124 124)⟩,⟨⟨Z970,Z5483,Z970,Z970⟩,⟨Z2159,Z7796,Z2159,Z2159⟩,(R u63 (R u57 Z3019 57) 63),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z4939 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1056,Z5543,Z1056,Z1056⟩,(R u107 Z2236 107),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z415 65),Z5070,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,(R Z5766 u124 124),Z1288,Z1288⟩,Z2456,Z3733⟩,⟨⟨(R Z597 u92 92),(R (R Z5240 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u36 Z1724 36),Z6830,(R u36 Z1724 36),(R u36 Z1724 36)⟩,Z2666,Z3885⟩,⟨⟨(R Z807 u96 96),Z5391,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u7 Z1987 7),Z7267,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2855,Z4761⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4966 u32 32) u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1108 82),(R (R Z5612 u32 32) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,(R u36 Z2262 36),Z3399⟩,⟨⟨Z461,(R (R Z5119 u32 32) u96 96),Z461,Z461⟩,⟨(R Z1392 u92 92),(R Z5826 u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u128 Z2500 128),Z3775⟩,⟨⟨(R Z650 u69 69),Z5273,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u36 Z1823 36),Z6876,(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R u36 Z2682 36),(R (R Z4202 u32 32) u96 96)⟩,⟨⟨(R u82 Z892 82),Z5421,(R u82 Z892 82),(R u82 Z892 82)⟩,⟨(R u36 Z2041 36),Z7579,(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u128 Z2913 128),Z4816⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5007,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R (R Z5639 u32 32) u96 96),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2332,Z3531⟩,⟨⟨Z514,Z5178,Z514,Z514⟩,⟨(R Z1469 u61 61),Z5857,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2581,Z3826⟩,⟨⟨(R Z699 u94 94),Z5307,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u36 Z1839 36),Z7067,(R u36 Z1839 36),(R u36 Z1839 36)⟩,(R Z2740 u61 61),(R (R Z4370 u32 32) u96 96)⟩,⟨⟨Z926,Z5458,Z926,Z926⟩,⟨(R u57 Z2089 57),Z7716,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2955 121),Z4861⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5039,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u96 96),Z5725,(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u62 Z2367 62),Z3613⟩,⟨⟨(R u28 Z562 28),Z5208,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 Z1520 62),Z6751,(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2637,Z3862⟩,⟨⟨(R u71 Z748 71),(R (R Z5347 u32 32) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7195,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u62 Z2783 62),Z4566⟩,⟨⟨(R u28 Z987 28),Z5490,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2171,Z7808,Z2171,Z2171⟩,(R u63 (R u57 Z3031 57) 63),(R Z4901 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4945,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1067,(R Z5584 u124 124),Z1067,Z1067⟩,(R u107 Z2240 107),Z3323⟩,⟨⟨(R u65 Z424 65),Z5081,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1313 u18 18),(R Z5772 u124 124),(R Z1313 u18 18),(R Z1313 u18 18)⟩,Z2472,Z3739⟩,⟨⟨Z620,(R (R Z5244 u32 32) u96 96),Z620,Z620⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),Z6851,(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩,Z2670,Z3990⟩,⟨⟨(R u1 Z823 1),Z5397,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2010 71),Z7303,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2872 u127 127),(R Z4782 u124 124)⟩⟩,⟨⟨⟨Z247,(R (R Z4980 u32 32) u96 96),Z247,Z247⟩,⟨(R u7 Z1141 7),(R (R Z5625 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2281,Z3428⟩,⟨⟨Z472,(R (R Z5123 u32 32) u96 96),Z472,Z472⟩,⟨(R u28 Z1398 28),Z5832,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u57 Z2512 57),Z3782⟩,⟨⟨Z654,Z5288,Z654,Z654⟩,⟨(R u36 Z1827 36),Z6892,(R u36 Z1827 36),(R u36 Z1827 36)⟩,Z2693,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R u82 Z899 82),(R (R Z5432 u32 32) u96 96),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z2048 36),Z7601,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u128 Z2924 128),(R (R Z4830 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1189,(R (R Z5644 u32 32) u96 96),Z1189,Z1189⟩,(R (R Z2342 u110 110) u125 125),Z3564⟩,⟨⟨(R u107 Z529 107),(R Z5188 u124 124),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1485,(R Z5866 u124 124),Z1485,Z1485⟩,(R Z2586 u18 18),Z3830⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5314 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1877,Z7079,Z1877,Z1877⟩,(R Z2745 u61 61),(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z948,Z5465,Z948,Z948⟩,⟨(R u121 Z2119 121),Z7771,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2962 121),Z4865⟩⟩,⟨⟨⟨(R u71 Z362 71),Z5047,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1242 57),Z5732,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u63 Z2415 63),Z3658⟩,⟨⟨Z573,Z5214,Z573,Z573⟩,⟨Z1590,Z6757,Z1590,Z1590⟩,Z2644,Z3873⟩,⟨⟨Z762,Z5363,Z762,Z762⟩,⟨Z1949,Z7218,Z1949,Z1949⟩,(R u62 Z2790 62),(R Z4666 u124 124)⟩,⟨⟨(R u82 Z999 82),Z5496,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R Z2186 u122 122),Z7813,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u121 (R u107 Z3060 107) 121),Z4910⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u69 69),(R (R Z5602 u32 32) u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2254,Z3337⟩,⟨⟨(R u65 Z431 65),Z5095,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1346 28),(R Z5781 u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2480 u64 64),Z3756⟩,⟨⟨Z631,Z5261,Z631,Z631⟩,⟨Z1765,Z6856,Z1765,Z1765⟩,(R u36 Z2674 36),Z4010⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5404,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u71 Z2018 71),Z7453,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z2877 u127 127),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨Z288,(R (R Z4985 u32 32) u96 96),Z288,Z288⟩,⟨(R u71 Z1161 71),(R (R Z5629 u32 32) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2297,Z3458⟩,⟨⟨Z479,Z5145,Z479,Z479⟩,⟨(R u28 Z1408 28),(R Z5841 u124 124),(R u28 Z1408 28),(R u28 Z1408 28)⟩,(R u121 Z2535 121),Z3787⟩,⟨⟨Z667,Z5293,Z667,Z667⟩,⟨(R u36 Z1831 36),Z6937,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R (R Z2713 u100 100) u124 124),Z4290⟩,⟨⟨(R u82 Z908 82),(R (R Z5437 u32 32) u96 96),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z2071,Z7659,Z2071,Z2071⟩,(R u57 Z2936 57),(R (R Z4834 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z5018,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1215,(R (R (R Z5650 u32 32) u96 96) u124 124),Z1215,Z1215⟩,(R u62 Z2351 62),Z3589⟩,⟨⟨Z546,(R (R Z5195 u32 32) u96 96),Z546,Z546⟩,⟨(R (R Z1497 u94 94) u125 125),Z6573,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R (R Z2607 u118 118) u122 122),Z3837⟩,⟨⟨(R u7 Z725 7),Z5330,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1899,Z7137,Z1899,Z1899⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4450 u32 32) u96 96)⟩,⟨⟨Z964,Z5470,Z964,Z964⟩,⟨Z2136,Z7786,Z2136,Z2136⟩,(R u62 (R u57 Z2970 57) 62),Z4884⟩⟩,⟨⟨⟨(R u71 Z366 71),Z5057,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1270 121),Z5740,(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2431,Z3675⟩,⟨⟨Z581,(R Z5220 u124 124),Z581,Z581⟩,⟨(R (R Z1602 u96 96) u127 127),Z6785,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,Z2652,Z3877⟩,⟨⟨(R Z781 u32 32),Z5370,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨Z1957,Z7246,Z1957,Z1957⟩,(R u63 Z2827 63),(R (R Z4738 u32 32) u96 96)⟩,⟨⟨(R Z1021 u92 92),(R Z5506 u124 124),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u107 Z2219 107),Z7830,(R u107 Z2219 107),(R u107 Z2219 107)⟩,(R u62 Z3190 62),Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4935 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1051,(R (R Z5517 u32 32) u96 96),Z1051,Z1051⟩,⟨(R u107 Z2232 107),Z7848,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u63 Z3231 63)⟩,⟨⟨Z386,Z5065,Z386,Z386⟩,⟨(R u121 Z1279 121),(R Z5750 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2451 u127 127),Z3712⟩,⟨⟨Z594,(R (R Z5236 u32 32) u96 96),Z594,Z594⟩,⟨(R u1 Z1677 1),Z6809,(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2663,Z3882⟩,⟨⟨Z799,Z5379,Z799,Z799⟩,⟨(R (R Z1975 u110 110) u118 118),Z7263,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u63 Z2840 63),Z4748⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4959,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1101 u18 18),(R (R Z5609 u32 32) u96 96),(R Z1101 u18 18),(R Z1101 u18 18)⟩,(R u36 Z2259 36),Z3382⟩,⟨⟨Z453,Z5111,Z453,Z453⟩,⟨(R Z1389 u92 92),Z5820,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R u128 Z2497 128),Z3761⟩,⟨⟨Z644,Z5269,Z644,Z644⟩,⟨(R u36 Z1820 36),Z6865,(R u36 Z1820 36),(R u36 Z1820 36)⟩,Z2679,Z4130⟩,⟨⟨(R u65 Z854 65),Z5412,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2024,Z7465,Z2024,Z2024⟩,(R u128 Z2909 128),Z4808⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5002,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u71 Z1171 71),(R (R Z5635 u32 32) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2318 u61 61),Z3505⟩,⟨⟨(R Z490 u66 66),Z5174,(R Z490 u66 66),(R Z490 u66 66)⟩,⟨Z1449,(R Z5850 u124 124),Z1449,Z1449⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨Z680,(R Z5301 u124 124),Z680,Z680⟩,⟨(R u36 Z1836 36),Z7038,(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2720,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z5454,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R Z2081 u100 100),Z7681,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z2946 57),Z4856⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z5034 u124 124),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1229 u96 96),Z5713,(R Z1229 u96 96),(R Z1229 u96 96)⟩,(R u62 Z2362 62),Z3609⟩,⟨⟨Z557,Z5204,Z557,Z557⟩,⟨(R u62 Z1510 62),Z6733,(R u62 Z1510 62),(R u62 Z1510 62)⟩,Z2632,Z3859⟩,⟨⟨(R u71 Z742 71),(R (R Z5344 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1920 u69 69) u97 97),Z7167,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u62 Z2777 62),(R (R (R Z4463 u32 32) u96 96) u124 124)⟩,⟨⟨(R u28 Z975 28),Z5484,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2161,Z7798,Z2161,Z2161⟩,(R u57 Z3020 57),(R Z4892 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4941,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,Z5548,Z1058,Z1058⟩,(R u107 Z2237 107),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z5071 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1289 28),Z5768,(R u28 Z1289 28),(R u28 Z1289 28)⟩,Z2459,Z3735⟩,⟨⟨(R Z598 u92 92),(R (R Z5241 u32 32) u96 96),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u36 Z1726 36),Z6837,(R u36 Z1726 36),(R u36 Z1726 36)⟩,Z2667,Z3886⟩,⟨⟨(R Z808 u96 96),Z5392,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u7 Z1992 7),Z7268,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2857,Z4769⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4969,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u82 Z1114 82),(R (R Z5613 u32 32) u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,(R u107 Z2269 107),Z3413⟩,⟨⟨Z467,(R (R Z5120 u32 32) u96 96),Z467,Z467⟩,⟨Z1393,Z5828,Z1393,Z1393⟩,(R Z2502 u110 110),Z3776⟩,⟨⟨(R Z651 u69 69),Z5274,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u36 Z1824 36),Z6879,(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R u36 Z2683 36),Z4242⟩,⟨⟨(R u82 Z894 82),Z5424,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R u36 Z2042 36),Z7586,(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z2914,(R Z4824 u124 124)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5009,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,(R (R Z5640 u32 32) u96 96),Z1177,Z1177⟩,Z2334,Z3534⟩,⟨⟨Z522,Z5180,Z522,Z522⟩,⟨(R Z1470 u61 61),(R Z5858 u124 124),(R Z1470 u61 61),(R Z1470 u61 61)⟩,(R Z2582 u18 18),Z3827⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5308 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u36 Z1844 36),Z7073,(R u36 Z1844 36),(R u36 Z1844 36)⟩,(R Z2741 u61 61),(R Z4414 u124 124)⟩,⟨⟨Z938,Z5460,Z938,Z938⟩,⟨(R u57 Z2093 57),Z7725,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u121 Z2956 121),Z4862⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z5040 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1234 u96 96),Z5728,(R Z1234 u96 96),(R Z1234 u96 96)⟩,(R u62 Z2368 62),Z3620⟩,⟨⟨(R u28 Z563 28),(R (R Z5209 u32 32) u96 96),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1553,Z6753,Z1553,Z1553⟩,Z2640,Z3863⟩,⟨⟨(R u71 Z749 71),(R (R Z5348 u32 32) u96 96),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1926,Z7197,Z1926,Z1926⟩,(R u62 Z2786 62),Z4574⟩,⟨⟨(R u28 Z988 28),Z5491,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2177,Z7809,Z2177,Z2177⟩,(R u57 Z3033 57),Z4904⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4947,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1070 u69 69),(R (R Z5598 u32 32) u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u107 Z2241 107),Z3326⟩,⟨⟨(R u65 Z427 65),Z5084,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u82 Z1322 82),Z5775,(R u82 Z1322 82),(R u82 Z1322 82)⟩,(R Z2475 u64 64),Z3752⟩,⟨⟨Z626,(R (R (R Z5245 u32 32) u96 96) u124 124),Z626,Z626⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z6852,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,Z2671,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨(R u1 Z828 1),Z5398,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u71 Z2012 71),Z7351,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R Z2873 u127 127),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R (R Z4981 u32 32) u96 96),Z267,Z267⟩,⟨(R u7 Z1143 7),(R (R Z5626 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2294 u100 100) u124 124),Z3446⟩,⟨⟨Z473,(R (R Z5124 u32 32) u96 96),Z473,Z473⟩,⟨(R u28 Z1402 28),(R Z5833 u124 124),(R u28 Z1402 28),(R u28 Z1402 28)⟩,(R u57 Z2518 57),Z3783⟩,⟨⟨Z657,Z5289,Z657,Z657⟩,⟨(R u36 Z1828 36),Z6897,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2696,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨(R u82 Z901 82),(R (R Z5433 u32 32) u96 96),(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R u36 Z2049 36),Z7603,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R Z2927 u118 118),(R (R Z4831 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1195,(R (R (R Z5645 u32 32) u96 96) u124 124),Z1195,Z1195⟩,(R (R Z2344 u110 110) u125 125),Z3566⟩,⟨⟨(R u107 Z535 107),(R Z5190 u124 124),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1487,(R Z5869 u124 124),Z1487,Z1487⟩,(R u82 Z2590 82),Z3832⟩,⟨⟨(R u7 Z713 7),Z5320,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1879,Z7081,Z1879,Z1879⟩,Z2758,(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z952,Z5466,Z952,Z952⟩,⟨(R u121 (R u107 Z2121 107) 121),Z7777,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u121 Z2963 121),(R Z4866 u124 124)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z5049 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1248 57),Z5734,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2423 u43 43),Z3663⟩,⟨⟨Z574,Z5215,Z574,Z574⟩,⟨Z1591,Z6759,Z1591,Z1591⟩,Z2646,Z3874⟩,⟨⟨Z771,Z5365,Z771,Z771⟩,⟨Z1950,Z7223,Z1950,Z1950⟩,(R u62 Z2792 62),(R Z4667 u124 124)⟩,⟨⟨(R u82 Z1000 82),(R Z5501 u124 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7823,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u28 Z3081 28),Z4914⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z4953 u32 32) u96 96),Z141,Z141⟩,⟨(R Z1075 u69 69),(R (R Z5603 u32 32) u96 96),(R Z1075 u69 69),(R Z1075 u69 69)⟩,Z2255,Z3341⟩,⟨⟨Z436,Z5098,Z436,Z436⟩,⟨(R u28 Z1347 28),Z5783,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u128 Z2486 128),Z3757⟩,⟨⟨Z632,Z5262,Z632,Z632⟩,⟨(R Z1791 u43 43),Z6858,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2675,(R Z4042 u124 124)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5405,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u71 Z2019 71),Z7456,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2878,Z4802⟩⟩,⟨⟨⟨Z289,(R (R Z4986 u32 32) u96 96),Z289,Z289⟩,⟨(R u71 Z1163 71),(R (R (R Z5630 u32 32) u96 96) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2304,Z3469⟩,⟨⟨Z482,(R Z5146 u124 124),Z482,Z482⟩,⟨(R u28 Z1409 28),Z5843,(R u28 Z1409 28),(R u28 Z1409 28)⟩,(R u121 Z2538 121),Z3789⟩,⟨⟨Z675,Z5294,Z675,Z675⟩,⟨(R u36 Z1832 36),Z6942,(R u36 Z1832 36),(R u36 Z1832 36)⟩,(R (R Z2716 u100 100) u124 124),Z4298⟩,⟨⟨(R u82 (R Z911 u66 66) 82),(R (R Z5438 u32 32) u96 96),(R u82 (R Z911 u66 66) 82),(R u82 (R Z911 u66 66) 82)⟩,⟨Z2072,Z7662,Z2072,Z2072⟩,(R u57 Z2939 57),(R (R Z4835 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5019 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1220,Z5709,Z1220,Z1220⟩,(R u62 Z2354 62),Z3591⟩,⟨⟨(R u28 Z549 28),Z5197,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6581,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2613,Z3839⟩,⟨⟨(R u71 Z733 71),Z5332,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1900,Z7149,Z1900,Z1900⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4454 u32 32) u96 96)⟩,⟨⟨Z966,(R Z5471 u124 124),Z966,Z966⟩,⟨Z2145,Z7787,Z2145,Z2145⟩,(R u62 (R u57 Z2971 57) 62),Z4885⟩⟩,⟨⟨⟨(R u71 Z367 71),Z5058,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 Z1271 121),(R Z5741 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u107 Z2432 107),Z3677⟩,⟨⟨Z583,(R (R Z5222 u32 32) u96 96),Z583,Z583⟩,⟨(R (R Z1603 u96 96) u127 127),Z6786,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,Z2655,Z3878⟩,⟨⟨Z785,Z5374,Z785,Z785⟩,⟨Z1963,Z7257,Z1963,Z1963⟩,(R u63 Z2830 63),Z4741⟩,⟨⟨Z1023,(R (R Z5511 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u107 Z2221 107),Z7834,(R u107 Z2221 107),(R u107 Z2221 107)⟩,(R u62 Z3191 62),Z4922⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30162 ok30162)
