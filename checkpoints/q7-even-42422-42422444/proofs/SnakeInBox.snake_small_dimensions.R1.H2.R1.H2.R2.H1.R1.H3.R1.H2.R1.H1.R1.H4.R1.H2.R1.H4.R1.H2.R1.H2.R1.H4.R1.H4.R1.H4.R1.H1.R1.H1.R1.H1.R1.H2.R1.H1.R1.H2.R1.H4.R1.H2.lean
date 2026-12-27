import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s36741 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 1026915279751708712) (lf 12013854883) (lf 12013854883)) (node (lf 13893165251) (lf 125359358771296) (lf 13893165251) (lf 13893165251)) (node (lf 1099008067021611172) (lf 8560054939110678544396) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 684626317392527492) (lf 3416479) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416811) (lf 9150449846254446313516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062970472298815690) (lf 134701180977188) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1941677) (lf 792716002353086486) (lf 1941677) (lf 1941677))) (node (node (lf 14026940553) (lf 136348502523956) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 15435874356) (lf 3557187619) (lf 3557187619)) (node (lf 102762974726248130400632900) (lf 7010429355525432049672) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105565) (lf 1044925280483475492) (lf 2105565) (lf 2105565))) (node (node (lf 14698143899) (lf 16643981323) (lf 14698143899) (lf 14698143899)) (node (lf 140200686117051) (lf 8412697192288196706376) (lf 140200686117051) (lf 140200686117051)) (node (lf 53332690034767) (lf 909801896486141960) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293463) (lf 122058139484248) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1138823) (lf 3342681) (lf 1138823) (lf 1138823)) (node (lf 125905692565637) (lf 12885426216) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874309) (lf 134705744666728) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 936825694213242892) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 9887797105876965343236) (lf 1026904284635267083) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 1103509463463952426) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 828753601236353050) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416508055) (lf 8412634134196832010298) (lf 12416508055) (lf 12416508055)) (node (lf 14094483606) (lf 6493947543058389352456) (lf 14094483606) (lf 14094483606)) (node (lf 140203773386943) (lf 1071957877524906022) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1220749) (lf 9371720692151699734552) (lf 1220749) (lf 1220749)) (node (lf 21475369022) (lf 8043735291414593568844) (lf 21475369022) (lf 21475369022)) (node (lf 140202833862815) (lf 1044909887320686600) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326247) (lf 999913472794427460) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409392645) (lf 3375461) (lf 1409392645) (lf 1409392645)) (node (lf 15503581351) (lf 1117009263874179112) (lf 15503581351) (lf 15503581351)) (node (lf 127556839325832) (lf 1103512759717183496) (lf 127556839325832) (lf 127556839325832)) (node (lf 57731139051561) (lf 747678907909849108) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647179) (lf 126453166161960) (lf 647179) (lf 647179)) (node (lf 7449468967) (lf 1026926274868150324) (lf 7449468967) (lf 7449468967)) (node (lf 114912858317001) (lf 134706147819630) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 6494001601647080685604) (lf 1859795) (lf 1859795))) (node (node (lf 10256524826167014998022) (lf 1117004866834595916) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 136351925076026) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794139) (lf 8560027915313891016712) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 936849889374634032) (lf 3260675) (lf 3260675))) (node (node (lf 1564831) (lf 9371846792941266337816) (lf 1564831) (lf 1564831)) (node (lf 4765294659) (lf 126457528238156) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 8191020978444014092300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 1044957166320730200) (lf 3244337) (lf 3244337)))) (node (node (node (lf 319495) (lf 3342703) (lf 319495) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1144050653250650152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8043708269824413548682) (lf 1103509461987557396) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 15906463915) (lf 891794095985967124) (lf 15906463915) (lf 15906463915))) (node (node (lf 1695903) (lf 11543830572) (lf 1695903) (lf 1695903)) (node (lf 35737416605737) (lf 1026937269984591924) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 134706147213400) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583272) (lf 8560081973902582349860) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1261056275853246472) (lf 1026943867054456843) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1548475) (lf 126456722931776) (lf 1548475) (lf 1548475)) (node (lf 6241869909) (lf 7674638242969750470664) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 999895880608448560) (lf 3293453) (lf 3293453))) (node (node (lf 1843345) (lf 123155503644696) (lf 1843345) (lf 1843345)) (node (lf 97926090784102505085681668) (lf 9371972926716181774420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859747) (lf 6272631652368769122316) (lf 1859747) (lf 1859747)) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3391821) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 105557411659816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1646665) (lf 9371981940512506298464) (lf 1646665) (lf 1646665)) (node (lf 57731273252903) (lf 8560081960708442816524) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 900803498022609030) (lf 3539325) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 59926672416805) (lf 7822338316140471222316) (lf 59926672416805) (lf 59926672416805)) (node (lf 1062970472097464460) (lf 134702523793446) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1957999) (lf 855766398478565398) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 900822189115768890) (lf 1204243) (lf 1204243)) (node (lf 1466515) (lf 1144050653250650164) (lf 1466515) (lf 1466515)) (node (lf 102762974726248130400518164) (lf 666607517547266056) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007229) (lf 7305703377987562766374) (lf 2007229) (lf 2007229))) (node (node (lf 120409073901723) (lf 774702701744554008) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117039) (lf 123158724870216) (lf 140200686117039) (lf 140200686117039)) (node (lf 69825498701855) (lf 1044909887320522760) (lf 69825498701855) (lf 69825498701855)) (node (lf 3490073) (lf 1044939574134472766) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3490139) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 13422362664) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259970569) (lf 1103472077786349576) (lf 57729259970569) (lf 57729259970569)) (node (lf 1044962122311188646) (lf 7010438369321756573716) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 13758505101) (lf 1116976279532273688) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488486540) (lf 9371972904725949218860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040730831) (lf 1103490772168654896) (lf 16040730831) (lf 16040730831)) (node (lf 974931) (lf 792718201376342042) (lf 974931) (lf 974931))) (node (node (lf 10182836929063844724740) (lf 12885426187) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104465954128038) (lf 8265096210403906191418) (lf 104465954128038) (lf 104465954128038)) (node (lf 66526963769429) (lf 7674539163777948139528) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203706269886) (lf 7674737338654227218470) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1810573) (lf 1026904284635496472) (lf 1810573) (lf 1810573)) (node (lf 12953575609) (lf 9150539935839179931724) (lf 12953575609) (lf 12953575609)) (node (lf 140202699612367) (lf 5682263784414951669772) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 130849266401348) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3506533) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 14630469672) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 1103475376589717516) (lf 50033081294923) (lf 50033081294923)) (node (lf 128108608659657) (lf 7010555462912068419604) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187979) (lf 139647037456424) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 1008916274136809524) (lf 12819243183) (lf 12819243183)) (node (lf 114912724066449) (lf 134703462531140) (lf 114912724066449) (lf 114912724066449)) (node (lf 991349) (lf 747687704002871332) (lf 991349) (lf 991349))) (node (node (lf 10268893331) (lf 1026937269984591883) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957843482) (lf 8265060184905422045248) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 7305658325498614562824) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 1071957878195994672) (lf 3514795) (lf 3514795))) (node (node (lf 14966579355) (lf 112160387203096) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 8412697198885266473044) (lf 13624729795) (lf 13624729795)) (node (lf 17248821457) (lf 675616914483101708) (lf 17248821457) (lf 17248821457)) (lf 3424565))) (node (node (node (lf 1368199) (lf 3252619) (lf 1368199) (lf 1368199)) (node (lf 102816082665643) (lf 1008900880973856812) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710789) (lf 134700241453078) (lf 59928551710789) (lf 59928551710789)) (node (lf 15235375275) (lf 8191291198819703324692) (lf 15235375275) (lf 15235375275))) (node (node (lf 1140957193) (lf 1144008871808172043) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681342992) (lf 1144030862041055284) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1794259) (lf 6051162634893771505672) (lf 1794259) (lf 1794259)) (node (lf 140754200461544) (lf 101166076330020) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 101715094462601) (lf 15033171979) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564735) (lf 7822338331533634011208) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 101164197117960) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 108863999754308) (lf 3260687) (lf 3260687))) (node (node (lf 15101075601) (lf 9150611964845915668504) (lf 15101075601) (lf 15101075601)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 59930162274341) (lf 8560027917512914272268) (lf 59930162274341) (lf 59930162274341)) (lf 3506497)))) (node (node (node (node (lf 548883) (lf 3342673) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 136347495333928) (lf 55528894275619) (lf 55528894275619)) (node (lf 40136939708425) (lf 126459138850916) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798918) (lf 936849886958714892) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 11068532859376786243596) (lf 8265096202707324796972) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465223) (lf 1103496269055787046) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 891795195497594902) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 954865384644313146) (lf 10134659219) (lf 10134659219)) (node (lf 1387172460461703188) (lf 8043681238323460374586) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1098999269653364884) (lf 6493929528659879837704) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1153055660864929980) (lf 855785095410728998) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 1269901) (lf 10200875032) (lf 1269901) (lf 1269901)) (node (lf 17114325179) (lf 125357748158536) (lf 17114325179) (lf 17114325179)) (node (lf 15101321435) (lf 8560181037701221892104) (lf 15101321435) (lf 15101321435)) (node (lf 3277083) (lf 1044939574134636606) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 1026932871938015272) (lf 56627600613411) (lf 56627600613411)) (node (lf 57730333745161) (lf 134702523547656) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500755045) (lf 6493992585651732906004) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 112711552835717) (lf 94567328481320) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288719403) (lf 139649520484396) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 1103509463866605616) (lf 14966972615) (lf 14966972615)) (node (lf 1007667) (lf 909828290133966874) (lf 1007667) (lf 1007667))) (node (node (lf 14295408787) (lf 13422911560) (lf 14295408787) (lf 14295408787)) (node (lf 104465551376534) (lf 9371900854828492554298) (lf 104465551376534) (lf 104465551376534)) (node (lf 66526426865689) (lf 6493992579054663139336) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018081) (lf 936839987864404006) (lf 17249018081) (lf 17249018081))) (node (node (lf 2080595991) (lf 7527136356769936703512) (lf 2080595991) (lf 2080595991)) (node (lf 106115557171377) (lf 119860458373196) (lf 106115557171377) (lf 106115557171377)) (node (lf 9371954918371161129118) (lf 6493920523659648335884) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 8560226107782356140102) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 11074084997) (lf 11074084997)) (node (lf 26940786647049) (lf 1117015860944044072) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175256455500754599946) (lf 909804098797781004) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136355080093924) (lf 936849887495585812) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695889) (lf 864785690750451723) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 954875276826345524) (lf 16040452267) (lf 16040452267)) (node (lf 8265082710607389065360) (lf 134703462678598) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 828759099465662500) (lf 2040053) (lf 2040053))) (node (node (lf 1302679) (lf 1144030862041055239) (lf 1302679) (lf 1302679)) (node (lf 105015911211163) (lf 9150539929242110165056) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 8560036922513145774088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 936845484885573680) (lf 3227913) (lf 3227913))) (node (node (lf 1302681) (lf 8412670144302153367576) (lf 1302681) (lf 1302681)) (node (lf 15235375299) (lf 8412724220483030745172) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 6272586616372495335436) (lf 15504023779) (lf 15504023779)) (lf 3359035))) (node (node (node (lf 40134926082057) (lf 3449251) (lf 40134926082057) (lf 40134926082057)) (node (lf 12550774955) (lf 7527109346167288709164) (lf 12550774955) (lf 12550774955)) (node (lf 51132458639373) (lf 1103475378200330276) (lf 51132458639373) (lf 51132458639373)) (node (lf 129757540335786) (lf 7453178242589612261398) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 5435957257) (lf 116557292929076) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 1026943867054456884) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698569875) (lf 630578719186059272) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 891802890871013412) (lf 1040507) (lf 1040507))) (node (node (lf 12416393353) (lf 1117018061242564708) (lf 12416393353) (lf 12416393353)) (node (lf 69823216705567) (lf 9371864833728054919240) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810651) (lf 999900281473581064) (lf 1810651) (lf 1810651)) (node (lf 3195157) (lf 936857586492899398) (lf 3195157) (lf 3195157))) (node (node (lf 2885984291) (lf 136349643374616) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 9150593986731289870426) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 107598678076771388835266596) (lf 7674593209172499939340) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3473749) (lf 1138821) (lf 1138821)) (node (lf 55528088969221) (lf 981886979388424232) (lf 55528088969221) (lf 55528088969221)) (node (lf 57730333745223) (lf 139653278580836) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407277777095) (lf 7453376395475658784780) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1400971) (lf 774702701744422923) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 119858310889516) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 1103478677137915946) (lf 6375989323) (lf 6375989323)) (node (lf 16040911023) (lf 8191291199919214952470) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 12482723847) (lf 12013723795) (lf 12013723795)) (node (lf 12416606375) (lf 109963645616186) (lf 12416606375) (lf 12416606375)) (node (lf 14161600663) (lf 7674521149379438624776) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902529086) (lf 936849888703545382) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12684845205) (lf 7822194189957278826520) (lf 12684845205) (lf 12684845205)) (node (lf 17114325151) (lf 9371981927318366765128) (lf 17114325151) (lf 17114325151)) (node (lf 15101321423) (lf 936823495189987336) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 1044943972181000260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 3440993) (lf 872488965) (lf 872488965)) (node (lf 10847144907794660253702) (lf 981901273039798312) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 128107132035209) (lf 1103496267042521096) (lf 128107132035209) (lf 128107132035209)) (node (lf 66527500754985) (lf 738671708655091732) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 253969) (lf 112155286634507) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 1008908577555300404) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 134704134553680) (lf 53331750395977) (lf 53331750395977)) (node (lf 111830139851395718072385586) (lf 1044919782925172762) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408773) (lf 954875276826345483) (lf 14295408773) (lf 14295408773)) (node (lf 136902151184537) (lf 9150593969139103825978) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426767385) (lf 7453223270889304653832) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 936849888971980842) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 8265042148516679974936) (lf 6375596055) (lf 6375596055)) (node (lf 17248559289) (lf 9150593979034708475980) (lf 17248559289) (lf 17248559289)) (node (lf 1585320401457348696) (lf 7305577262904345001996) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457325) (lf 1044946171204403274) (lf 3457325) (lf 3457325)))) (node (node (node (lf 738671712145571973) (lf 3244399) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10920940892388331929636) (lf 1144039658134208552) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14698520779) (lf 1103478675661520916) (lf 14698520779) (lf 14698520779)) (node (lf 16040960227) (lf 936830091722784788) (lf 16040960227) (lf 16040960227))) (node (node (lf 1302663) (lf 954857684640038923) (lf 1302663) (lf 1302663)) (node (lf 8781505959783715651750) (lf 1117004865827602484) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229187940496) (lf 1103509465611436106) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 7453277329477995986980) (lf 8121147495) (lf 8121147495))) (node (node (lf 48929945346057) (lf 14630469643) (lf 48929945346057) (lf 48929945346057)) (node (lf 846779546229620890) (lf 9150593972437638709312) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 999920078253801626) (lf 828759097586614280) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3178765) (lf 8191246178216592326704) (lf 3178765) (lf 3178765))) (node (node (lf 1253521) (lf 9371900836136794882072) (lf 1253521) (lf 1253521)) (node (lf 55530505183301) (lf 9371954912317672259668) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892579) (lf 7453178237092054122508) (lf 1892579) (lf 1892579)) (lf 3522875))) (node (node (node (lf 79791760605869319544422404) (lf 3187075) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 6862972516324592599178) (lf 7822284272944942678060) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 130306155323595) (lf 134701180813348) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315693613) (lf 738672808166719510) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456909) (lf 425991) (lf 11879456909) (lf 11879456909)) (node (lf 105564995960976) (lf 1144037459110920244) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133264076869) (lf 8559919828922833928200) (lf 51133264076869) (lf 51133264076869)) (node (lf 893021) (lf 891802892078989348) (lf 893021) (lf 893021))) (node (node (lf 50031738707987) (lf 15435874315) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732696719070832476190) (lf 8486457146985404858440) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 14832804045) (lf 7305766411889671651336) (lf 14832804045) (lf 14832804045)) (node (lf 3162391) (lf 114361558040656) (lf 3162391) (lf 3162391))) (node (node (lf 11476967587) (lf 864785690750451752) (lf 11476967587) (lf 11476967587)) (node (lf 127007083520195) (lf 136354072559706) (lf 127007083520195) (lf 127007083520195)) (node (lf 1099008067021611234) (lf 7010528436916257636364) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3211591))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 11543085096) (lf 15235080355) (lf 15235080355)) (node (lf 15503777987) (lf 9150612004428334268512) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 792710504794947596) (lf 1892455) (lf 1892455))) (node (node (lf 7379382255801213173892) (lf 3441021) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 9371810775139363586092) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 1103509463061299236) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15906676941) (lf 7674638250666331865110) (lf 15906676941) (lf 15906676941))) (node (node (lf 1450129) (lf 139647037456436) (lf 1450129) (lf 1450129)) (node (lf 3557187603) (lf 1144040757645852724) (lf 3557187603) (lf 3557187603)) (node (lf 102762974726248130400632852) (lf 666607516205088776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2105533) (lf 1071946878650351652) (lf 2105533) (lf 2105533))) (node (node (lf 12550627475) (lf 16644137080) (lf 12550627475) (lf 12550627475)) (node (lf 12953575599) (lf 119860189937736) (lf 12953575599) (lf 12953575599)) (node (lf 69825498701915) (lf 936823494653018120) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326231) (lf 127555697705048) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1204359) (lf 3359067) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120437257) (lf 1103458883646619656) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143297191) (lf 6051207677487115059220) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 1026904287253135384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027448523) (lf 134702523875376) (lf 14027448523) (lf 14027448523)) (node (lf 1144045712428351662) (lf 7453232287984164061210) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1220629) (lf 954868679756480523) (lf 1220629) (lf 1220629)) (node (lf 12819259559) (lf 8486421110491804434490) (lf 12819259559) (lf 12819259559)) (node (lf 14899789974) (lf 693629113969360904) (lf 14899789974) (lf 14899789974)) (node (lf 140754603065566) (lf 891803990382641190) (lf 140754603065566) (lf 140754603065566))) (node (node (lf 1548437) (lf 900803493190074392) (lf 1548437) (lf 1548437)) (node (lf 21475369008) (lf 8265096220299510841420) (lf 21475369008) (lf 21475369008)) (node (lf 14967070927) (lf 1071931485487562760) (lf 14967070927) (lf 14967070927)) (node (lf 3408169) (lf 1044949469739221060) (lf 3408169) (lf 3408169)))) (node (node (node (lf 2483134469) (lf 3391845) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 1144030862041055272) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1044949476249747592) (lf 1103463281961631756) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500509225) (lf 8560036929110215540756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 647199) (lf 1105960) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 12885426228) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573325) (lf 1103490773108179006) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 828753601907441700) (lf 1859763) (lf 1859763))) (node (node (lf 1252013892092182534) (lf 981901276059746388) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 32439015923739) (lf 139650460008506) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 6494001586253917896712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 101166881636400) (lf 3318163) (lf 3318163))) (node (node (lf 1826975) (lf 7822338305145354944536) (lf 1826975) (lf 1826975)) (node (lf 5033730115) (lf 136353133035596) (lf 5033730115) (lf 5033730115)) (node (lf 15101321425) (lf 8559955859918876213260) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 1071984262045827160) (lf 3309873) (lf 3309873)))) (node (node (node (lf 581639) (lf 3482023) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 864785690750517292) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1679437) (lf 1103472078725873686) (lf 1679437) (lf 1679437)) (node (lf 16040878283) (lf 8560181044298291658772) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695919) (lf 11543085067) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 1035944469373550644) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698586323) (lf 1103509466953613406) (lf 14698586323) (lf 14698586323)) (node (lf 1693419988264583256) (lf 101166076166180) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 84122774184073) (lf 1026943869671735392) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 136352327729216) (lf 12953559213) (lf 12953559213)) (node (lf 6241869901) (lf 792708307113869320) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 1044931877553242160) (lf 3326221) (lf 3326221))) (node (node (lf 1843393) (lf 9150593950447406153752) (lf 1843393) (lf 1843393)) (node (lf 97926681079912863791333380) (lf 126458065109076) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (lf 3375425)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 116553870114856) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 136354475212896) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808365607) (lf 855785093665898508) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 11068262641749675245580) (lf 8412634126500250615852) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1062970472298815628) (lf 101166210834470) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 69826438291535) (lf 909809593067536406) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 900822184887795723) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 105565599039546) (lf 12550824099) (lf 12550824099)) (node (lf 134155184283858) (lf 8559955857719852957704) (lf 134155184283858) (lf 134155184283858)) (node (lf 1941725) (lf 7674638259462424887334) (lf 1941725) (lf 1941725))) (node (node (lf 120409073868947) (lf 83566373699608) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117023) (lf 9150593976835685220424) (lf 140200686117023) (lf 140200686117023)) (node (lf 12913153249393756454942) (lf 1071931485487398920) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522841) (lf 7674737351848366751806) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 1117002666804314152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333810761) (lf 1103473177297993736) (lf 57730333810761) (lf 57730333810761)) (node (lf 1071984270166769830) (lf 6493947549655459119124) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 112711552868493) (lf 1143997877296545816) (lf 112711552868493) (lf 112711552868493)) (node (lf 8707709974640019669132) (lf 126455380754476) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7453277323980437848090) (lf 974899) (lf 974899))) (node (node (lf 10182981044251920580612) (lf 954873077803057163) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 104465954128022) (lf 8412670162993851039802) (lf 104465954128022) (lf 104465954128022)) (node (lf 53332287332377) (lf 8559982879317617229832) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249067257) (lf 891803991590617126) (lf 17249067257) (lf 17249067257))) (node (node (lf 12684796045) (lf 10200973336) (lf 12684796045) (lf 12684796045)) (node (lf 12953575601) (lf 9371900864724097204300) (lf 12953575601) (lf 12953575601)) (node (lf 140202699612319) (lf 6051198665889813790732) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 1044957166320730180) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3539301) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663433) (lf 1026943867054456872) (lf 26940786663433) (lf 26940786663433)) (node (lf 99739700883462732043010058) (lf 765688910721662988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 7674638249566820237332) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1187975) (lf 139646432772107) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 13422362676) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556881) (lf 16442392644) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 8560036937906308562980) (lf 958565) (lf 958565))) (node (node (lf 10671562903) (lf 14228185172) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 112163071557696) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 7674593206973476683784) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 855780690787549232) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 9150503878454858579992) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 119860995244116) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564942032) (lf 7453160222693544607756) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3473717))) (node (node (node (lf 1630343) (lf 3375481) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 11543150636) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 1103509462121775126) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857723248842) (lf 8560226080294565445652) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 3288473613) (lf 102258474123275) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 1008926169741606964) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 140754200461496) (lf 1044936279626416164) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10268876937) (lf 15301640203) (lf 10268876937) (lf 10268876937)) (node (lf 35738356244527) (lf 8043699260418551283784) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 891813890416492552) (lf 15101305051) (lf 15101305051)) (node (lf 3293455) (lf 111063023042628) (lf 3293455) (lf 3293455))) (node (node (lf 1008911880251703440) (lf 9371972893730832941080) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12027628456416746422278) (lf 9372062998708729348180) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 107598678076773038304280644) (lf 6494001588452941152268) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522881)))) (node (node (node (node (lf 548899) (lf 3375445) (lf 548899) (lf 548899)) (node (lf 29140078370853) (lf 139646432870440) (lf 29140078370853) (lf 29140078370853)) (node (lf 48933703852103) (lf 9150621013826612281444) (lf 48933703852103) (lf 48933703852103)) (node (lf 108203214782563847118798886) (lf 999900281742016524) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 614411) (lf 3506559) (lf 614411) (lf 614411)) (node (lf 97318390292645) (lf 8412670155297269645356) (lf 97318390292645) (lf 97318390292645)) (node (lf 6376005711) (lf 134701315194918) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538181550126) (lf 8191246163922941165590) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12013707411) (lf 954865381221548043) (lf 12013707411) (lf 12013707411)) (node (lf 11363716796102272647188) (lf 8265042167208377647162) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 134155184283796) (lf 7010438362724686807048) (lf 134155184283796) (lf 134155184283796)) (node (lf 2089087) (lf 101166210383910) (lf 2089087) (lf 2089087))) (node (node (lf 1548443) (lf 1116976278524985368) (lf 1548443) (lf 1548443)) (node (lf 140200551866543) (lf 9150611991234194735176) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 7674755336560062316552) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293467) (lf 936857579513495620) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597603) (lf 3342687) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 1035940071326973992) (lf 56628003282983) (lf 56628003282983)) (node (lf 128107132035271) (lf 1103486371437723656) (lf 128107132035271) (lf 128107132035271)) (node (lf 57731273498697) (lf 738671707312914452) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 13758734477) (lf 3489988619) (lf 13758734477) (lf 13758734477)) (node (lf 3288719399) (lf 9372062976718496792620) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 1103512762401538096) (lf 16040714439) (lf 16040714439)) (node (lf 811091) (lf 936849887898239002) (lf 811091) (lf 811091))) (node (node (lf 10268876933) (lf 1117002667811340360) (lf 10268876933) (lf 10268876933)) (node (lf 12953526425) (lf 119859250413626) (lf 12953526425) (lf 12953526425)) (node (lf 66526963769417) (lf 828752500516749320) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018049) (lf 1044926379995103270) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112411) (lf 105563317338136) (lf 4228112411) (lf 4228112411)) (node (lf 12953559217) (lf 9371927886321861476428) (lf 12953559217) (lf 12953559217)) (node (lf 1843297) (lf 828743704692031500) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 999907975236354118) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 1035953265466703912) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 1103509461450686476) (lf 13893214411) (lf 13893214411)) (node (lf 128108541542600) (lf 855765298966937620) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302667) (lf 900814488306286603) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 981896874993221684) (lf 12819226791) (lf 12819226791)) (node (lf 941365585509941392) (lf 1103503967784779846) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2007269) (lf 7010555471708161441828) (lf 2007269) (lf 2007269))) (node (node (lf 1253401) (lf 1144030862645379156) (lf 1253401) (lf 1253401)) (node (lf 855787295844221098) (lf 119859653066816) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 96762929381424) (lf 3260681) (lf 3260681))) (node (node (lf 1581215) (lf 8486457120597125791768) (lf 1581215) (lf 1581215)) (node (lf 1017928978064261315) (lf 8486511196778003169364) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 1876195) (lf 828747003226963980) (lf 1876195) (lf 1876195)) (lf 3391803))) (node (node (node (lf 79790579942186610048679940) (lf 3473785) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11745452195) (lf 7822257251347178405932) (lf 11745452195) (lf 11745452195)) (node (lf 59928551661581) (lf 1103478676735262756) (lf 59928551661581) (lf 59928551661581)) (node (lf 130857051963562) (lf 6125057705276382412822) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 5436219409) (lf 116553870114827) (lf 5436219409) (lf 5436219409)) (node (lf 105564995961004) (lf 1035951066443415604) (lf 105564995961004) (lf 105564995961004)) (node (lf 1744981) (lf 7305541231908302716936) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 936838887815807012) (lf 1007707) (lf 1007707))) (node (node (lf 828746454143238280) (lf 1144039658134208519) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11732417495893935505438) (lf 8043735289215570313288) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101305045) (lf 1044936277747367944) (lf 15101305045) (lf 15101305045)) (node (lf 3227925) (lf 108863999901766) (lf 3227925) (lf 3227925))) (node (node (lf 2886000675) (lf 139648178307096) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 9371954915616207143002) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 107598678076773038304034852) (lf 8560036924712169029644) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3490133) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 1008908577555300392) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 136354877866086) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407277777063) (lf 909804096448970764) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1663115) (lf 900803497686532120) (lf 1663115) (lf 1663115)) (node (lf 103915728511141) (lf 8412724198492798189612) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449731147) (lf 134701583466538) (lf 7449731147) (lf 7449731147)) (node (lf 17114718415) (lf 1044917583902081046) (lf 17114718415) (lf 17114718415))) (node (node (lf 14161207443) (lf 12482723851) (lf 14161207443) (lf 14161207443)) (node (lf 12416606359) (lf 9150485882748046737466) (lf 12416606359) (lf 12416606359)) (node (lf 14966907031) (lf 8559964864919107715080) (lf 14966907031) (lf 14966907031)) (node (lf 14093884496544902398014) (lf 101166210547750) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14832328853) (lf 8264916047727113371672) (lf 14832328853) (lf 14832328853)) (node (lf 9371810785588751483038) (lf 136352864600136) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114603743) (lf 8191291192222633558024) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 936859778536783940) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 1008922871206674472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127557309112518) (lf 134699301928968) (lf 127557309112518) (lf 127557309112518)) (node (lf 57731273269289) (lf 6494001592850987663380) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 647185) (lf 116553870016523) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1026922976333217844) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 16443179096) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007267) (lf 7674755346455666966554) (lf 2007267) (lf 2007267))) (node (node (lf 954846693886673028) (lf 981896874993221643) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136352328261784) (lf 125356808634426) (lf 136352328261784) (lf 136352328261784)) (node (lf 12691792317210304249880) (lf 7674584199774221926408) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195139) (lf 1044928579018194986) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 8412616101106624823320) (lf 6375858207) (lf 6375858207)) (node (lf 17248559281) (lf 9371954907919625748556) (lf 17248559281) (lf 17248559281)) (node (lf 1585320401457348688) (lf 7453151215494289850380) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3522861) (lf 999913472794493008) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1105927) (lf 3260783) (lf 1105927) (lf 1105927)) (node (lf 10920940888539839889416) (lf 15435874344) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13893198019) (lf 134702523645972) (lf 13893198019) (lf 13893198019)) (node (lf 16040960171) (lf 81369766592532) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433735) (lf 981879282806915083) (lf 1433735) (lf 1433735)) (node (lf 1450033) (lf 1144026463994478644) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 134704133767248) (lf 1728595) (lf 1728595)) (node (lf 8523800679) (lf 7674638258362913259556) (lf 8523800679) (lf 8523800679))) (node (node (lf 48929945329673) (lf 14630871130) (lf 48929945329673) (lf 48929945329673)) (node (lf 855786745484361882) (lf 9371954901322555981888) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 990912328639266970) (lf 792708305771692040) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195149) (lf 909823887658270768) (lf 3195149) (lf 3195149))) (node (node (lf 1581209) (lf 119856968712216) (lf 1581209) (lf 1581209)) (node (lf 55531042054213) (lf 8486529211176512684116) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504007363) (lf 8191048000041778364428) (lf 15504007363) (lf 15504007363)) (lf 3244351))) (node (node (node (lf 79791760605869320014209030) (lf 3219847) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1417261) (lf 8265006130714777223212) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1103490771363348516) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315497005) (lf 6494001593950499291158) (lf 7315497005) (lf 7315497005))) (node (node (lf 14026940557) (lf 1105972) (lf 14026940557) (lf 14026940557)) (node (lf 105564995944592) (lf 15301640244) (lf 105564995944592) (lf 105564995944592)) (node (lf 51133264076821) (lf 6051198663690790535176) (lf 51133264076821) (lf 51133264076821)) (node (lf 1711434936395595868) (lf 936838888352776228) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10404224882845061103626) (lf 15436177510) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953575611) (lf 116561655005256) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 7674701293364533772296) (lf 1810645) (lf 1810645)) (node (lf 3211543) (lf 999913478834339920) (lf 3211543) (lf 3211543))) (node (node (lf 12013838499) (lf 918828887084204072) (lf 12013838499) (lf 12013838499)) (node (lf 13893181639) (lf 139652607492186) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041039229092) (lf 765688907030675468) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3227975))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 286725) (lf 286725)) (node (lf 12013887651) (lf 1116987273641295912) (lf 12013887651) (lf 12013887651)) (node (lf 15503843527) (lf 9371972933313251541088) (lf 15503843527) (lf 15503843527)) (node (lf 61029942616135) (lf 7674638245168773726220) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 900799099506311300) (lf 3473789) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926403964965) (lf 109962706092076) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062963875027697804) (lf 1103478676869480486) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15906676909) (lf 792716003695263766) (lf 15906676909) (lf 15906676909))) (node (node (lf 1712273) (lf 139646432870411) (lf 1712273) (lf 1712273)) (node (lf 1532083) (lf 16643981364) (lf 1532083) (lf 1532083)) (node (lf 102762974708232082422267924) (lf 7305577260705321746440) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007277) (lf 828755801064947750) (lf 2007277) (lf 2007277))) (node (node (lf 14698111123) (lf 17046757502) (lf 14698111123) (lf 14698111123)) (node (lf 12953575583) (lf 8412724213885960978504) (lf 12953575583) (lf 12953575583)) (node (lf 53332690034719) (lf 74772696825864) (lf 53332690034719) (lf 53332690034719)) (node (lf 3408153) (lf 130854232637528) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335431) (lf 3391835) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 1008916274136809512) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745221) (lf 1103463281693196296) (lf 57730333745221) (lf 57730333745221)) (node (lf 1071984270166999238) (lf 6124994653782087483412) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 9731940485) (lf 10201653272) (lf 9731940485) (lf 9731940485)) (node (lf 8707709976289488486564) (lf 125355869110316) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14027448519) (lf 1103486374122078256) (lf 14027448519) (lf 14027448519)) (node (lf 1007735) (lf 7453250302382673575962) (lf 1007735) (lf 1007735))) (node (node (lf 29138736029701) (lf 1026926274868150283) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819259543) (lf 112162668904506) (lf 12819259543) (lf 12819259543)) (node (lf 122059885166742) (lf 7305604282303086018568) (lf 122059885166742) (lf 122059885166742)) (node (lf 140754603065534) (lf 936839987327434790) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 1810581) (lf 954846689523826712) (lf 1810581) (lf 1810581)) (node (lf 106115691421873) (lf 8412670172889455689804) (lf 106115691421873) (lf 106115691421873)) (node (lf 17114587355) (lf 8560289124092278980616) (lf 17114587355) (lf 17114587355)) (node (lf 3424553) (lf 122052099637316) (lf 3424553) (lf 3424553)))) (node (node (node (lf 4630618117) (lf 3424613) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 1008926169741606952) (lf 26940786663461) (lf 26940786663461)) (node (lf 127557309112456) (lf 1103472078054785036) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282128667113555558440) (lf 7674611227969055965204) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 647215) (lf 1138728) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 1116998268757737524) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 134702925807678) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691))) (node (node (lf 1252017190694215686) (lf 981901273039798283) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 11585104751532957909034) (lf 9372062984415078187066) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 828753600028393480) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3350935) (lf 999900284157935664) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 5570601027) (lf 139651667968076) (lf 5570601027) (lf 5570601027)) (node (lf 17248821471) (lf 8781316788803793485836) (lf 17248821471) (lf 17248821471)) (lf 3375413))) (node (node (node (lf 1122439) (lf 3359091) (lf 1122439) (lf 1122439)) (node (lf 10994520702000933650442) (lf 918828887084269612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 1103478675795738646) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040878251) (lf 7674755343157132083220) (lf 16040878251) (lf 16040878251))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 14227767348) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 1103512766159634536) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988130267224) (lf 891813892295540772) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10268893321) (lf 1035951068926492768) (lf 10268893321) (lf 10268893321)) (node (lf 1581245) (lf 139650862661696) (lf 1581245) (lf 1581245)) (node (lf 6510321749) (lf 8560081958509419560968) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 1071953475720118320) (lf 3162383) (lf 3162383))) (node (node (lf 15100747921) (lf 9371954879332323426328) (lf 15100747921) (lf 15100747921)) (node (lf 97926681115941660810297348) (lf 9371981933915436531796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 59930430971973) (lf 7305649320498383061004) (lf 59930430971973) (lf 59930430971973)) (lf 3408193)))) (node (node (node (node (lf 548875) (lf 3211601) (lf 548875) (lf 548875)) (node (lf 29139809902627) (lf 123151745187880) (lf 29139809902627) (lf 29139809902627)) (node (lf 48933166964805) (lf 139653010145376) (lf 48933166964805) (lf 48933166964805)) (node (lf 65428391780423) (lf 101164465553420) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 11068532859376786292772) (lf 112161729380396) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1695823) (lf 134701315031078) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 936831191234412566) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1812111379) (lf 918836583665713163) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 9150449853951027707962) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 6051207670890045292552) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1941693) (lf 792724799788285990) (lf 1941693) (lf 1941693))) (node (node (lf 8043618172539877081226) (lf 837753097467265048) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12819325103) (lf 9371954905720602493000) (lf 12819325103) (lf 12819325103)) (node (lf 12913288357932668928030) (lf 7674737322161552801800) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3162395) (lf 891817185730150462) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597579) (lf 3277151) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 954875276826345512) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933703852041) (lf 1103475376321282056) (lf 48933703852041) (lf 48933703852041)) (node (lf 1071983720075411622) (lf 7453178241490100633620) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11610988677) (lf 1143997877564981272) (lf 11610988677) (lf 11610988677)) (node (lf 8707709976289488437388) (lf 9371981911925203976236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 134701986283568) (lf 14966972619) (lf 14966972619)) (node (lf 1007715) (lf 7674638252865355120666) (lf 1007715) (lf 1007715))) (node (node (lf 83418980840614172431630340) (lf 1008916277022687304) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101167016493206) (lf 116560715481146) (lf 101167016493206) (lf 101167016493206)) (node (lf 66526426865737) (lf 6125057697579801018376) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249067233) (lf 8191246172719034187814) (lf 17249067233) (lf 17249067233))) (node (node (lf 990895282450497676) (lf 1116976278525083672) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 141300197744817) (lf 8265123241897275113548) (lf 141300197744817) (lf 141300197744817)) (node (lf 17114587343) (lf 6124985642184786214924) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 1071984262045827140) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9463472261) (lf 3359079) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128487) (lf 1035951066443415592) (lf 57727649128487) (lf 57727649128487)) (node (lf 12175202411205714526218) (lf 1103478675124649996) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835899593) (lf 792714904183635988) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302673) (lf 94561490010123) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 1117002666804314164) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 134705744511044) (lf 123709085524113) (lf 123709085524113)) (node (lf 958549) (lf 765702102512386084) (lf 958549) (lf 958549))) (node (node (lf 1253527) (lf 14227767307) (lf 1253527) (lf 1253527)) (node (lf 105016045559979) (lf 8412670166292385923136) (lf 105016045559979) (lf 105016045559979)) (node (lf 122610245066955) (lf 747672310840082440) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 7674701315354766327856) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 9371864807339775852568) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 9150566961834990714964) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 7674521151578461880332) (lf 1859683) (lf 1859683)) (lf 3506485))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 1116987273641361452) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928820162629) (lf 1103509462390210586) (lf 59928820162629) (lf 59928820162629)) (node (lf 130857723248810) (lf 8781587009179482718228) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 5435957261) (lf 105557411659787) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 14630469684) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728659) (lf 6272523563778688778248) (lf 1728659) (lf 1728659)) (node (lf 136905574121656) (lf 7674701308757696561188) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 12416393365) (lf 15301959780) (lf 12416393365) (lf 12416393365)) (node (lf 69823350956091) (lf 8265060189303468556360) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853205) (lf 936849886690279432) (lf 14832853205) (lf 14832853205)) (node (lf 3326223) (lf 114361557975108) (lf 3326223) (lf 3326223))) (node (node (lf 1335331) (lf 126454038577176) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 8412724223781565628506) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 107598678076773038304280612) (lf 828753600296828940) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528357437477) (lf 918836583665713192) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729796874311) (lf 9371981942711529554020) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643271) (lf 1071957875780075532) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1155211) (lf 3539327) (lf 1155211) (lf 1155211)) (node (lf 97318390292621) (lf 116559775957036) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449747535) (lf 91267720216614) (lf 7449747535) (lf 7449747535)) (node (lf 17114718439) (lf 7674755344256643710998) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 981886979388424203) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461588500) (lf 8412616119798322495546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14967005383) (lf 675614715459846152) (lf 14967005383) (lf 14967005383)) (node (lf 69826438225983) (lf 891813892429758502) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1810587) (lf 774702702281457688) (lf 1810587) (lf 1810587)) (node (lf 140200551866527) (lf 126457259802696) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 909801897425715208) (lf 140202833862875) (lf 140202833862875)) (node (lf 3178789) (lf 108857557303364) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846892702916925472774) (lf 13690830888) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 114912455614601) (lf 134699301765128) (lf 114912455614601) (lf 114912455614601)) (node (lf 57731273498665) (lf 7305649324896429572116) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 7527046280383705464964) (lf 105557411561483) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 918836583665713204) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 16443179076) (lf 16040845519) (lf 16040845519)) (node (lf 811059) (lf 7674701303260138422298) (lf 811059) (lf 811059))) (node (node (lf 14295441557) (lf 1144024265575612488) (lf 14295441557) (lf 14295441557)) (node (lf 16711688377) (lf 8412724206189379584058) (lf 16711688377) (lf 16711688377)) (node (lf 53332287234073) (lf 738665110243147784) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 7674638261661448142890) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596059) (lf 7527172385566955733016) (lf 6375596059) (lf 6375596059)) (node (lf 12953526449) (lf 8412724216084984234060) (lf 12953526449) (lf 12953526449)) (node (lf 53332690018385) (lf 7010429357724455305228) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 1044943972181147718) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 15301640232) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355080093896) (lf 891794094777991188) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1433739) (lf 918828887084204043) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 1026932871938015284) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322190992) (lf 1103509465343000646) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007253) (lf 792723698934480932) (lf 2007253) (lf 2007253))) (node (node (lf 13745439023113) (lf 1144030862041055243) (lf 13745439023113) (lf 13745439023113)) (node (lf 855787295844221082) (lf 8412724209487914467392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867210) (lf 7305676339897124077576) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293449) (lf 7674737344151785357360) (lf 3293449) (lf 3293449))) (node (node (lf 1843359) (lf 116558433779736) (lf 1843359) (lf 1843359)) (node (lf 55531042021443) (lf 123159530176596) (lf 55531042021443) (lf 55531042021443)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635)) (lf 3440955))) (node (node (node (lf 79791760533807327459983364) (lf 3506553) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550791339) (lf 102266124582956) (lf 12550791339) (lf 12550791339)) (node (lf 100344827939107644646129676) (lf 792723702625468452) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613))) (node (node (lf 9731940489) (lf 119852807651339) (lf 9731940489) (lf 9731940489)) (node (lf 97318457409680) (lf 15033172020) (lf 97318457409680) (lf 97318457409680)) (node (lf 48933972369477) (lf 7453115184498247565320) (lf 48933972369477) (lf 48933972369477)) (node (lf 1007675) (lf 90165859614756) (lf 1007675) (lf 1007675))) (node (node (lf 1269787) (lf 1144039658134208523) (lf 1269787) (lf 1269787)) (node (lf 11732696719620923932718) (lf 8265096218100487585864) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15101305037) (lf 1071957875511640072) (lf 15101305037) (lf 15101305037)) (node (lf 3277077) (lf 1071965575314260038) (lf 3277077) (lf 3277077))) (node (node (lf 3422871587) (lf 9372062965723380514840) (lf 3422871587) (lf 3422871587)) (node (lf 113812943986883) (lf 125358956118106) (lf 113812943986883) (lf 113812943986883)) (node (lf 128108474425509) (lf 6494019602851450667020) (lf 128108474425509) (lf 128108474425509)) (lf 3342661)))) (node (node (node (node (lf 1335429) (lf 3539285) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 12482723880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259986953) (lf 139653412798566) (lf 57729259986953) (lf 57729259986953)) (node (lf 128108608413863) (lf 8191264172823892541452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1155085) (lf 954846692946640920) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 8486511174787770613804) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 1103490771766001706) (lf 6375989319) (lf 6375989319)) (node (lf 17114718383) (lf 6272631660065350516762) (lf 17114718383) (lf 17114718383))) (node (node (lf 12013756563) (lf 1116994971229945914) (lf 12013756563) (lf 12013756563)) (node (lf 12819308711) (lf 7822338323837052616762) (lf 12819308711) (lf 12819308711)) (node (lf 14899888326) (lf 6051225685288554807304) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544365527102) (lf 999900283486847014) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684845197) (lf 8412490000317058220056) (lf 12684845197) (lf 12684845197)) (node (lf 1581121) (lf 139651399532616) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 8560226073697495678984) (lf 15101321375) (lf 15101321375)) (node (lf 3260711) (lf 1044946171204288580) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 2483101701) (lf 2483101701)) (node (lf 11745419427) (lf 1026937269984591912) (lf 11745419427) (lf 11745419427)) (node (lf 114362699792520) (lf 74775045799944) (lf 114362699792520) (lf 114362699792520)) (node (lf 66527500738633) (lf 828753600833699860) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 123151745089547) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 12482723892) (lf 7449468971) (lf 7449468971)) (node (lf 12396576851988690042896) (lf 12349038680) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007251) (lf 936833390794637338) (lf 2007251) (lf 2007251))) (node (node (lf 1237015) (lf 1026932871938015243) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9371972912422530613306) (lf 1531963) (lf 1531963)) (node (lf 12691900403601361141784) (lf 738665111585325064) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3227907) (lf 101166881472560) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 109961363914776) (lf 1302683) (lf 1302683)) (node (lf 9445602264933595545776) (lf 125358016593996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401323098192) (lf 7674512144379207122956) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3178801) (lf 1044949469739286608) (lf 3178801) (lf 3178801)))) (node (node (node (lf 73735) (lf 3285391) (lf 73735) (lf 73735)) (node (lf 10920940892388331913224) (lf 16643981352) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698537163) (lf 134700107071508) (lf 14698537163) (lf 14698537163)) (node (lf 15906660555) (lf 1044916484390289428) (lf 15906660555) (lf 15906660555))) (node (node (lf 1695879) (lf 1008900880973791243) (lf 1695879) (lf 1695879)) (node (lf 26941189365801) (lf 981901273039798324) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 1103509466014089296) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 792723700276658212) (lf 2039929) (lf 2039929))) (node (node (lf 1261056275853262868) (lf 1117012563415990362) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 12953559227) (lf 125357211287616) (lf 12953559227) (lf 12953559227)) (node (lf 1810525) (lf 7305703361494888349704) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 936845485422542896) (lf 3244301) (lf 3244301))) (node (node (lf 1843353) (lf 8412724187497681911832) (lf 1843353) (lf 1843353)) (node (lf 55531042086981) (lf 125358553464916) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 8781343810401557757964) (lf 15504007331) (lf 15504007331)) (lf 3277119))) (node (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 8412580083304722071596) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871693) (lf 909817292937314340) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941733) (lf 828753600967917590) (lf 1941733) (lf 1941733))) (node (node (lf 1187977) (lf 425995) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 1117018059967332404) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 6124985639985762959368) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 8560226089090658467876) (lf 2105589) (lf 2105589))) (node (node (lf 10404368998033136959498) (lf 1144040758518464614) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691405487) (lf 9150539933640156676168) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810637) (lf 855758701897170952) (lf 1810637) (lf 1810637)) (node (lf 3227927) (lf 1044949475108126800) (lf 3227927) (lf 3227927))) (node (node (lf 15235063971) (lf 954857684640038952) (lf 15235063971) (lf 15235063971)) (node (lf 127007486189767) (lf 9372063002007264231514) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099005867797004452) (lf 7453250294686092181516) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3244363) (lf 548869) (lf 548869)) (node (lf 15235113123) (lf 1144008871808172072) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 126458870415456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029942616103) (lf 792710506137124876) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 900803497552822404) (lf 3506557) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 26941055082509) (lf 9371846803936382615596) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 101166210785318) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 936849887629803542) (lf 15906480301) (lf 15906480301))) (node (node (lf 14027202705) (lf 864793387331960843) (lf 14027202705) (lf 14027202705)) (node (lf 1466531) (lf 17046683700) (lf 1466531) (lf 1466531)) (node (lf 102762974726246480931749908) (lf 7674512142180183867400) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007261) (lf 828759099599880230) (lf 2007261) (lf 2007261))) (node (node (lf 14698373275) (lf 17046683659) (lf 14698373275) (lf 14698373275)) (node (lf 17114341567) (lf 8486511190180933402696) (lf 17114341567) (lf 17114341567)) (node (lf 69825498701903) (lf 999873890375729160) (lf 69825498701903) (lf 69825498701903)) (node (lf 3424537) (lf 104459510775870) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597575) (lf 3440987) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 1026930672914726952) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 1103466580228128776) (lf 48933166948361) (lf 48933166948361)) (node (lf 1071984270166999206) (lf 6493929535256949604372) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 11611021453) (lf 10200743947) (lf 11611021453) (lf 11611021453)) (node (lf 8707655931444491223180) (lf 9150611975841031946284) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966989007) (lf 134701986119728) (lf 14966989007) (lf 14966989007)) (node (lf 974947) (lf 7674611231267590848538) (lf 974947) (lf 974947))) (node (node (lf 46732801155093) (lf 12886007872) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819161239) (lf 9371864826031473524794) (lf 12819161239) (lf 12819161239)) (node (lf 53332287332425) (lf 7453178234893030866952) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754602934462) (lf 91265371242534) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1548429) (lf 1008889885857579032) (lf 1548429) (lf 1548429)) (node (lf 106115691389105) (lf 116561923440716) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070879) (lf 5534689831825006821388) (lf 14967070879) (lf 14967070879)) (node (lf 3457321) (lf 127550328864836) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 1026940568519524392) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 1103473177566429196) (lf 1663051) (lf 1663051)) (node (lf 136904835916005) (lf 828759098391920660) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 81605370723245044590002182) (lf 136348502523944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 954873077803057204) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556937) (lf 1103509464806129726) (lf 123709085556937) (lf 123709085556937)) (node (lf 134155586912434) (lf 7674593222366639472676) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 1252017190627065862) (lf 1008922873824018516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 11585104751532957909018) (lf 109964048269376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 747672309497905160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 1044936280431722544) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 5033746499) (lf 8265123246295321624660) (lf 5033746499) (lf 5033746499)) (node (lf 15101305041) (lf 6272568601973985820684) (lf 15101305041) (lf 15101305041)) (lf 3391797))) (node (node (node (lf 1237127) (lf 3391859) (lf 1237127) (lf 1237127)) (node (lf 96218878664867) (lf 954857684640104492) (lf 96218878664867) (lf 96218878664867)) (node (lf 44535388921869) (lf 134702523662358) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040681643) (lf 936830092259754004) (lf 16040681643) (lf 16040681643))) (node (node (lf 1187857) (lf 1144008871808172039) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 1117009263874179124) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 5460866824533992112136) (lf 14295916691) (lf 14295916691)) (node (lf 141303956185273) (lf 936849888569327652) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12416393367) (lf 15033491552) (lf 12416393367) (lf 12416393367)) (node (lf 1548461) (lf 9372062987713613070400) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 8781442887394336833544) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 936853188446388286) (lf 3244303) (lf 3244303))) (node (node (lf 15101075609) (lf 125354526933016) (lf 15101075609) (lf 15101075609)) (node (lf 97926681115943860034904068) (lf 136353669906516) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 738667310608580620) (lf 57731139018789) (lf 57731139018789)) (lf 3440961)))) (node (node (node (node (lf 286739) (lf 3244369) (lf 286739) (lf 286739)) (node (lf 55528088969251) (lf 426024) (lf 55528088969251) (lf 55528088969251)) (node (lf 57729259987013) (lf 9372063005305799114848) (lf 57729259987013) (lf 57729259987013)) (node (lf 61029808136231) (lf 909828289194442764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 11068532857727317475340) (lf 9371864818334892130348) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465227) (lf 1103490771497566246) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740299874350) (lf 7674737329858134196246) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1812127763) (lf 918836587893719098) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 7822320309438543102010) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 134154714497172) (lf 6124994647185017716744) (lf 134154714497172) (lf 134154714497172)) (node (lf 1810621) (lf 8560081975002093977638) (lf 1810621) (lf 1810621))) (node (node (lf 1269909) (lf 1026904284635398168) (lf 1269909) (lf 1269909)) (node (lf 12819325087) (lf 8486529204579442917448) (lf 12819325087) (lf 12819325087)) (node (lf 12913288357382577569822) (lf 891787498916200456) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244315) (lf 936853182003937342) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1335443) (lf 3293535) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 1008918473160097832) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 1103478674856214536) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 6125057704176870785044) (lf 1908841) (lf 1908841))) (node (node (lf 13758472325) (lf 94560953106443) (lf 13758472325) (lf 13758472325)) (node (lf 1433647) (lf 136350985551916) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 96765278355504) (lf 16040714443) (lf 16040714443)) (node (lf 1007699) (lf 792718202718519322) (lf 1007699) (lf 1007699))) (node (node (lf 117108257235091) (lf 13422878792) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465954029718) (lf 9150539925943575281722) (lf 104465954029718) (lf 104465954029718)) (node (lf 48933972287513) (lf 6272631650169745866760) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249067201) (lf 909818390100131878) (lf 17249067201) (lf 17249067201))) (node (node (lf 1302559) (lf 102264782405656) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 8412697194487219961932) (lf 17248559295) (lf 17248559295)) (node (lf 17114587295) (lf 6272559594774731063308) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 936857580050448454) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 15033172008) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175256455500821782538) (lf 134702523580428) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1117020816129425608) (lf 8560081965106489327636) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433745) (lf 837764092583575563) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 1144024264971190324) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322191048) (lf 134706147213380) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 958517) (lf 8560054952304818077732) (lf 958517) (lf 958517))) (node (node (lf 1237139) (lf 1117009264881107028) (lf 1237139) (lf 1237139)) (node (lf 105015911276699) (lf 116561118134336) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245066907) (lf 8191102041038283653128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 891809487940780080) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 8265096191712208519192) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 9371927890719907987540) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 6125012663782550487052) (lf 6913040483) (lf 6913040483)) (lf 3522869))) (node (node (node (lf 40134926016521) (lf 3424633) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234467) (lf 1144008871808237612) (lf 11611234467) (lf 11611234467)) (node (lf 44535388872717) (lf 1103473179177041956) (lf 44535388872717) (lf 44535388872717)) (node (lf 130857723052202) (lf 1044916484390453268) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 3288473609) (lf 112155286732811) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1117012562409111604) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 6493884492663606050824) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410180968632) (lf 855774095059959844) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715094446217) (lf 1117018060974129252) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956063) (lf 112163608428616) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 101164197281800) (lf 14832853197) (lf 14832853197)) (node (lf 3178773) (lf 12348751940) (lf 3178773) (lf 3178773))) (node (node (lf 2617548835) (lf 9371981900930087698456) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 123159932829786) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 107598678058756990325784612) (lf 7453232280287582666764) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 55528894308389) (lf 954865381221548072) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120453641) (lf 136354743648356) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108608643239) (lf 7453340366678639755276) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1269899) (lf 9060024331) (lf 1269899) (lf 1269899)) (node (lf 130304007577771) (lf 9371900847131911159852) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302214727) (lf 1103509463195516966) (lf 5302214727) (lf 5302214727)) (node (lf 16040911055) (lf 936831191771381782) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1026922976333217803) (lf 10403111059) (lf 10403111059)) (node (lf 12819308723) (lf 8486403096093294919738) (lf 12819308723) (lf 12819308723)) (node (lf 14967005335) (lf 7305586267904576503816) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529118) (lf 909828290939273254) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10403094669) (lf 7084324427007554584600) (lf 10403094669) (lf 10403094669)) (node (lf 17114325167) (lf 9150620998433449492552) (lf 17114325167) (lf 17114325167)) (node (lf 123710025195679) (lf 8560199052099731406856) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 999907975236206660) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 3408225) (lf 1089541) (lf 1089541)) (node (lf 88859811084653856798556166) (lf 1144026463994478632) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 128106595147913) (lf 1103490769484300296) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 7674584206371291693076) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 139275) (lf 109960491499560) (lf 139275) (lf 139275)) (node (lf 7449485359) (lf 954865381221548084) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 134703463465030) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 936833390257668122) (lf 679987) (lf 679987))) (node (node (lf 117108257235077) (lf 954875280248963148) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 123157785346106) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 1157564758855778496) (lf 8560081977201117233194) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 4228112407) (lf 7822320290746845429784) (lf 4228112407) (lf 4228112407)) (node (lf 141300197695665) (lf 123158993305676) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 666609715228344332) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440941) (lf 8560226109981379395658) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128457) (lf 1117018059967332392) (lf 57727649128457) (lf 57727649128457)) (node (lf 13758980291) (lf 1103473178103300116) (lf 13758980291) (lf 13758980291)) (node (lf 136355080077512) (lf 909808493555908628) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1695883) (lf 954857688062918700) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 13690830900) (lf 16040583343) (lf 16040583343)) (node (lf 1008921229322158224) (lf 1103512763877933126) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523817079) (lf 7305703376888051138596) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346069) (lf 1026940568519524363) (lf 48929945346069) (lf 48929945346069)) (node (lf 855787295844155546) (lf 123158187999296) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253867162) (lf 7674611221371986198536) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326217) (lf 891809489148756016) (lf 3326217) (lf 3326217))) (node (node (lf 15100797081) (lf 9150539907251877609496) (lf 15100797081) (lf 15100797081)) (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789603) (lf 7305604284502109274124) (lf 15369789603) (lf 15369789603)) (lf 3506491))) (node (node (node (lf 79791760605864921497911300) (lf 3539321) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758563) (lf 9371783753541599313964) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301387) (lf 134702523777060) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315693645) (lf 7674584207470803320854) (lf 7315693645) (lf 7315693645))) (node (node (lf 1187981) (lf 125351036878859) (lf 1187981) (lf 1187981)) (node (lf 864788446912544912) (lf 1117015860944044084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972369429) (lf 7674476113383164837896) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007725) (lf 7674737337554715590692) (lf 1007725) (lf 1007725))) (node (node (lf 50031738740763) (lf 15436144742) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732696719620923834398) (lf 8412670170690432434248) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1843421) (lf 855758700554993672) (lf 1843421) (lf 1843421)) (node (lf 3326229) (lf 936859785516154954) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 94561490010152) (lf 11208532131) (lf 11208532131)) (node (lf 13490512067) (lf 126458467762266) (lf 13490512067) (lf 13490512067)) (node (lf 130307766132901) (lf 828755799320117260) (lf 130307766132901) (lf 130307766132901)) (lf 3162439)))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 139654620758136) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 8781559983183671934988) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 9887652990688889487364) (lf 1008889888743620632) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577765) (lf 123156845821996) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 134701583630378) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452495) (lf 7453223280784909303834) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14161240211) (lf 1144016568389681163) (lf 14161240211) (lf 14161240211)) (node (lf 12819308695) (lf 8265060181606887161914) (lf 12819308695) (lf 12819308695)) (node (lf 14899888278) (lf 6125012661583527231496) (lf 14899888278) (lf 14899888278)) (node (lf 141304358887647) (lf 1044936279760633894) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832328845) (lf 94568200896536) (lf 14832328845) (lf 14832328845)) (node (lf 175926223028272) (lf 9372062992111659581512) (lf 175926223028272) (lf 175926223028272)) (node (lf 140202833862863) (lf 8781587002582412951560) (lf 140202833862863) (lf 140202833862863)) (node (lf 3309863) (lf 114355115524164) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 4630585349) (lf 4630585349)) (node (lf 15503515811) (lf 14227767336) (lf 15503515811) (lf 15503515811)) (node (lf 1044949476249747592) (lf 1103509461182251016) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 66527500738601) (lf 7674593213570546450452) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 125351036780555) (lf 385035) (lf 385035)) (node (lf 4228243495) (lf 1144016568389681204) (lf 4228243495) (lf 4228243495)) (node (lf 12396644407632502259728) (lf 134705745166440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2007219) (lf 8560226083593100328986) (lf 2007219) (lf 2007219))) (node (node (lf 10256524826167014998022) (lf 13690830859) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576115739) (lf 126456320278586) (lf 34638576115739) (lf 34638576115739)) (node (lf 12691900407449987383320) (lf 8191093033839028895752) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3252619) (lf 891813893100847152) (lf 3252619) (lf 3252619))) (node (node (lf 1302679) (lf 9150485864056349065240) (lf 1302679) (lf 1302679)) (node (lf 1597507) (lf 9371972922318135263308) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 666609716570521612) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211569) (lf 8560289163674697580624) (lf 3211569) (lf 3211569)))) (node (node (node (lf 188423) (lf 3309935) (lf 188423) (lf 188423)) (node (lf 1400875) (lf 17046683688) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 134700107235348) (lf 14698504387) (lf 14698504387)) (node (lf 15906660523) (lf 7674737328758622568468) (lf 15906660523) (lf 15906660523))) (node (node (lf 1433759) (lf 1008900883859898412) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 1008922871206674484) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933395) (lf 134705744511064) (lf 5704933395) (lf 5704933395)) (node (lf 13872496543863466164312) (lf 8191147092427720228900) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1261056275853262856) (lf 1144034160575987723) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12685107373) (lf 9371972915721065496640) (lf 12685107373) (lf 12685107373)) (node (lf 6510321755) (lf 7453277314084833198088) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 8560226095687728234544) (lf 3260685) (lf 3260685))) (node (node (lf 1581201) (lf 8486511163792654336024) (lf 1581201) (lf 1581201)) (node (lf 55531042021381) (lf 9150611997831264501844) (lf 55531042021381) (lf 55531042021381)) (node (lf 1859779) (lf 6125057699778824273932) (lf 1859779) (lf 1859779)) (lf 3309887))) (node (node (node (lf 110511187435657) (lf 3391869) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055131661) (lf 105564659515436) (lf 26941055131661) (lf 26941055131661)) (node (lf 130306155323533) (lf 1103496268921569316) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941709) (lf 747680007421476886) (lf 1941709) (lf 1941709))) (node (node (lf 11879456905) (lf 1138740) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 1144039658134208564) (lf 3959857203) (lf 3959857203)) (node (lf 51132995510293) (lf 6493920521460625080328) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105581) (lf 999889283538681892) (lf 2105581) (lf 2105581))) (node (node (lf 12550660251) (lf 16644104312) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 9371900862525073948744) (lf 106115691405471) (lf 106115691405471)) (node (lf 1826911) (lf 891787497708224520) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 1071971072872398928) (lf 3277079) (lf 3277079))) (node (node (lf 11476983971) (lf 1008900880973791272) (lf 11476983971) (lf 11476983971)) (node (lf 15503794375) (lf 8486529217773582450784) (lf 15503794375) (lf 15503794375)) (node (lf 1099008066820260004) (lf 765688908372852748) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293511))))))
set_option maxRecDepth 524288 in
private def p36741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d643c6c8790f1944ee04680eb050e010c04f5139855644de07c82f8a26b085c7ec513382e20caa898c2c705e944be0df80e4a25b07dc1144769829a14822c5c3ff0a41031e063876910ba20b42c5512b80ca01440425129809a401a893c769018d42ae0b490aaa24b01448035123837e147a890c107094a039288fc4a701c91d163a280a282c712cc28e408182c6020288ec2cb05f11dd642e8774a0ff0174063805d20fd446e3fb874ca233118c2695117857241ba88ac7f9100b21ec402511381320b14072476580ba031c3b288790e9a01dc002822ca22303e4887c069058e0392886c4230975442e06880e305e9442601c80a28ed7031c3b5883110be1a42883c0d105f143ee077849721f51d9e3b380c6a20b202c25e47678ece429c03b476d8eda031a881c7150b1d440606680df05e943fe853880ea1fb1c541bc50fb84ae107439fc05d0e7d43e63b280c6845b08b411b48679102219c35c50f780ba091c01e8072a0fb429c3e0479f80ba00fc214807486ef06bc06680df0e2a0ddc1ce82f8827f017409f88310f3e08d4007800520f904fe02e87550f0204fa87ac71506ed1f7642e87dca1e7033406f82f8a1e31df43c747af90621eba3f8c8690fe143be0fc82a890031f8440050ed874e0be23a2c745018d43ae02a829921d307e411150e781f20bc2872d0a70eb909861a08260a1c7071c870c2c90735437e0488260a1bb42e486dc2590f4e21ca85cc6c92171436617083a2a08f411c3d250d782060ed486550d586da0e7a869c88f0fa722043e950c381f2430a868c10305f1433e40887e10ec543363d788310ec1432e16382f8a19321bc3f350c780aa06b2862c5b109621482861c29d05e9430637090bf8df621b4440887ea17b1f2c3d3c8630f4d1b8e36484dd0a62158437150bb89b216e285cc6d70dc120964408824a16f10cc269486f90e221ba85ac76b018d20564408814a0a31b3c17f83108fa341443e850b385fe0c3a858c6311fb1222e446888b20b91dc63b8887b0e9d42be07e8165010142b625480e48f5321e43d450ab81ea0202854c8690f35429e43487508283017c0a0509780be425a3dfc88d0fa11eae367830f20b61b823adc7ab0f7e0b9a3a5c87b0eb51c6e3a5871aa0e71ae48398840a13f1e6484ac87b0f551e5e030909e8e8b1d9443c87588e87200406387450ed91ce63cb879f0e721d0c3a687ff21291fee3b380c68e7f031c3b287670e721cfc3a687fb212b425403b50a5818e0fb43b390a390d21fea850c79f10621ffa84fc1f3046d04fe0398003027d400e0289002a13b027c172875b0f7f21ec3df509b8136426625180e48efb21a43be5097818e1d9c39f877d028d0ba617487c38e861f0a84ac00707d91de643c8778a127085c535509182a602023c8c85d0f21423e0b48520a0f341e43cb508d836204fa845c2d3065942263248228a10f21e43cb508580ca02023fbc8790fed420e06387670e7e1fec1f55081818e41fe3b3873f0efa05023bfc77f10ba1e7283ec13f00e641ee3bc907990f21d3283bc87b0ee141d621a851ca0e7223443250718e861e7a116c79f018e1d0c3b54225844a0074116418d812e0632837c1f30469063608b818c810f0194043506d803e00cc111506b8e321d2e445874b10fb21f437d5069812e06327e5c6d71f95419e070839aa0cb1b542bc850aa087410c3e846eb8daa1baa831c20104061b1a3a4c6d10c961ba2371c50310361b8c3a48874a0c30534196505f8152122a82ec6d7209140e681c87d0a0b721b43e3c8810f8d1d1e43787470fce0e7a82cc2db073d412e37d85bb209621fa82bc6d10e660cd4375505590761d243f483a0a0a7404401a50518e961f8a113c055044d413e2db904d902a412e44088368a1b1b54270857b026a1432824c6f10e351f263e483a1208f1d1c3f350459116410e44687c4a0830c44809c6fb20261f2281fc6c90dc5205e4388816a07b047436347898e921e2281dc829107a1f5a409c813104722344115039911a21aa81bc8710f9140d61b28710a0670b3c13c50318cfe15bc22c8480a05f16dc26cc86f10e220e2267c4cf01a21362816c1fb03f20d62815c06501fe02027f9c3c91fe5408e8118d99082a363a811d0231b3a10646c647bd85ce1e5c43c87bca0530d7c1ac50278e5e40961b18710a04710ac2098d90a0431ff480fc85d0efd4076203901b8c2a1b1a80cc0d701ba00d280bc6cb0be6405637d8845202721c4441501183f607f4363500f896a0392806c575090d402e360851e8ddf1ccc37750098b0616ea803c0fd00ca05c404050058aea122a801c06508720212800c6d10ddd3ffe36886ea9ffb170c25384d69ff7019407f80849ff3040c7fbc3b505f13fd616586a29fe7026c25584608b8f17242e387109fe317042df87109fd712947f54fef8386170c25385b09fdb01942528435080d3fae21a84d69fd31bec1cf887f11021f927f3c57d1fcb0d9c3884fe38d7a0d947f0c57d0e213f7e2a28fdd8df6208c446887c9fb707fc13c4fd98d921b842f6886d108722044214fd78de6158c33d8fd5851a1bec3dc886311093f4e35e86870aea1c427e8c55f0a8d3f3e26284cd01c93f3636486d70de218a4316862f0d123f2e37087191f9321ac7e3c88d11153f1636486430a661b92273c4e509ce00d236fc6c90dbd) (ReplayFast.packedGroup 6 0x16da90fc529091612dc2de521d830e486e2748556a4330d7c38852018ac2480290bd0c9074148560f081d501c9484e1b483a0a42309c4336520f8df61a9481f520d90fa0bfc3df834aa41742fc36f520984e20d4a903c2ff0695481685f903ea407209c437903ea40313742a551ff80c21ffc85190710ff6002c11b51fd812a03dc07251fb8036088a8fcc56f0ab547de02b8228a3eb0fb48f9d11b00ed447e0e18105223d47c63698228a3df00fc0778257085201da8f6c5d90cd547ae01f841107da446c03a4e199c3e183c70c51e98b46479e2748554a3cb1a1c24451e3836e05028f0c4e90ad616442aa51df81da011423780a2a32719f48c9475b84fa1d6a8eec1bf075607aa8edc1c103d5476608382f4a3af00f403b514b8bc2452a8eac57b0e21474e2cd85caa3a30c6c1e5c3cd07961b1a8e7c80107d541e683c8236874f0b241d391c2a39706a48e591cd87760ecc38851cb834e171c17c82fb01c602cc26a51c9894a101a8b3c4e10a150a861509166a38f13742a250f783de45bc87b51c589fa270a8e1c10705f147062e181ea87630ec438851bf8e5a166c39351bd8072108c23791bb80ea46e687280a0a36f19fc33851b58d361c8a8d9c5d30bf145de0279176a34b0e6c1b091a4a363157c3a051af85960bd2897c067225d46b608384d2a3570eac16490d0a3531cbc39251a786820aec3c687a9234e003c13251a7868206cc0bd51a5860a0d628d1c3a705920be21bfc37f01c9403e0e7900ea3431a8c8cfc5d90ce146762709064a3370f041f551998d020aaa8c7c4b5231d465e19286c6a32b0acc303868ca01f0b5c80751938ba619c28c8c5d90c51463e390917ea31b1e340be518b85fe0d128c4c46f0141461e8439116802b050480f801489a312942685183907a1db43a6880123054616216807aa30701dc00383eaa30308dc3d0880107dd441641e9104a2ff0b5c351517d89fa04aa8bdd02d044545e68388234a2ef05bc84250f1828243c40be517590621a3a87cd0f90edd45ce2fb822a9c37056c70d5171a14e01da884c0ef085a44228b7c74d22db421c11a516b80a242128b4c3c107d9459e23f80b4a2cb1a04152516385ae0a9e25980e485470a9c38682a2a2c319fc388515fa02a17c28aec02f0455456e3bc908ca2b3045436351578d020aa23adc2b103e21d6c13151558df61fac1d05121836a20f2886d07b2119442624a84bca2071cac7ff50fb8e5a166c39150f98ef2050284ec0fd02d6013c842506f910620ec2db488781d6010c1438886a04710dc895501d8f3a407c0a34fd1a152445a7e5c77d028d223685083ec9113043c0a34887811a42723a2c08d0e8908b6030822c8e371bc438d488580d64072440c09321f51ce6031873890ff018483742618122098243dc0f1221921e6250910290e31bc47e548698c5e408a431c06b22412186046910890bf015c111407780ba01da039c05d00e501e602e807880eb017403a407b80ba01ea2a4c6f30a91151637985448bdf1b2c2f745f18d9617c20bdc08f02f508d603082348147023405142638122098a0bec08f02f90fbe03183ee87db018c1f6409f811a027a226c09308990fae03183ea87e7018c1f943f180c60fc211dc061047508de03082368473018411c414780be051a0a1c05f0285051602f81448897024c225444f8126113a050c08d01410c4e367831286231b3c18843158d9e0c52282c6cd0a09142636685088a0f1b3428345038d9a140a187c6cf061d0996048826488a3024c22846e18d921b8238bc6f10e2d0d1637a83448a971bcc2a545478de6151a42ec6f31fa10d2e37a834a86931bd41a443478dea0d1a372c6c90dc9140636685008e331bc438c471d8de21c722f9c6cb0be517ae36585ea8bdb1b2c2f6408180ce02023d2c8710f491e1e4388786908b21c44224857910221fa404c88110111ed644087b48e7b21a439e477390d21dca41ec87921f1200e43c88568fdb21e440147eb8fda1faa3ecc7ed0fb11f3e3f687ce8f771fb43dd478b8fda1e2a41dc83d107520a641e8828903720f440d485190c62142423c863108d1ae644686b8909b223442647e18fc2218242ac7e110a920ce3f0883290431f8441048118fc220423fac7e10fe920c6418885e90a720c4429482d90ba20b240fc85d103d1cee43d873a8fdf21ec3f746fb91121bea441c8870df521fe43f86fa90cb221437d474191061bea35cc8650d7100563a080148e7b1cf400a473b8e76005288bc061222d4236087805f2119454e07a804d210942ce36790b2a15f01948575033813240ca377c6d10ddd3fae0808fea9ffb04147fe44618136118205ac095016917ee36985fa848701a41214279813209e27edc0991fb51ba636886e8880f01ac203408380ca020a044c065011117e636985f88c031b4c30045fd8da617f22ffc6d30bfd144e36a85128a1f1b54287450b8daa142a288c6d50a21021603280848ddb1b443764ffb80a23fea801c101200545463968710a29f1a0c388514d80ce0134857514b8bbe00d28a4c69d05b11d463a888690f820baa3dcc7cb10c61ee28a3c47f0b8d42ae02680672155424602680f500ca42428a2c5b1228713a42ad5141820a134a3efc8310fbd41be15f81b3068241bc1bc879b8f3621a43ed513f836e04fa815c051205502060278080a27b)) (q (ReplayFast.packedGroup 6 0x1940358d8ea7971a1c059848a8e871d0c1f953c98826102c20b80651b094f1e1b6905c88970f1c22553c590da4f0e3e3830ea783085c8595315a62a1b929dfc21b0cf217ca9ded3b51ad54eee2b285b8a773004c00291f4a76f1fbc3a753238cf24c8a9dac41708463da29d9c74d0fee0faa9d8c229275f1a1438851eba0ae03648f5939b819607aa8f5d29f066e4e6a784c3c123d53b1676282511e114eb6035806900ca104c2168d48a75701ac0338520a75301a40328d4b1d8e094478553a7848a091c6b153a5a6160c3a83ed07d05cd4e6606e80d900d6019c9cc53a399f6055c68653a19a22055c67f4e2580d2019c03293a11a1e056c71253a180d201940ac815719f939ce034806700ca34b40ac8e72a73f01ac03384e10a413d868e18f60a73b1fbc1f0539b81ba036403580671ffe1cac9ccc5b109d2148280ed01d047549ce1b281ea906b49cc41a5397873e4e563f588949acb09146b25393821642029c8c0db01960be29c7c5710e214e367278cff049e38ea9c5d2f920a14e26034806707220c1419853878496091c768538580d601a49c1c5d10c514e061258f3ea6ff183c6ae537d80d2019c1c3832ea6f741ec0a247398e7208da9afc30506be0d5289ec0ed036a150c8c4913d26bd4de61e0840d07d54dde0f79375858208da9b9c13b26e315ec28540c587da031411b536f897645c68b8880ea6db013407a8082a6d71fc44035369a032101a9b3c4b3080d4d962ec8672a6c7187496853618d2e1764312535f821a05f29aec2b701d61fea2a7c54f20d11e4e1a0827f0f2605ec001800f25291e4e3c987910f5e1d7c1308005013d3f861b08fe0a1fb06ec16190fca52b0ac494a4889836222229adc05f037242d29acc4eb07a21b1a9abc5511fe54d5615c823aa6a706dc0a3535181ea02123d8c2630f621f84346534f80ae17fa9a6c6630d8d4d2e1c891bea693172c94f8fce92f746fc87d82d70db24d1c4bd89770d3648529a3c69521f54b8687d856b25c2478425791bf21f60b5c2cd929f242949e61ae9278a68b01a4121802b01c94d0e43688430bd54d061ae8710a67f138436350258e6a409292fc04f010d207632986e890330f6c40c85050d661adc2f8930b0621206640c881d108e1f3c92f533d8d6a0c4a99dc6a90d564bf299cc38725e94cde0e09292a66b116424453258ba24c92999c5d304d619b2998c7010dfe114c243532f8abe160c2a2532d86ce1a1c05982a8a65719e410a82e10521467e04d8099233d4c1e3679306a6531ccc37453278e8240dc1875079a0f201da992c6490bf14c8e10a85f29d1b1ccc3754dcd8136025c2b885589b933a346e684651b913a36233846b1d194c8604d80950cfe122298fc81b0a014c7604a80290032025c09d81aca63715f424353198d4619ca98bc6890e314c5643687c720a14c4e18887cf10ee40fa988c09500320264015822905554c3e04a809905520a8c34292e8a61b17b4985c8470f954c26462863f12d94c1e80990b2a60b21b4981c7c721654c0629592ff89ba140a97ec50325f70c4497cc7cf10394bde00c802b04454bd63978726a5e70be415152f190ca211c2f552ef85524bb606a80c905f14bae2e886c6a5d300640158228a5cf1bd442b52e585fe4102971c5830a8d4b8604d809722854b7e01c807521ca2182916d22d0e814b7692e8500a5b70b340ff8242a5b30b1c96852d7840a081c36352d5904a20dc2dc52d381220ac485a52d183ee090a178c103076a0bc2967c60f07e14b3615f81bb0ff54b2e0ac8144a59316d42c652c78db61c62962c1032587070407252c1876a0bca95fc103257b070c07252bb9ede108c7bc52b9858a0bd295bc4a509a54ad61628293256707e413c52b181fa45aa957c63d17294ab631b86311721222e445886aa5570fdc01a529f80ce4a7a954d29301ca025c1ac52a788ce11946db52a59b7e05646d352a38ce619fc23052a190421d5a94fc06b0a454a762598722a537041407b8dbca3e747cc1f852998a86112a94ac27f25294a5e02b813aa52b027c86690dea2fb01248be529381320b3c07252919fe64a3e33f866c8ee3109c27e877100e94a36085810f1b511dc63b8812a88ff11fc26a528b823a41a2944c7e50741420602f9080a50f176c3635285856207c413e8262a507127c30283eca503038c0688243003a0212930c4ab24c149fe1b4825f06a50bee07c80b485e70bec06782f2a4fb40dc3f3527b834a1c4293cc37b060a0d4a93bcb0524eb283c31f8afaa4e73f1c38b52718b9e17b2937c5b91076224a936c7330e2149ae2b9850aa4d31b5c37152678c9a1ba2932c4e30a15498e07d84d486731ccc19c8ffea4c30f24203525f86261ad42f8525d9036220a92dc58324b3157c2dc52558ada495292bc815108617ac359850088eb15a41ee8474a4ab138c288525386da0d22928c56f0166493e0c381aca49b1384287524b8e6a172a924c6c10bf1491e2b98512a48b11648f052438b22155a920c7d5206e414291fc14d065548f61389028a477174c335523986d20d5291bc56f08b21552919c571246548d60a6851ea467061c2ab52318b061522917c08f0126480426e8827245b205c281522b8dae40fa914c2cf0735489e41b8839102a21bc28186a9207d488e9118310a44b175c2ea8034a4471aac81f5221896e) (q (ReplayFast.packedGroup 6 0x149c2948acca6df03c49b74793856a1e4a9a1c63126854a560759294a86713a491a535d811a4d72966c06125994b2624992c8a80f12dca0353f18d024fc28eec10323b943de08690f69f67010c7d953018ac24c0299ac56f26694cfe36a933e88ff03ec23f52cf893e4b3a957c631255d46260769188a56f041c95b52c585924b12918c55f246149461b09250a37b03b48de426185760982228c49b08a121e60dd887890e31b2443850098abe4022a18c57128654fde0e493f6a79715f49e5542385963fe2999c68126654c862ba9320a26303fc898521d8ae24872917c561245d0a8607d82a090c303a443053ef8c1e25e29a8c72f284548ee33e923a8a9f07242a74fdb8c2e4fba74ec72b0dd131f63988ffe98a301349a84c4b8e561c923d9c2cd1fb515262af85671275089e47e86cf0cea024c04680910d0219f4471896b04360a3c3dd8c4b044e314437d4227989619f44b588fd011a024c33a80910d02238c10d828f0f661efca15891b1046023c1138ea5286215fc2a4818712b1089e625867d12d623f404680930cea024434088e304360a3c3d987bf2856246c3dd86cf04ee089c63e86fa989719f44b588fd011a19d4048868111c6086c14787bb0d9e198474e8c4b0df53a76330867d12d623f404680930cea024434088e304360a3c3d987bf2856246c411870d011e50c42bf854912b2154474e902d044d50c604686750122238c14787b30f7e50ac48d87bb0d9e50c44ac86f30df550de3078738a86b1acc2a55433830e1562a18c70d0e1650be0c3942d8aae1b141ac542b811e02449034ed9896a357e16880e49a73357c69c824b1db1357e12282471abd50a610d828ea84f191c3745425860a0ca2a11c3870e49508631a82150cf249c2a0fc635042a19e4a0ec25b24e2210c3d1541b805e006c114541986c20d4aa0bc3cb239150562309192a827174c2fe52a3a54619b2a08c6c506594ee61e083ee8e734ee439c535583e64d52a07c4e90b4a1472a06c5a52435502e3968726a813279c4e483dd13a9501e20b8e54a80b1744312540381fe0be2956cb93255a2e3a2a7c11f0a9d50063bf8144a7ff07bc15f8234a7fb177401a53fb8c324d9a762c11f0aa641a2178cec504960bc29fcc2f3058a0aaa9fbc4ad0aa216c29fac67f0bbe115c33553f3803e4dca9f8c27105494fbe35d86c120c60b1c12153ed883e11bc02280ed09220f049bc87f921461fbc40783e10a5612ea9f5c6770bd54d0e36c85cf26861b82433c5cf0c621b84436884310ce1bdc2f553758c1e4dd29f4c56109ba1402747c56109ba3a3a9f1c7171f9240fa89ec123248d43e63a386e49d271af42924e8f902a1402095c12b27d2106c208841727c63e7a6aac6c50661349608581409a2f06e40a0412b825601ac9f18e931d1d33ce0d38710928f10a466445bf8ade121a178c2471dad04ae03580650b7e35ac6c7812b00d6019427e8d7e8257048c4a3806500d6019c68b8157025633cc09181a90a26252a095c06500d6019c68b810b025634940d890f921ed04ae020806500d6019c68b810b01b60364011906902561dbc3b987790eba478c0a08d7901720d4404f8d5504f609fc1788d5c928f01ac03392550a4616448f589470a66253a87bc0410255416e024913c9f771b042884fb3850e028a7cbc5d10bf1141640a850487630edc1d84f6183de08d27acc7cf06293cae36285249a0b34146b584271ed1341620d840d1ad116fe2df88c78afe4a7a2e0c6e120b60c42001c0ef04960acc41e90810e9a000c03945bf9e564fa446384170822106c2e08fa50b7e3e7a2e0cd051e564fa446381a30b813cb698585f28b83104420d8ccb0b823cb420480dd01961c4433f84d29e5b106c2088e91882e3e7a463d3e900d6231c7488e93884e10b47c94e9180d63a3e7d784231f291e5e15c8796918f3cac9f485c3118d396e12390f691931d2c05048c780d63ecc2138f968b83036c0358735118e232472d85c123863d6272dc06b27223d542168f5691931cd406d8417083623242e093911eb923267b08fba918f231c208841b0b8a3e92463c06b00d2231c79685c11cb5231e159824b1d1e03bc03593eb0862056489f87310e5a23249f288c69d1f01ac0338e911d2610b42e08e8ea7d717147d953e980d601949f193e91b1e363420f8d7ea7d301949f48d99081636129f4c06527cf104c2068d82a7cb222c85c53e39e56170c94f53e1986e103461a526b89c249aa9efcd9308d633da9e4c187060a0d5297fc56125fd4eb61238ee69e574f244b34f298812195a730c6ab0621396e03580691e564eb47944e559caa10b42178fb49cab3ebc2188fb09a0b01940358e5b1a0a39842138e549cb74f7c208841b1cb54f7e03293df081a340a9efc0651a114f5e3fe90a3203e1fec0048140a79316cc9eb840901ba032c26b93c8a7b317442fd4d658d8214826a8cd651aa14f269e491eb00ca4f646cc53dd8cae19542e885fea7b70afc09f53d7a7ae106c20893c90812037406584d71f3d4f5e8f593d9279210249eb53d98a66149c9cf894ea7af0374065806b09ae3eba9eac7c706294f4e2bc8512a79b10447b653c980d601949e493cd27794f4636b8716a79f116433553cda79a108c21693c900d63e529e6c4b923d64f3429985270a6a25044a788a90af205b428953cda792) (ReplayFast.packedGroup 6 0x262aadbc3db27d11e2e3c5883eab6b0b4462555b3874256c693e8310ab5f0074017813aab5b16b4ad5c3fb0a455236260948c854f01ac153530d9d3a0c3c317930cab53061caa855a781fa0222ad2c3dd27d251f42f950c5a18a147aad1c053027556863268e9c9f9340fc7e48718ab3f14d45be4ac98a5e2b22acec10503d6038426a559b8fca4362accc12b125d50f6364943ca98f531c37d559789d61b1aacac4472401564e83b87f8ab23208c2a3558f87ae12e4293904f27d1563625c8b7aa5f7049c97d9300ab170cdc3765589863a0d4aac3c55f1795560eac18bd4ab0b215c4478716ab0715a45db558190ae223c38e557f89d21b1aabec567174d214643988510c2555ee25b857f0b6d55e62e8956eaaef049c980557587fe110aab9c53129a955c6199923eaadf0ffc312556d8afe1c9a5d6c57f0a452e865d68ba0aad70f5c9f4502fa05e40faab4c14d066150961bd9424978f145c3634ba1978e159c2af8ba0978f2e8c2b18bc6a5d71b4c975520f96d2159c5ba5205a41e1f3c18786b10d564812971c4dd25c5559e2d2921c97172e2c4df55658a5214b429889b8aac715f43418bf2aac34fa45764b8b8a5614bc5c5555f97b214cc5bf555d97b214dc4ec555b8e6e54aa5f8c5650ac22fc2581c6d9160550e6170839e93c7278c5668af70a4e2b9a4f1c9e3287214cc56349e3959214b456f49bf93c626fc29389d68043025c010954caab3551c1a94bcd8abe2f32aabc10520bd44fe15f815501de44faaaac6c910ad554e25684af2a4555461b0954103820d52aa7c639160150ee364943aaa9b0d541ab80992a8d552e04b809906ad552606480d303d5551e185830d0069551604b80950359550e2eb8208a0831b3c8205541835a03dc0f5520f90ee483aa9fc48901f6135aa9ec6ff0e4954ee1a995398cca1b1aa1fd43f0a8d54de32386eca91f136c35b948eaa6b0da49cbd3970e3154ce109830eaa6315ec8b3552f85aa18a2a96c683264954ae36986831fc1523ea478510a8d305d42a547b7a8d21edaa94c30507220d52a93c30507220d4aa6ec6f329b9549610d9016a4cb15b493255238e561c8aa90d0b92a3f3f6443686b52785547635593a4aa3720a4a8cc6771105545e0918512aa2b4c2c9384baf8ace157c5d755138436085c4ff5511a06e4cf2a87c5dd0d8d543610d82171409541e360950697e702bc2454bb397e6157c2b38bb2aa171b249024bf39776158c5f95509897216da5dacbb50ac62fb2a83c23f0c59482e364920aaa0b10ac21284191f25540e3618352a17742ec81f5501860a4cfaa7fc213149553f6182838d06a553ee2b684e32473015c288505da0ba05d491c54f985c23fa2a7bcbcf0ac62eaaa7ac6d1060a1b1aa79c6cf10ad1d1e3a386e0a9e3085c63b54ef860a0d6aa76c2db074553ae4239420a9d319e442b531fa63e21224fcc21b042e27e282fc57d20bd539e2b08569175d2b4e2b0856915a5539641887fea9c7049c28154e18f9e5362280c52707b61402a6fc5610ad22eca422c8450fcd537626e92dca9b70f7492b54d98d560c3a575c5610aca2baa5d6c5610ad215945d654d78ac215945f954d5824e5102993c6cf264d534e1098a3c90a7214c3ff54afa95e2122a68c217140d2136426886aa163173c36c90b0a99f14a457954cd86d24162a65c21713f953269858314a98f1fac86c54c58fce1e1c0b054c389d2147296ec6cd25b952f61b0818729795306a398312a97f0ffc28e54ab8db252aaa17c57106c250ba7accf590df552f62ab94bb8d7a1c42a5cc35d060a0dec1aa54b19092212c3e7881b29620c4aa5bc529288152d625185caa8834ceca2054b389d21492a58c6b70a0d52be40d8508a95b085c93854ab8c621b82a54c7cd0f9e206c37d86af0a0d529e1c88726a94b0c14a51c38f06a5528680a85ec94a7128c26b46378c8618dc5295467a8ce40faa4fc6a9209152761b1926ca9371b243658afca9331cac3934933825624ca9eed3dd0c01525e16781c7073552560808084a9271f4c903c175240d5246018801f0275487e294921f0dc9523e0918310a91b1324072548b8da21cc438846e3824e1b8aa44c14d0a45521e35b830ea90b07440725483824605d40d6548187221ca290fc57d10ea20ec90f547f8e5e1c8a821d04323154b9637a86cf25c940e61b690b92072462aa3ec81b10913f767ee9200a8f70f442fc544f840e07e42fd52038dae14a490194649123513c448547989da00d2a3bc5290a5a2e22a3ac6c10a3941168228718a88340fc43687c7102a5102a39c6b70a0551c608284d6a78b4f1437252f587024bd2a24c6f1289151be43686e49cc3215c3a0886d206e3984370546d8c8e3e5a92ed25d0a0d51ae1c7832aa8d340dc18a5467a7aa21b2a32c4dd265d518e01a830d28c313b436341218d82053c090545f829e13b4090545da4fa0e8a882c0f3220944d631f9134a5774aec6b7545b803e08a2a07c3ff281d516617782aca4db1b44936545781be07aa26cc4d90dc9515690390432165222e445903ea8a7131c2e55451844217faa27c86f2171513636486cd15cd512e0de80e4a893215c43690b8a88f149c2948b92a88b0b1417c46df90da1b7aa21c50925f20c523a2c4a10e895106281943f8d6e0c42906c6f5241950f637886d7240950ee85f86e4a873)))) (q (q (ReplayFast.packedGroup 6 0x584ca305663829a48d4a6ec6c50655469617f836d0f91121e054848680430d8404b809901a603548d280209dff03d405a479381d61e4a496c5711dfd227e2b094dc9137227c29985371135227e44f85391259483e0e7839a9dff4e142ad91e9039203925b6d20f0aca15a45b64eef9dde3bfc7815661838248a2b2fc5d7043e17eab2ec1150359596e0679456acb306f48345657806a060caa65655860a4182822c36d208a42ca5d1c53717452b760c98ad38b22486a568cad315ba158c568564985fe5922b19c2132c652afe37a8abeaca7097c8c556518382589c0f5564f812e02641ac4fa586da50e202cc13300b13e1e7d28f86ac9b16c49fb964b839e0d52766cecd04fa0a1c6ff4ecd9bce09fc766564986da0d1a77fc7151dfd285650a8569142d3ea62b285bc9f4b3e9438a8fa8ac8f0ca4ab4833aac8b584cabf5609830a5822b21d1450ab1590616282cb0cd946260229188a3f71b0c2fc4f5b838e41a2797c02f23f536567978d9504963d6ab1fc461095a148ab1ec3cf08c104662e981188f931f24187563b9ade3d0c1258f1aa89b1b3ca26563985a6090ab1bc4b1080d58d61b683a0ac6750e493e90b2ac63117c91d4f559ac23d442088f549d1306042ab4e539d12394ab17d6130d8d58b601d8074a70f084ca2a4fc19f8234cc9c38ec2ac57084c12c54d7842642ca5e7cbcf29ad58a60e78522ac4f033c066839aac470c6c2905613860e589a0a4c14909da14927e1c4e927093f06b119612823304643364f919f863e4438a8fc0ac4f0c2401a559f85aa090a4dcc9b9136e14dc5ba49b98a6214a44dc4fc98dae3f229f1c6d727c5000e03080029717070caa049bf971626fcacf8bd6ac4b06142ad562384a209146a25621a23e148a6b9cd731e8e092c78f490989da2422b0fc57b09ce00d40988510aabf06b40e89068973f15fc4484b8d973e2e34aaf561d81664c6ab0dc14d065d586628e96158d8a0ca2906c6cf24192e7e5cf8beb0a4e303a5c6c52d0a522e32744d6151d11585e1b68344ac2b05546be56139e0e4e1c6ac50d386da0d14869871cac232e7425c8bc4ac1f15dca45515982264562b06c0d101c207aab05c57d0915580e1848328a90b0764a42558383820e6a1bfc37f1e0e093c6ac557d8afa47929c2c5710aa94c1627583d2a48742cc1b690429d5b4c1485c41198d02174c08c85f8926b560c2b2957c92130c2436341198d024e144848681023251b434c86d30d020d9c39b871121a20d9c34081a9055104662e986810ce212bc3518221043e24242e986810ce212bc04d83670da6036c06f82cb126a15c422f8711006a1cdc278864d27f61b1c08c8520926b1a0499685d30ce211842d883cf0ba61a04338932d12673fcc28e492186823ab2484c5d30d0217e434085d30ce212bc01386890c5e490c35193250d020d9c2bb948b121224cc04d92149213026c90a812b126a2484b018908ac1313c42ab56078a5a2ba2a16c1510a49490e34085d30ce212bc36983670aee1c449c2942d0442087c06d924308c23fcc1e79606a48715dc04d845f006a0614278924296071b8485c8b02ac0f171428e560386da21c2a16d32d0596078417c538586ce0aac15280a722390dfe12682571a89009e1b385d30d0209c4336802706fe061c2b8942d06ae0b5c39081cf23494a1e56b84b915950dfe36985d30d0209c43368671095e4a1c23083cf06fd4a1e01385d30d0209c4336932d05964342448c89127a10dfe1388367060a549c943917f06a5009e2e9868104e219b4338809b0da65814b04837f0da6581413885d30d0219c433684af29ee580c362836701363fcc23080272c0e0df41ab93f70a390dfe369960504e2174c34086710cda12bca7b9603013602cc2be9451265a115c81395471fea4e1432484d709150df61be837eac1353dc1b381870ae250b41ab90272732403ab03c69d070203940bf8356ac0b1a042bb9024ac07026c1b3902906a605fc0c3837d01ca009c230952b075a4cb2a7bc367014e0bbc15454dfa9be53dab00c447201957fe23c8710a72b13742b093949e5b3cb418755fd8c622c02a90c21b2a4157ee0c3855a9cb7055472d5295808a4a52319c633183557e631e863f145157de36b8bfaabeb2f2c2b18ba6abe718fc51054cb8436532a8e9c72d23a557c62c8921cabdf2abc10d8b04abdb15dc0ba9201088e064424155918b36529a9cad59110f91eee3dd82908e334e5438c55eb8e621d22af4c361072a05fc1aa4b6b87ba0f6c5b555e78996130c07255e58a522f72af1c5e927d15476a8e85eca7fb1b1c2edc5db27f9578626e905d90da21ac4128fc720ba151aaefc52915c9222e36b888aabbb159451c55dba06e0c540918510abb3111c2a255d7830e52e2aeac3ff0875574e3da87e4aba314a42b286cb240a215ca6e85e728dd573e07984bcab9b1fb43ac55cb8b5a1c8aae4c53713a92936318863f1499571e12f828cab8b077c07255c387ba0f6c5b754d7a9ae2f62a39c21b28e5570631786e8ab7f15945724bcf8aca157c5e754d18afe49be9379048a2bb015c8ae5473a9a229ba40bc52b024e1d04820881728e556f62b281271eb156ee0aa8e84906b20d42dc47b784361edc14755b9866e3ffa9dfc21b277e0a3c3ddc7bb1095561e2b29586a60315942af8bc89027204c980498b842a) (ReplayFast.packedGroup 6 0x30d43b0d2b118f10ba61ce86d50da22b9c3698bdf1482085c3848c7f186230a41d483b518660ba40c890eb184e5c0c61642e9985e0ad436986d50da22b9c5ef8a41042e30a4112827b184603ac04f82e90ec131fe8a992b1188a320c21c843718fe4fb463d4c678da20cec63396d1186153c636986d10daa078cba2833b09fa30c45208ae717be4ac4a785747ae8e1b444f857478daa275429489e109fa5d1636881e3067632d2b54c4912d520fc2ba1c47b01f6128c26950bfa17e52aa92bc67924ad5d065e981e114995cfe1389278a2471af42d3c5a7224541ce83985ea949b1c1c37e8a4d01c95cf60f7973b856608dab9cc43319995cde2e792f0ae6b040c156573181e259f2a23cbd3099a1af484c80e498072f7ca238c02aa5f14b4a97572f970a511c5bb552f8a662f429a4c6d10a56049c57b4bd38d7a070c8914a4d8b324d224e9cbd30a6e274a4efc5290a62277a513c5290a622782512cbdd0c622f8a4b8c1230e0e1c24aa244cd8d7a4eaa0e6d72f039a25c429685290a62264435e8a250a42019c51381230e0e1c24aa2862f0da61b442668a10944f1b4cafc8a26944b1b4c0ee8a2514960ffc5264971839a1b4452e44cd8d761af41ff84cd0a390736b9786d30da2073431f897124ee049c4f849718c7e19044b886d30da21af450889e987fe1da24b8c6d117350736b9786d30da207342968c16839b5cbc31786d30d761b4435e81cd15fa25bc5c98971024e27a4a97851d2e6613363128629096a0b54a4241cdae5e14a429881cd099a54be1ff9732899b1b4c4dd81dd170907363698b910d7a147429081cd0c5e1b4c35d843b099a129cb98952f2e671b4c3688a10899b1334600573180ce048c38387092a8a0392b97c6d30daa5cbc5ee86d10daa18fc5f3572f8daa28fab55c0492d555cb62028522ae571a042ec866cae53085c7565727a6720e2c9a85725888e47b2b91c6d506ce4752b90d1590069495e10d951c8dbf495c36f571f8d8e0c8c316571d84da40a2b8dc6950c4954bea978624ae33085ca8e57178d2a4d42b32d66500690e2e25a838aae2b1a54a91571388b250c2b88c5af0e4d592e25a84ad23d93c3e0e4964a9d971a543134d5189d258f26a0cecb1aa23502765cecb0496091c7704ecb9d960944787570f83ee47daa90c6d70cf25482b86c4e10ed14f462c193d0ae171c2c38782a8ad8715ecb61536b878611349b583e29dff013477f5709866e59ba3dec28701d61ef2b83c6830c0159c604c82d12ce108e615f8238a86f127ca1b570581d201dab81c25f02ea0d041ab8b2eae031cbc1c48726adff04142e556f9803e0212508d6fb2df22972502ca571422086c50256fd8426085457e56fbadf629543188a5aadf718e431f8c10adf3305c31a8c1aadef190460b56f5849637cab72c03d2dc95bce12b807aacf7092cb3d56f1a0c6090ab77d01123ed5bb6087817cadd71a64139866cadd34b5c13c56e7a5ae40cab72c25100e55b8e3a9881f0a755b861e3849707d95b7e01c8074adbb29ac8288a74adb702440478dd0adb31fd43b156d780a208a411196d58d0a17e2b69c3670d02583a9fcc6e90dfe1c0c9fc82f8ada303f40df81eaad9f040421c84d718a2133c2518488ad9b03fc8655541837e5502b65c04f0275304e07e81ea97b72ffc5ed85291825215630393770f42215432256c9801a004c1164ff58596441c7fa56a9a9ca1a32a8fc67d2d5147e622c91f8a96b164ca5a8554aa3b547c353951caa3f547c370507d81de41f403b56c7891e12f2548c4ad08c1266e362851e93332a444cd852913312a4629b853115215b1633f926cad87139c28556c188be1552276c4ed0a41498e23d9262ad7f1cc437456bd8b4a3f0ab5dc67f1fc1426688f84a50a3933ce0de8097020a42620d4c1a919e55ae634382f2ad6f145496b476780ba1d9a458c099012a0a8c45856b583723492b59c49d26f15ac62489378825b1dec83b812cad5f026416680e4ad5b125c1e383eaa377109c23591ba840f09e4103866a8ee300ec3b856ab8782103427e83e0ad53174c3365695ad2a1f92ab6c3692ad95a9e0778076ad4b176490856a38aca52dab50c56710ad5a7e07983a2ab5315c4ad4569d830e5a6e1b08354ad33127c0f7888cad2f111c33556958fa60d1e17f8346ad2710447d156918af640d280ad01527d542ee2b2852921755a3e035806709d21694292568d8dea0bfc35c568b9a8a183c6b5520986be4822b44d21104e2540a908c68124215a1e19896858d8a1482b41c6232b3d514e2ba9452aafb02ccabe55fb8ae257eaa28c68728a15a0634185fea7e30d7c9f84fb381d63eca99ac67f26694ade21992b6acff1cacb3a4ad38ad62b4ab04c5712c11597e342965ea9371b3ca4d53f38e6256e29ebc3cf27e50dde161837690cf1b2c433527b86ca49ea8e5c0fb2395121602f93d6890712143858482808f011c20c83c10bce13f41f250a1a14208e2446c60f111a4dd2b3ec423007e01d2b3dc79d0ea601cc0028236acf30144829545da8ba4142a74c6cb29d10bbe17782ed01c959de2b18740aceb1c8c16b87268107013c04156738d421c92b38c1052159485e90b86e087170b2c95f438987160e2407255b1ab6258d2b37c14d02e551660539458acdb19b4b35c7b30c5959a604a809b0911599e0a7832caccb)) (q (ReplayFast.packedGroup 6 0x36e46e0840307fe1764951859109ad5ed6158827d05cd5ece6218491092636e4bb28dc0af63188436357afaf0236b24e7c9cf1b6d5eb63fe901f02895eae21b861d2502101abd4c06501fe0392bd3c09105761feabd2c2471b660c846d65179807e36da898c24503de0acc2578dbb2f1245e4b5647959b62094407982b725b60b9c13e8dae843b00ac0fb8dab01fa07fc00e8085086e370c10185fd2e325e848878db7009636bc0f6913104f608743ca87a9038206f46da82611b5144c60fb81ff003a03f404284371b86080c2fe971922625e866d78dab1b620a8c13e825314015e36bc68dad056603f46df8db71b6605c489280891b5610e40f782451b7a5ac48bcd1790ffd5e36bcf8dc505aa186c121801d2f195e7ebd08db12f1e5e7abd0d78f1b6e127c6df93790ffe41c48158dab2f425e8e163979aaf4336b4160860f03de08eabcfc0fd210a03f46db849f00ca01446d5979f1b5a02246df840908724de46de87f9214603cc84a880f097a12fc73285b51b82070c25696af250a36babcfc245139e183c3ff907126ed5e7621c8088af374344bccc3b51b655e5e12a979319cd5e560788076af2718bc07e83e9096e10ecbc8c0892f1f05c46d9578da00e36cabc5c0f3097d5e262098dbea5a75df46d680f310b2428c418849f00c65e0c30192db25a236bc16992d31b6a5e1e0db8da72f0b0c846d95783882e214e24f83f08c8b18146db9719081e4a0c42986448f630af43d85781863a36cabbfc24d048a092c6e18dab19ce5df48018dbcaefb5d64673977ba24a36cabacc0f30582092c20b94368003181c0009758aef3369c28d8dc0a0f30c7c6d940018002002c83c47658126123c3b257779b4e5dd6952813eaee736d41938da6ad530adc30284152d515dc685183f0aedf339cbb6c41b1b7d559619e90de9d231a44964882d10b5273e30783c1093e0fca1a6c34d06ce40ca4dfc9bf1d2236124dfc40b082236624dcc9bf1372559429c8533139d2a3e33c8677151d5dae298853717a12d365aa852916995da612b82511e015d9e5a6836d16555d9628a906295032acc5508529152d29e653c8a7b0a522a02bb1d61306553a262b88e88ad8f15f424052a7a54e3962732d6c71cca11ac6de56c788de11946dd517181e245c4b63576181025d46ba88cbaa25b1b4c896575f803e101a96fc0e925bd5d76406975b900a1132b63c4652d8d5d66160824f0ec943fe078842d097e43fc03a5751824a316aba4c12519bd5bd635d956e984b30ec0928c24a71b4b6c96c82aa890b42042428deb80220faa699cdeb049e09246994deb9d8609546a24cefa71a37ac677824d19d537ae12782571bd54e3670496f519f135ce1bf8d729c8716c4b2180e49a174e34ba48d0b0496390aba4d751049a33f26a0cd412eb65d24bac8d412eb65d2469840838202020a50fc4fd081a26da504ca0913f2287abadcd4104a609541248d42aeb3093469657578cf60a3a6c4c41708163622baac4211f5d4ca607f8088a6134ca4a7f9308a2a315dc8a8574f85fe4bea994d3291305590e06b80d30136025cb215329ae9e4ca431795490dd21bb4380870302da5512ba9c09501321bfc38182aaaea3093c12b8e3aae9f18bcb5f8982ac9f0d74b27574d870e46fa8cfc681233d3f9e3438fe6a6cb026c04c9364ae97468433755b185fe56c272ac62f083a3952994c62f26515d26127825704aa3b02ba3c341073d5d16182964ea053026404b830520515c6e85e90b29a5f34bcb8d8ce904fa33bab8dc27f050634c2b8ccdab0bce36daa77c099012e0e44a77531981ae035404d809926315c0e04c80972dc70d741ab4d2f99da34bc1438d52ad031764b8d4fbb8af23eecb4055138df20c3631f97188317174c0188271061a48448c99029095e062c23054ff8132026c8c9471986da1c64b1a4fdba5b63f6c3364c4f86da5a54b1a41cd987e073466e4af185ae19b2266c4af22fd0ba62118ccc839b105c66a4125899a04940e681230d7a2bc462782e902e632fca78c4370a410ba66278af102461af41748bd30a420feca7853c390864f0c35a85ee98cf0fec29042e998ce313c57886d30da21af4174852098cf04940b88c6715e2054c0e68c3f18d632c401d810b01de544a627c125039a3ca40b88971189e30faa78c7070e12040caa294f0989f00ec0e6812515e2313c633815318d6042ca7f8cdd01e2544e03a874d0ef2050aa7fc6bd0a3e14842589470a9e31afc962910f0661319e5788c4f024a073435e84090a42147c2588f2902e2319c61f842d28e233729a4c10b028507d60f781f5061d3ca636986d10cae32fa63fc51b0879319e36986d11e51313e0ee812495e305340924a0d941a2bc410a8a689537544ca7f8a9a985b1ad41874bdf8da61b443284b758866195a594d6e300e925c636986d10cad1d8635e8520824b5d1c0e681250a6214dc4b88761165203f404491530da2078cba2833b197e313c21c843719724fb465b4b298da61b545e88a3b042e2b7a3b0c0fd011231fc3b04971ae8e073409285310a7214dc0ad89710da61b4436a86bd186230fc19d81e303be2dd45e88a3b15be2f7c21e851d288e2ca49a886a10ca12ca65ec8fef2e52575c5944bdf8da61b44174c3ff0ca104960ad81570da61b4436a94f1269226fc5208ae717be085c0928c6705d2) (q (ReplayFast.packedGroup 6 0x407c9ba90710ea636b403a800504751e7e0a78143203e4a943a996f88eff053c3bf901f0ea6087467396831b5a4dd46d884190f3e36f495296f9883221523cfc433254a370c3cf8db6a6eb00bc006805f058e4dd2b41c21d19ce1dfc80f87530f0241c420486452c525a0c6d880bb00bd5a0e204814f0c8a478c1278dc308664a9442a8dbca3c7478c03b562984964a348f1c00504691dfe10e8ce70287053c6d38109254a050a02fc14f1b4e017c3228109006258a416582c705920b146e28dad1b6a36bc0db80911f961fec1bb8dbd0efe10cc6e1860726aa41c421a878119ce4a948f1477f880e180c9a9877f26a958a60118029001a040c0725375a6ea37143118242a84745e43b343a7874e36ca322d4230c8a0c2462182c3057637146d7866528c158860a390212d59508e6d682b91b5e0b046e28c430cca242283cd079254950060dd831f1b694ffe20485b509262044bc551af837206ec6d390791b6943fe2da849321fd418e02e85b509260ddc41e880b10f646bc2318ff30a82031a3f0cc432eca37041018dbf0b6a37140ff80330fc2101c2048db727f24a442749062a7f3125425b8dbb1cca46bc1e1975c8fc312ac33945898c0e0b0412782370f4220443f08588a6eb125424f849b1b7a36e46dd809b10c54b3624a82c30ff54a8e6da81bb1b82040c95152c980c236bc0488db50e9a429c41e92cd1b8236cc951cdb5036e369c0d98da9022e00340b383b5063607ac0c983530b2241a27fbc2c51fed4a3612596a6a35f0ddc25b8dbb1cca123c25d49cf9b5a07bc6dc93750f4220044e750ad859642b286bd0d71b5a46bcbbf8db0a1af00fc1e0849f081a180c1f688010eae435c6d880ef00ea476619092a4a35f1a246d98ff925820b14b95519b857a098a8ccc603233236b416382f905ea0d8c9c686850ca20cd46d951998c1e37148cad4231b65460696d8dac8473500411c5133a0e24d52840cdbf083e36da4c6c42d1b7d2156b3e8db6801b26346de800d092646020d7c2bf001d00364c68dbd06ee00346d681af10aa06fc0de81c119ce369c6d4928d1b6a023c15f913321010dde0788376a2c7199c6dd507f8816466a4c6c377131a458c89981af028a00346d680df0f0241c483f824b2f3636c283fc00d1b5a06bc06f93db27fe445c0778dab1b5e36c47fbc29323b126360e08db490b717643338626883303bc1bbc21d19cd0d6e15b82ea801b5e1410e800c84031874121400d9b4e339c89981c11b6a070c6e081bd1b52003420c8dc5211a1284161878110b61f7c0778376801b07046da81bd1b52003407080df01b2034c10081ff1b5e0d6c1a094851319003610e8ce722660032037c05104521744b6b400d835e037c673800d25a2090c96d8dab20fe36bc12897a51b8a024415e8db11b4e01bc8e18dbd2f6603c40de928d210100368b18ff71b86186c6e2861d1b72127c0068ce680df339c6d98251076a36c2006cdb91b8a180c0d781450f0620041f883f300de00340089081058619127fbcce7019a037c12b8db31fee36c220ccdbf083246060e18dc088335a0c6dc849d0832458e0a88da68397072cb14507f9b5609541288dc320fe36c220cc1af01be090cb4186030c3636e46e1814508321e0c40083f0a26706fc952437786ee36c283fc0cd01be186c8d782f925b60d8c8cc4e9185260bd242dc10f011e06bc83f483180d64c240729293055e0b4c1648daf1b5a36c40f99163046e1e843f091948b130b04127848d0962129425586911b8236f46dd842f01e21d942c484be905f1534951458da6121634322d7811b69163615a82c31b62371408384a9221d134624783c308990876268821d1b722154bbd8dc326120194bc98dbd1b6e0f046d99125200e0074190858d2b3e19146e2458d84825882268cdb309a208746dc88552ef6370c9848065224a36ac12997971b6236f41639620843b5dec6e180fd043a36cc0b891251b56094c6d883b527f20cea10ec21d09a35e1442a421d9b665dec6e1885500ca03f410e8dc103864c24258910f1b625abc6d791252f3d08766d3821d09a2180c42a97811b6a371438a81b701fa36fc2c6882f259236f421a96f91fd916364188855043a371425097811b6a1c54161868e843b2154259821d2d0513466e284a110aa5e046da8715058615fc6d381b71b7e44cc26884a51d2236f2268c4a110aa5e046da871505865dec6e1930901fa019488796af0d22216c41692c90b1a36f42d9843509a244acb8c97072f4144ce42a978101fa037c070821d04860ffc4cd9133011140763d08801277121566d6977b1b8603f480e8dc5230236c4bc7902b011236ac204824910a94606bc7977b1b86093407e8089256210246d58855ae32215280ecdad2ef6370cbc88db1049a46046dc901d1b5e5e3c958979f9b560a8c13e8a02a3035e3cbbd8dc3049a36fc6db83c10832182415992b11b5607bc8c05791859603f4bc6d79905f15deebbd8db92f3e3714bc69790aef710dcbbd57bb885236da80ec4b301fa019404c933705a236d4072912f057e06f46d38da911121e04838901d03de08d412297919b66508c6d8577b81fa5e428b1d3090c12181c6dc91631b894076bbd8daa801f06dc02f901d0ff6425c854800f04754076004800b20395ee611d877f11115ede6e280e3019e125424f84a11b7a) (ReplayFast.packedGroup 6 0x4adc23181430c5611e46dd8db709360f0c226879d100d059ebcc88631b7208746738db7082236e411c87651b6e0f0488d8dc510fe36e411c87652236371424f8143043a339c0068c43048e0e9c1798dab1b6636d414f829b0b8e07ac0b38dbf1b6e369c1e081b707e64084965487f893e2234b4c81f31b563fdc6d74879843a5dba431d0cb1b591d966dc8dbd09220874673841706ee1d940a1805d2f32218c6d782f91b660b246da92a32ee25e9a431c00d2722444a3ced0a926a91d96071978c8c57310c1d88db28b13105cbca4143828636b430182391b865e6488e8dc50c1e36e42c492610c5636f495b84a505e643f48f2462b8472370cbcc911d1b8a050c6d6860f1b72180c2c492611b7608746738db70b1b12dc24d803f084639949b585e30ca5162620481431b5a08e46e19799223a3714160800d00d610cc6de8db70b12444c2c68daf1b820244153458d801a01ac889821d19ce00fc6de8377028636b424a858d0136039428d82c9254a4b2403a458d9b7a12541bb821d19ce00346dd8e6527f20f0c2d9844d100e07ac85381532cf9162625884ab1b8236ec04982a79b6e36fc204821d19ce46bc83141438c0608e46e1800d058e4d140a191991b7108e610e8ce7261208e4301977b054e36b4bae92d9215a36ac01e81431b72181420e8dc500ee12bc3a6967b1b75050e163821d19ce5be40a142a784724c2400686070c1237146dc82cb054d08e66d982390b12036c8764589843a339c0348dad049e019c43f8db5057e5c1a11cc21d19ce08e412797a31b5908e68ca8dc5261218bc10e8ce7001a218c2c68dad0c56162488980e51b5e08e416487971b6a1e7484387dd105a1d343b2458d90c646546e29309001a443c24684051b7221e46de84a3094e16346dd8dc1043a339c1e393750ffa1f74049841d058e5dcc39f887f064e43d48684879843a339c20e8db7226200fc40087572f29218e984821d19ce003443c8dad2eba0b1c96c8dab215a42846dc88632df236f2856c21d19ce5e1443f50a1843a339c20e803d091a47ca43cd1951b8a4c2410e8ce7001a0b042c4911301ca36bc11c82c90f2e36d43ce90870fba20b43a688791b72127c8564879843a339c3b2d7bb043a339c03d8879254916261609309043a339c00680e3091a42848568db910c612c42558dbd1b8236ec21787650b1206d40dd81f31b5236d46d78351256a07bc6d550ad883a1ce2850c21d19ce4284856577b843a339c12782551b5a4b646d55777843a45e46735281810a4a04baf51e39b6236ac748c2c51d2145a617a827b233544c6248840b22d1273e6dc8dad23c636ac89889cf1b89478e15983772efa37142578dbb2f12087467396ad0ffe2004838875723c5420e6e284af1b7612d46e09789078e024c0318377091a07fc6d782b12ee6420a3adcdb10832090c0fb81ff1b5636bc129875aaee706e40dd9772adf305146e0849306ee4b646d5803d2df212cc3f08dc3085e095403b8757102212fc2da8dbe8fc31f8410056f9820600349a24145801a12c40a282c702064d120a2cc431b62146cbb28da7254a5be43a6877904860b4c0a281b71b695d760068103221d5c662138dbeac530acc85390a92c514ffe20c84bea2e336dc01f842d049645c46dd875710221d343bc842d049649846db93ff1b82146c6d392cb018606c402f8da8ae0f369c0db9776a303127c6df82b70832106c8c08daf012212146d6977f286d12166df841b063a36d41908da7254a06dc2425181856e10648c092db2efe36b2b64c5d30bfd4a1601e82b7083250dc03b8dad0e9a01a43d4800d056e4a14a1b8daf2d5e36b28c0c41b286e46028c3d1631b7d446e6e191951b6212a4006821d020a339c88d824b1b5a0b5430d9344a23736fc08284190952446cb838daf0e9a1ea48c38dad05aa5b22b83c21d19ce458cb79d17900ed458e2138db6a237087467381050952003404c82d12ce244bc035812b1b724a9403d911b2d5a458ab64c00d00d2186cb5792d11b5e4a146d550fd89a615d426b50f59b6a0e7487a487fa54a369c98484191b620ddc6de800d00da08e44318db9083a02ec05c97ad215a0fc403486091b5908e667384191b620b2c16382c51b8a36b46d78607049e1e5c3d08801047236e420e92ce8473339c20c8db1058e36b412782cb1b8a181c1628daf0f2e1e7441687dd059236d411c8879800a003428d8dc10e2a43f443c887f067a1504a4a42399b4e4a9420c8db1058e36b41648db5049e0b2c6e28607017208e2856c00d01ce0ddc6de9309083236c48568dc510c603946dc84a326ea0f1c6dd56838d020ab2b3dc7f72d5952568348da8a6eb10749415369820e42b29abc00500560064016809b261236ec6e184971b7218642199368a3ff0c646d9479f8cd21b1a3bfc60f2efe19168ff96c907e500160a7800509d9050e2528dbc80bf00fc1bb9171097a36ec231935680530d446d74005829e369c3228109000a123425884ab094a37046dd8dbd0372024c1bb9096800b006c3bf80051b7a00a4a4a8ce6805300a46d8841900621dfc2038603029e19146df92a50286407c3a9967b1b5a18746e184312de500a60028dbd00621dfc20380230052003402f810710c642b488997b6800b00c43bf84070c06053c32283771b7e0874673879f02864a942168db10f02))))) (q (q (q (ReplayFast.packedGroup 6 0x36fc6e081bb054e370c2188000854f08b46da80071b7201cc0a1841902ce36b4159800f1b4e14641e484a51886221418d8db2845b001c6dc84a500e601ac10e8ce70286059c6d6824b001a4a4c4188daf1b8610cc93086030f2e36dc843803f0e9a5c649464073800e36e4035814302ce36b4159821d19ce092c20c800d091a08b4b8392a51b6a4a4c6d782a71b7a0f341f48dc5093636dc6dd803f24c201cc219874d1b86421c3038796854f0a9c6e0814302ce36b41598419043a339c125822d2e0e36d40038db900d612542478dc51b76026c80743e9801a001c6dc806b079a371424d8dbb213612340a181671b5a0acc20c821d19ce092c11697071b6a4a4cbdb43cd854e37040a181671b5a0acc20c821d19ce092c11697071b6a001c6dc806b26ae403a153c14302ce36b41598419043a339c125822d2e0e36d40038db900d6003424984a1093236f46e28dbb05ae426a116c0071b7201ac10e8ce70286059c6d6824b001a146c6e08493094212646de8dc51b76446c84d82d11b5e445c843874d06ed001e11680c3000d08b60b38dad045a36f411c814305660874673824b08325db439c42398c1e0a9a003c23900ce0f3424b80071b750f361168dbd0286059c6d682b3043a339c12584190c8a1dfc153c60922363712003c22d1b7a0874673800d21365db41168dbd0286059c6d682b3043a339c1258419286e371488d82d10c1236bc3cb87a1210e20043a683ef000e4a3211cc14302ce36b415984190472371424f877e847308b46de814302ce36b4159821d19ce092c20c911b0c1210744408dbb0cce36bc3cb90870e9a4a9403d422d87d2050c0b38dad05660874673824b08320034bac89cf082e12446e287390c0608b46d7809905a203940338da7054e225c11c42a7836e36d40dc918f1b8108e602e9182845b059c6d681f30922087467384170286059c6d682b3049608d43d090870e9a4a3400391ce82cf087467381430832059c15782d51b8a0b346d7822d1b7a08e46dc8495012212146d94239847208b46de816705aa371410e8ce7054e18746db92610b1a36ea153c239028608b46de821d19ce370c12b842f145108e60b382d51b8a050c1168dbd059a36bc04882d31b6a0abc1538409092a106410e8ce72eee08e2153c21d19ce050c0b382af059a36bc1168dbd0122095c6e182a7079a36e2153c21d19ce187415381451b810f3610e822d06e30fa421e422d82ce0b546e28143043a339c116837104ae370c6d984331b7236fc6db90d723010dc615782d51b8a0b346d782d31b6a10240718419043a339c1e683710e9a01ec8ec8db286e3024420c821d19ce017400687a90fda200c41e868f037606cc38983711b8236a42e185b104ca4fdc2a0801308a236ea1e6c2d51b8a0b346d782d31b6a0874673849f093612846dc8dbb1b8210cc6e18db723de1d342e191a71b524fdca8f8e9d2f6e28421d3c03d04a201dc3aa87c32f6908b60a1822d1b86087467382571b6e10a45144377a3de36da116cc43045a36e430e91c9079a47fcacb422d843a339c116816705aa37140a191811b6508e6bc38766845b059c16a8dc5093e050c20c821d19ce180c6db803f078210448fa821d19ce36cc6db90d71b7d059e034814308320874673805d001a059c6de909b1b76024c11c8db9045a125c1e3825704a2446c6d58db31b8a4b4418e8321056e180c6da8da7036e1d0a11cc1671b7a01a400684a501ca00b49848dc30c3a10cc8e4422d82ce36f40348143043a339c006822d1b82129c07293092236371411c8409250a36ac9b292d084730874673976d116d08b610e8ce72eda125c04981671b7a01a40a18419043a339c116911b1b8a0adcbb9873f0ece180c01e92d11b5508b60a1821d19ce003498480e50952371430282b7235e22020b3c06902860b6c00681671b864c24072875b043a339c6e1842f0286095c1168db907fa28a2116c1432d521a5c6e241678286087467381671b72124411686030c36371415b823906ee09446d592d30d190dde10e8ce722f2162211cc21d19ce1d343fb9782845b059c6dc814305b60874673800d25a236ac01e82510b121d543e187950486420c9a241678c3a1f8430e800d09664d120a1c21d19ce36c411c8dc302ce0e9c6de81431b5a0b1c30e96f882870e9c6de8db102ce01ac00683f3028612542478dc51b760b2c04d80e4828718ac1168daf0572024410e8ce7074e36f41bb8db1028601743ce87fa8c5708b46d98db123464a8a1f9c22d1b5e07cc15c821d19ce36cc1d38dbd06ee36c40b3805d01c6123425884b31b8237141f994010372369a1f9c091216a1ebc8b4422d843a339c116824723c508b61d38dbd06ee36c40b3806b028600346d9862b22260fcc24684b1095612cc6d58dc11b7637140f7809326ee0b048388863045918ae6d983a71b7a0ddc6d8816700d6050c11c8dc3043a339c02e800d1b5e024415c8797215241c43b2862b01ca123425890b51b82218ea00935b1b4d18ae04d862b11811d966d7809106ee0874673805d05960b246e28db525464b32315c6150c3219ca1f9ce911b610e9e6d8800d0472370c0b384a507e636b41d3806b222636bc0f9911b1b8a050c179827b26aa1e6484a919a87e70b1c30e9344874f08e46e18167094a10cc88d8dc5001a01ac8898daf21fa) (ReplayFast.packedGroup 6 0x1b3c43286fb108e1f3c41a48558cf2086c42187c7106b30b42f648318b9a1a9c98b866c902f14dc91548058d9e56f2401c5650d9e205a3f0d5c316f60f645d347c18ace54223ddc2ff1e591ee62cf869f0e451ebe31886d90f551e8628f851d029e4aaa1dec72f077a0e2c392479d9b06119c6c047999b923a2a3cac73526811dfe3fc874f07d602ec03a47659fe61d4421e475b84aa179c03c93b707c91d4625184608e871194234906e8e7f04343b8473989324a62348c057218d1a3e3a086ad0bd518f6340949c8c6f160c41a46338abe160c96a85468017002c319863d0c6d18ce3198c168b2f165c744468d8cfe4f3a322c03304f20b449fa43f3842e0fcc18a462b8a52482a30bc5e1027d17f61a8854e8b1b014404345898f7617b22a9c68104e20d7c155449b90861f1c99e85ec890b085c17f87aa88a31b3c7f4414b82960c14a35444f87ba4faa226c6ad1fb110662e886490bf90ff6380848a87e74c2c2f743e98dca05743c48874879b015c028817286ef0ddcafb43bf8b3a148a1bbc97b17dd0dbe2d7942c86b7277c4e942eb813612b495e400d801a38246f4827d1c010b9e2639004854f2ec433b8bf484cb07248344239860a4a2a11bd59f0cd908b615b8886843b26fc2118d8e8403177cacb41ff85161ee418741b98d0a17fa0b3c67d2365051608790f082871a041388670827f11648db40f997e22f345eb407b86c21b548ea405f8de61b349ca40298d0e5872009c493037620f2007c2d7258500360068f3705063b82006c28704fe3b3a005d2ad255e2e6a003c6a3095e19c2002c0f9052a4ae2001c4530cfe47b2000c001020636c400182b51b6a0accbd740038002040c00180051b5a030c0038da70002039c10e8ce71b62092cbba400580024a6c0028db9043a339c24984951b8237143118144800b0004248929a8007000c6d697810009000e003821d19ce4a94005800101ce003c6d88003073a1d44005807a8007003c6d8800b000a001c6d38001019e0874673800d0026000c0d881b91b52370494d807b0e9a1d5c843881100be36e4bac8dc50e420e6c88b802880bf00040038da7253606e46e081b11b52002c10e8ce7027e017c6db413f8002420494d407b80024a6c073821d19ce263403d4003801e36c40038da7043a000c6734013800e369c00080e7043a339c05e813e8017000410e8ce70496004a002cdb5001636b40028db680e7050483d96e4800b00040028013820636c2002c013011e36a40498dbb012236bc00480071b4e06dc000929b000e369c00080e701a208746738c430846050c3fb87790282054c6d98319000a1d543ab87c3102201cc6e182572f160bac25e82e70b660e74231827b0f6656a4334963d0d8d01ce0ff8001019e4b6c1008072800b0004067821d19ce00148f782511b864b6c6d5936300e5050e10e8ce7084600040688c430e9a202c8f78dc325b636cc30b83190d8e573c2a984632c79004e0038da7036e000407380cf043a339c02e883d0ff61d348518013001e36c46db800523de09446e18dab26c64b44039cdb90c0644c2009d29b0001003e08180008017001c6d38db5036e0004073821d19ce017400593db049636c40838dbd001e20f43a68854801f00040838dbd000e369c073821d19ce00240a0901f1b6e1d4cb3e400b843a339c95280078002040c6df821d19ce458c0038db90a3637046df821d19ce36c4bc28dad0002039cb14880f001636f424985b5097d002e0828000800f36c4bc28dad05660874673824b000e1d343fb908710f2002c11c823700260fba005c0070e9a1fdc43c8db12f0a36b4159821d19ce092c8438dbd09220fac0098234800f08746738db12f0a36b4125800101ce36fc20d96f28003001c6dc800b000212c48d78dc0800300046de80071b7201ac10e8ce70286059c6d6824b083200340078db5252636bc03986030f2e421c3a68dbf20f24612039c0011b7a001c6dc821d19ce050c0b38dad049610640398dbf254a10b48b8807a80e700046de8073000e36e40b38dad02860874673851b1b7e370421685b52c52203c9ff400f8016001c1168db8801700046de80730286059c6d682b3043a339c12584191b6e00fc21180050ece1d34005916c800b00fc2119794800301cc0038db900d6050c0b38dad05660874673841900ba0034252800122364c2407282d11b5e024400287fb214e0dda002c001000e36e403584a5001a446c98480e505ae0a9a000c0071b721294035821d19ce050c0b38dad049600341ad82a7252636bc0008fd1100d000600780071b7212940028603080e0efc0008dbb00e644642264005800236ec0038db9094a0034035800f06b60a9c9498daf02ce36b40f9807302860acc10e8ce7049600143cb8799212a2014132833d09a6118c227854102ee52521adc14302ce36b41598419000236ec049821d19ce01cc125918728450a9e6da822d836e06ecbbc400f800236ec0498dc5000e36e425280730286059c6d682b3043a339c1258419001a102421996292846370c3e088590c0e20c41ad869106de36d2000cdc500e6001c6dc814302ce36b4159821d19ce092c20c822d1b6a003c93084090866370cb8380010a3606ec6e0400f800e36e430183ff02ce001c6dc81431b8a08b46da80731b5a0acc10e8ce7049610640078da70a36)) (q (ReplayFast.packedGroup 6 0x501e035806900ce504429248518b9e2142a02c06b00d250062ec86950c594ffe1288d4ca7f309dc1ac4897860a48f21c0c35d0702552c44b4d899b123674b498fb09b2319ac33882d12dd13626a038d891b21497658c84b9164941e683c83110d621adc92e53e78df2510a9edc5d520da17fa9ecc5d703ee17ea54dc04f0109283654d8a0ca79f025ca2553bf8dfa1c1c2e553bd997e190e9de95f91722190c52a53bd97365bdc52e53b7895635429d7cc0b28ee2f5230fc367055901be02881f70c3e021406792d1275e4a040374fb5881e5d527d3cfa71f6a102c7de53af83ee014430f8085019244b403293650c3e05342c653958e96477a11cc5510471376604680931bb115362a684ad2c7908e611c938ba83241a29bbcab105c22d929bac35f06a54d962908d650d8a4292867c2e1155d028e24784670976433c051536389ce144274ac3c11d294296acb96648c3f187c0fb805102ce08a274ac063093e429230fc61f03ee3a5412180d5250201448968065045217d48e783190a42565ca3c461f829a187a1f2c4fd00920f9274ac0511d294d6e3969672a57b13c495e53578b1613aca3c52bd89de00d2844c529147d3a560fb90889b93148c27485b08f3337243cc8e951b95187e0289085019e4b440fb92bd0c36187cb6b52bda57a4a049ab52bd80a2421406792d103ee4af274ac46f1d294af695e8228a6af014484280cf25a207dc31096d685cf1a1c173533d96ba57cc5b144bf892a12fa98bc051045144568e180e322294be63268166a5eb070c2e551d58ba647546d3400f8e5a003a971c143095e484296ac05504514b4e33b920c83e707cc15c8262a59b1a042f0826f0cd94b2e38a8986a5930d7c1389156a587193437652bd8c925012940c4372f5618740199281019e090a76cc0991db1448604791208bdf173c10b85eea57340c4abd9236a56f01940279720a56b086c9834a13a8e6284c10a821714dd1976360865d0ab5441624a9104a55f2fac2958c0ea55b1c941c58726a557408484652a585e63d0288ac10709ad112e22591152d5942f685e825ca3eb09c4a8f45898cf20b8410a858895bf15a41ee94af089d2a3633c8677151928ae5668b1b172e28ac564c217278218d4a8a4ac78b2a502a2f7c6350bdd269e0ba91f4841309bc2f08208934b1f1c8ff49a393462b1c5648ade9347268c4d3852713492b1e29a852b158d40ee81d9230a54704dc2034e618d92398294ec67716494a6e29492fea5331a548f6528581fa44aa931d613006a178499f522d8db218e437052238c924f62905c36d219147fe41b87e523fe0e82902cee91e86091478d51ffaada16e28fad695074138a625784609a0334040ac8e28a3e70b5c1cd50c98742432485c51ef95ca14bc56541218d8604828f1cb250cee2cea8ecc6511a81475634c91eca39f1484a6e82d32821422e06a96132115126621993fa818f023c2a18499018d422e8459762a3930404bce400f8e4e003c8e951c187421f943f387c710de488a8d7d38b25fd468e2c8919aa2e345c4923519b89d2147a8cccfc7258d277e36189dea32b2fa42b28c0c974714c45d15187981614ac5f35185aece2f826decdbd24550aee15f82bb1e09460e2e98908825f4e7c09751638b22458c6dc5181a5f20c4a8bcc36d111545c60c78ad2826f16b494e412f825e04dc01a4dad8bb236b26e2c6771b89003e082800e8a0315942804d89882a36228b6c63f2e5145a60e191c0a2c715aca5a511d892a573a88dc36528b12b762bb8adca2331a0cb05479383661e4a225c4970895445e23284d0a0ff124483f43778b660dda888c09522213b2e2ec8ecaa1fb1774b7550f581d25b7a878c0392e0943b60b296d0a1af128c93150cb82ae5ad2016c0692d5d00860168020a18f1cc4a2947b98e5a1ee2860c08d2db506360e2818ca15b0194b3c50a1895a5932841c3612cad24b6274892ca1031b3c902507b8de6574283cc6cd2951219e36c8866a0e319dcad2506f8cf24efa831c67928511ede33c87b6a0a71594ac74021803200827fbc56125c53e4e183950e9b1b15c4a5e4d5f8cd619c42598d5e9aff015c829408382de020a4dfc0572d864a5a1d6c1c725250e961d283ad0e211dae0dd87150ed5087610e89bf08364f9a10ec21d1afe109c20f8d8c9aff3e4c2168d7e843b08747ca4fd9a77a3dc27e8c43927951b7e2b383dd0a521b7a3a1c883113e20a43a185449f5f58d486488169e6f16dc2a284b7088e5b1a796c19d0b7d3b3e2f18650877b1cbc1de4e91860a56a2745d2db06a52116a10884521b13a2629593ba9c1308fc1044e018d0e5c8a6e2c56929b5370e36494489b8314b4ab54dbf8da64eba007c4a9001d36f68649634843b08747d74dbb8c961bb26dcd6ff09a6172a6dbc56f0d06115622a84889b6b12a426b47bd848a1ef26d9c171011136c6496845d0b4e03926d7c213042a2bea6d6c69523da19cc34087b29b571b2c3668b769b531b446a886c69b4f19c43358ce785a21a8a621c10303d52fc613b820897af53249384bcd8e5656e24efc32b065a0b4cb7849d38dce1c424e7c5cf089d2636366922c877b0ef439348c186f60c1491f48b78d92430244bc381077a4bd2446c67d2d91221e10b8834910307e4819487f8b4a50ca43cc5a510c713a491b4859808a0f84b6c80a0906b) (q (ReplayFast.packedGroup 6 0x1b1a15ec33f057a112409d42bd867e2dbc22482bd170511262ec86950ce50af62b188fb1b560ebc005864f1722249c38983af09ba0f7479d89011d723e74224892f06820d0c7c487210ce63eb42e685df057a41ccb1b8f990c1a1a4cb70492f96362c5c36c86df0b362c4a48ec00f21f50d361d78b93123a2e3a19fc34d067e1b443958c4b25ae1a7432d8fe504f10cfe5b7834d17060cfc488c6952a7a4a6219fc56311f636ac1d7800b0c9e244419f892796fa2de448ec6d9116d0cfe26e83dd1f120cfc75c4693a9ca1a4a19fc3af16322e6c5ca833f0db2173c8394911801623ec1d78b7717262e3c36c862b237e2e12481c3af116d0d36167834d0e0a1a04b7449019f563e742a18eb8869b0b3c1a68279040e081439086952a721b44481434d84de2404368872b069a1c42480c9010d7619ac39086951207002c3278cd918da338c666854317022dac5b9490186d2097c7f2872d17422dbc6d583af159623ec43e87bf23162c545878b11162641ec58d48fb8cee2e42478c2712a06050a46bd34f0a21222e445835123f1231e25a9144911719fc22c813f0cde17648c743af8de22e744459567075d230e00b92bd2d8200d2455d4311b1a1984a1748a986c2493a452c6c7113b005c8a5488b8de62e0a40bc6950e451e76093852b134a0c421d7c6f516310ea682a85bc86ff09b42be80b306fe0f3c8f2437f802e0d84841803506a25972171c017285e48cc13692bc83731a0c802413b8ca63a72095c6f31fbd01ce07780728087010c14181f1013e433413040dd8206511206cc23f0c4d01ae083910e80d31764340966b0ce5016e3ce8cf0802f005c034805b066a31f2034d1eb002f005c46140679ee63c6c3078f84804719dca1b4017ab32005c035833300b5005e45288fb125e008c033939f002e15744b3894b0a56049ca5b891d235e2572011c92f2d1e4e64011406780b601a403382e280d724bc00b857100b6037406c937d0b62501a00bd39f002d01961228c2a804b352c69d82451ac1005e49780172712016c06e80d9253e575c2d8401780b6076c4978967004a005c032889d00d622aa032c017004a24bc4b3805b00d2019c29b806512a6244440b886d10ea1f1c41d88c7111616e41b48567065e24dc1da83b9124e23c4a1482ff2a66235a032c92f12ce005c012806500d71b5c46390ba80cb259c2b28537118e16e491381271205008e03580672965005e02d81db00ca0ed41dc894f1152008c00b813b124e240409381b880cb016c034806700ca0cbc1d583af124e3f02012c92f12ce250c4a783a900b6076c45485650a561cbcb47895d004a0eac4bb8726804b016c1b2806900ca005c0128d7306fe3f0410591f10e2204ac2fb8fe712de41c44a043a9928624bc4b3894f0aca016c0ed88a90a561cbc1d4968f0e4e25744bbc57f0b7220dc40a95771201250e02d81db06ca24bc4bb83b50752250c4b385290aca016c397836501ba0364035806900ca008c00b80252d1e1c9c834857f0b7220e4913886f02461b940d6862f1a8210fc8f8847f0e21250e364805b0e5e259c0348067113a244429b86f506621afcb478d0d0e22250c41d86750abe220a686c05b0e5e5a3c39389430afe49624bbd37d00b5249e00b8025124e088a0dcc06900ca06e44bb8cfd048a33fa4bbc24704a238ea497c1e300b5249e02d8363002e00948f893b089231a0438842e3860a0dec19841b980d201947178cfb049638c2095c06900ca005c0128fc122e635ca065ce3b19fe091c718405b8196016a06dd5bb1c99016e02d88c300ca036c69e81b92722358a06dc0db1186092c9c88e7a81b7016c46180db00d23b2486881b91e19016e9e488c301b6032c868805b1cf6092c1288e7280b7036c46180cb21a201a4033806500b6344468782451a19016e06d88c3019624bc86881a1031e4e6c9e4892700d601a4032805b0256350c6a48d1f19d639cc17182df011e06c489d8759107a12444bb85c3275104ae06d88c3019624bc86881a1031e019468e82451a42043c0d8806500d63574461812b028e58843bd87831a72425440092cf1ace199c69781f31aa5347606d88c3019624bc868818f2736249c03580651a6e34c468e82e305be023c0d8810f212e12742488d3f0b8634ea497d3c91186036c03380651c4a388c868892f048a4e8a711c15b02b2091c711541182b60564713492f80ce01949d040cb804a566400b8229125e032ca08864d06754e6e06580d9273539ee9e488c300d239ec0ac8edd048e3c3273dc06900ce39d41238e7a925f04ac497806500d611029e4c0cb11494eae32696bea3b30d849e44d4f86d25a724c2d0870e9a4a324bfc54108c125de035806900ca353c24e8d4891c31a14b9140cb8196230a0dcc06900ca09441228d4c8197009400b9411037208a44c2833701b6032c034806505f247620dcd411066e25fc4c28977124e230c0348067245a21b443b87c70fd623ec0dc820b061e0bf490983308373230c493944905c223849d581b8a893249c461922d280b21dc3f583a2a7571b049d54985a822512419b806b00d225fca0285d91f9a2612a24c06900ce0da419886c5275550de3799676a867173c1f9542986ce02cc34382aca8470d9c342960ea21b443487a46df8cee1b7a80ac6770b9e4052a08c06b00d2019ca05d4110a41) (ReplayFast.packedGroup 6 0x14169358a3e864f079431f862f1f3a1b74321832714be1b5c2ce89910a62141493b4f9d8dba079431f8643149e54c451f92770a520ffc984862f1f5e444c4c847b98f723e740eb4505824e40fca33931310da179c35b85048d434ce425a935083cb1b7450886dd0c861a841ff914b17ea07942bb917322ce2f728b9c9e70ac255cc57d432787fe46fc2cd94750a460c9c314514b8b22530a2cec64303cb0534984862f0b160ffc36094890c5216742cc824101ca254c03f957483af075c0f25139827a0572887d0b324fa4352007c72d001d1a8660086dd15f6190cb7d953117ba14a43508b5d03b6443c4f346a187fe18bc89c89e70d425a0460c513987fe4c243179113829a52246b28629222618927d7c56529a91a867d7922b167621d443b883b0fd6496c1d08bf506d2476234fc6a10d3e039288fc1310069403e1c3900ea227090425a8b7ca21f1594ab94fc986da3f221c2c38501c943361ff970ca17f0d7cb444d8d89d6363285dc3691061429689a8a28928715f44a1509b88be19aa84cc25f1061425e2b48dc2889315f422448fb91f62e42845c6970d320392841c69726c212ac8f6507b8552404496a50738d964bc282ac679298d409e36a9690a01f0ccc1de41e583ca0392007c00f0e453f9634a87289fbf05fc1774f6b8b5a0392706cfdf1ed6119c2328e0c9ed73dac2378e0e80b7016c9ef846508de33d27efce111eee11ac7b645a18b421c9a7e7d65903593eb62ec95009f57082c79d4f9d872e4d6a7c2c00f2a450d0e22c83428017002c2708f849f132e2429b89bc9f0b4dc40054f3ba9da50a276cc3670166557a09dc36702753b2e89c82a49d73190c66f4017802e4d8a747c0171db139ee00b93ce9ce7005c9b24e43802e4af21c0c0170701003e00b800e9c77005c8524e25802e4d5a711c01724c535fe00b8d7e9b63005c9564dad802e422a6afc0171abd36ae00b8db0875b005c1d643bd802e0ef24dfc017137d0bae00b82ea8bb7005c2ed4d8d802e4ff23d0c0170f41359e00b909a9aa7005c9b44a4d802e293269fc0172b8934be00b962e9a43005c9124d1f802e390a68ec0172e81343600b946299e7005cb934c6d802e5c025cbc0172d852e4e00b9670971f005caac42ef802e0bba1c4c01707112e1600b8cf29703005c84c438b802e0e2a5bec017290924b600b892c96f3005cb22437d802e0df25bbc0172c3d2dce00b95e696db005cb094b6b802e523258dc0172a8d2c5e00b954c962b005c99b4b13802e444a588c017257d2c3e00b9292959b005c9544a2b802e4b124dac01723f9269600b921492ef005c88f496f802e403a072c01701c9254e00b8fce806b005c01a44e7802e139a005c00b16f5253e0ba8546925f0d7c49749278aea247600b859b1239002e4a7872b0da2002c1d789532d762db45c8892715961ba431788871451254e0058953129d259e1c895270cb6312a4aec3dd1369254e3959590929f2e6c5c8894f0016559c1b08b8917062b2c83d892f11f5253e9a5800a925f09c4a9349278cee2dba47dc6791509002e5bd892700162c64497872b0da23f9c5c88b89150a19e42b283af256a2b2a005c92f0e56002c1d78b7b16de23ec9708b892b7226f44018aca92971a1c8134943802e02cc9e5957d19e606b2497c00b10f224ba4a0c39f04be24de16d932c925f2dec5c883af124e2db45b78b9b0fc251dc47d92dd0d52542a493d2e1001524462d2933892071a1ca4e47218ad20f7436f86a70d524c7c9f5434d8a620d32349d3c126165082306c56109ba049c8c094e288930d9c059957d035a111ca3443d18bb259b2034c3650afa5b12005cb7b00d21cacae0806900160c8c5c1856117222a14565867904360ebc41a43438cfe4a62191c72b0da23f9a15ed5b9137901a60348b7a82771a1c05982aa80d32e0c0058b91163201a43218b9b0cf22a1433f813b172a4a6434a972b08a609ac56582ff057a51dc37293c510da17a474742bd802e24c490a413b89ba2b2c36c82ff0f5617a443340698c86158426e8dab00162e4458c867f075e1bec3ec8069057a2e5c2ec92990d2a19b4223825f025615fc394836902760d1215ec56109ba36ac1d782bd064651dca1d4323802e19fc396857526421c943918397073215fcaf3812b088e120215ec695172901a63018069145504ee17f8acc80d315841d790be801701a4005813b0da25c542ec854f03924a2c3634069857a1af4005872b06860c8cb8a86952532244422480690d025adc81943238276002e005865706450d366e2946e86475a047658ff31b59002e5b7800b11f60c8c5b98b7d16f21b642b18902868758f42a691b4864715a400588fb1b562e441ee83af2e6e2e5215ec2bd0e160d0c1a685d925323fcc191434d82760d0e15e87070e021c2c1a185d90d2a4a643928ff32e3d0d0e5b7800b057a23ec1a18b7916fa1b642ae89028687002c1a18b9b172a1b6436f857717110d0e47d800b0aba0d3215ec2bd1fe60d0caa9846107a204ec191c6d10d8e1a54316832318950d0e5b782bd1fe60d0c32b968086870af45c1800b11f60ebc2b189270c1a193c00588fb1b560ebc26e8b1917362e545c887e10db2173c75c8f3b068641ca306c563001623ec1d78669124e193c00588fb1b560ebc26e8b9b172a2e443f085cf0db23334839833f85fa)))) (q (q (ReplayFast.packedGroup 6 0x280c33d8a34a97b442cbd454b7a9422abaa5ac99f0cf62722835c4c70ea13d5634a8681213539968358c009b133d547328d88a2bf1b2c8af54b38ce219ac34e92b2a95f19b433785df08c152a628b831f0e4d528633d8bc2a93b48f40cb8552a92b116ca35c69b0cd52ede6008677176d341668289bc9caf390ca354a8f951e395a322c89d0c8a00d284dcec90132227484d8034a91b1a9ca315485896a369aa3cd06b0cf214a454a5477967619e453a5473964a15a4596546f966e15945965469ab0e2fbc2b08bd4a80f29fc33c8b5c9e9719dc37d44878afa11642438daa9caf2efc33d8aa897fb1bc43798bfc9c933d2c27e8e488f33395c02d81550f3126dea038aae92bb26dc4ae89baa0d719e454f46598bc2196217bd64105ed294e52984888cb3227432c80991d9140662008da69f6b2f9c2b08bf889df061c2b884ef08be156a7d8c1c118253e9ea348c169f3f177c322c64528893e66353906a9f2b033c06886a28cb32274332865901aa4062601d72f2a5e300a5d2c6f12b09105620a95051f623e8c2098f98882b10547d34a89974a19dc33c8a88882b3ed47cf84151f293ec620f840d1f6151ae22f83d287eb0f241fa8da6a8d319dc5e14ba5952619ec5d24a25944a2f9a9d3c67f236e4e9c3355005898e19fc8025467939219dc4f34f8d9f1e35f420b8f8ca8c71b2ca505461880e4d9c93080e3040d516630d866ca8a71a6cae5544b8a522f82a24cbe90a523032a23c27927914c6698c8e3aa033177c76490190d45511622b91b6a86312b433749e58a622792957c7511fe610ea4fad2af13e9461e8c389f0a3d311748f44b3d8dea2cf2a17ca8d154a19ec5de53ffa7fe267aa03c679182d4ffe33c89e6a7fb19fc9e4444b88d6112a5e8ce6f17a236829efc2471e61365e2a18d96a7af17646c6d4611b1a00d2953d26126ce48ea096c10b025a3492732c423082e3d3a72bce65254e395a67eccfb048a33f29e7ca4f097228d29e6d08b07a14e6605484d69a0b34144f04f75a79a3512682c4b9139115ce2b990248c133c6c0ac8e7c8c0f34149cc46058c0a181c3048f748c0b3c543028f20a79b3c5420b8f18a793001c33653b588b619aa9d3c2d104f13b26336866f0136227273fce7f274e34f41258edc9cff3c349ff8ec881b739fc12580da9cff39040aa8e7ea7633cfc79e84111ab14e8e01d8039000136266ad840b1ab921a64348d889fb33f649d193cd1ad94ebe0808088a7334e647b753a989722f0a9d1d3b5081635a29cfc0950136120a9cdc10509a94e666b784111ee54e463d3825ca5bb1e8c12e478b8f160582359c6cd10ca211c1ed85eb0d664b7274dd4771d354afe0a691a29d373a6c5bd5227a57e57d2690cd21244d4e2609c9254909b21343704ac787222b1a9c1c6771b851a3e370886d10de210c34752ef81320254977537d8d66141a224d2ff02461122980c099012a0aaa5f6c567116d2b3656693010ac22fb29b8c569178929a6533856514d12ae655b856515714da6059921e9e1f50a406e813a94c7092c78749f993f2282410a8a62a6cb15dc48e4f6b8b5e3daa5c0c0e3170146ee07491ba9b9b1b3cb4642e39b9a0b8a390c5290e41259e3868966897f03cc25f444d8d4a1132417c4ad105d4c1e324957881b3177406c48a98ae222a2478c35f11e11976385865ca2d304148b445a18e5a16826ecc08f1bb13cde2af8f36a43f159490f47bd85661ef2347c6cb0d1d4a4e37891548eb700c49eb463f807a1d6a242c63f090918de2af86368c5715943155105856e44125c0c0d7170146ee02291ba9b5713a46d5444d8dee113239fc15b0e7d20be1e7882e85d310bc17451a9820a511a3b8c15b0ee12ed637a930682331a0408c4b8faa962e3a5d7c403260927665d78bb493870f6c1ec89c28a7314b429c89d89d371b749494bd182aa3a6a566d30117a10e561ca8393159916b60f2943a871346a42d68388a6c72c4c1a953618dfe1c0c15252bf8ac24afa17dc29d05f54d6e2748591297d41f6aef8af49e1f0acc83e4bc980ae144a0c4c189179215643628f0e979306242ad4b2ba9ce2e942b18bc896432cac2b48b20a6af2f9429889eea69f2f942948c08a66f533c57151ebaed647aa3b5c4a10ed54c8627095da9cab14e429989e090d339544344b35966a159c590531f86ce36fa989d51f23261a6c23052ada5b64ab290ad215270518e651f863917c5075e08d832a801f075c2cf800ea61700d46909596a5af553c50752cf84262a528f3c5a523cd3f2655e8b071f922b0a962c123002d40d62bb87352069289e51395c917a94afe2b48bb0a113422452752bd980e14a45f152b596da4182956c243058e0a92954c6d918394a7e5278565147d498e06780e309a9079693181e4a52714cc9d751838da6460a93ec1cf0b6108de96d8236a4c718bc0b352598486567c999524f8dea2cc28f9c1c723e5489e5b6933ea44b4a140b945a18732168290ac06f088147f690991d8a3d7277429489d0a3cb19dcb504e8b860a3a2a8dac56b0e213a2e7459568a3034b6c96882a4a2e75374b7845a789d2169a1adc35b0c7218c4bb5898e840f081c33751138daa138c363503f872e0392817c38d071e03927d7c2a525aa0aa27cec6d70abe160c817459d8d821464314432782662db20f2c6dd1422079431f8f9d064e) (q (ReplayFast.packedGroup 6 0x4b227ced3f5251e09dc01a4ed9a1163822730c4592bf5382633f928f0cd609d4a8548c78afa11643469713030e06244634aeb95d62b92679c65719bd2fc6019945a86fb53dc1be4bed84160da441885ec971f495c5394a47844a00321cac67929c902ae33f835f04e2154c05880ab148e025458d8b8f29460e54a8484530cdd2e7e33c8a6a967b02c499a48f1a7a256f4997488b88b2050c47886c111152cd634692370d122e7a590c27121752a361ed8a8c908349c48cc884094970c2c5254ad58de22cf22d0c30515a9167e396859e801f1cb400780cf0b3f1684a8487230e4a167c81f4b1f87ba141a56ad209299a4fc2538c5d91a5d274681c836d21311a3e33b83dd0d1d271e12f96168d1f1b2434786a70d4a4bc24e1c62b15f526ee4e389d107ae26ea4aec9c312b9170673086a50d621702532c6d12b2d292e2f08bf092870d9c4a1463f8cfa18fa2eec5dd1c11177e2ef9494905f1b044174a478bbe5112272c4e520c928c62b095e0945f192490a49ffaa8a2df20dac57d1db1031e0da80c68ed70b0c3b5437f81320dfa461d5d11185222e44597128c7f038c8ea449b885218fa1d3c0ef074d003624d9351001a0b2c350836513fe1a0467981d3136a026415549ff893600349a882cb03be0bd2006c49b26a21a5424d888d03be4d440e981db0dba1944a848019001927ee9738ab48c5719dc56b45f3a4ae280a24dc1e50c56126c2f986df061a297a36fc677178918ae24d888d1831126e52385f3111a126c518862b2b0a27fc51a462b8be6291c24d81e3166e45b4527449b911a2ef436f85670c5642e443a883b093622346e1850d28ce14dc4fd925b17e927ee34097232ea6558236fc1e3111a3002315ca4703c61b5c37885f3111a1b7c5188a4b13f618ac5174a4b911a28c436b86f117da1bc485c886d14024e0ca898a3a8dbf126c0f1888d18022ef434090b910da20544b68bdd0a521b7cab08bf4948f126c34093f10aa6446c04a80ad13fa0df497186c3113a060c91e4a2f963e45b45174a018ad22802518c67713fe533a503c14325c61182500c67729e527fe8b68b2493f72c748b68a2c8be7223436e927715ae078c2f9953113f527f613888f12dc642fc2578fde8ae71b542b949fb95ea1c8457246dfa4063e7423293e88be7223457d45738d0215ca24dc88d0dbe126c2f98a8f03ca495c1868a0693ef1134a4688b68be72c1c24dc6df03ca223436b85f313ee5484a17849b13f645b489a8a710b9a540224dc88d13fa0794a90849b2bb627fa24dc88d285e079485c886d042e126c091924c93fb50bc0f29521140642e44368217227a126a4fbc5f303ca42e443786c924ca55b22f9c1e5217221b437886df111a17cca9089fd140227da4fec1e52a4250bcaef45f38be607944fe90b910da210caf245f383ca42e443688430dae2994533867703c617ca36fc88d1832079444686f10dae42e443687c7154a50bc57d88b70dbe292ca6b8b208dbf223436f81e5217221b43e3886f111a1b2456a8a31286e45c452346df83ca42e443687c70dbe54f2590cb352bae276256ac213227a0c5236fd42f1b862cacaeb8b2129ae2b542b48ae08be71b7c1ee8a0d0be527f650086f1217221b4a9e89f72a42283a4fbc9fb13ee27f42b494f2aa7b28c451e85692a7957969918ae507ba2b5aaefc30d1b86299c2b48a649497292c51895db8ace54f2ae9cc83192e091c61f55d1812e026c2ac55cf86ca4e3aae5c2410c59226e935889aab934f3c51455c586c2549aae1c2131da101660568058aa8f551c95640a381da028aadec6892d2d2cfe1b68b3eab7719ac2a68728a0cf0c14ab44c9581c6419a178c2f1192a34daad2c23f0661277e36089dea5531b8485c92a8ab3315ec00d81391f9d4dc69b88be891830ccc4604e09860e3822ac8c3332cdd563e11e93c8978f2f1c19541e9a6a216840f49508877b0e1c1de55898cfa561e3699034ab0b159c6e1557b949e159c51a55798cf6370aab6d55915da50dc56b556b8a1a26f2ab0c5a7223615c41b391e91b560bbc13582a4aabf5584572543ba8765566535867b15ad553e34282acaa9b2b9497f8aec9f1339547c4554b953e14cc54249e58a522792aa3d2db047a3b2a8dac6191fe648ea84dc0a7015a422c84d4b7f8e22077439b49c1a5b6562229cc53916fe14c44e051758e6a46d2546c52d27d11e068ba878094032a34500553d8dae1bc485c88b710da2804a74867713f554be2b585569403280433d8a30aa07540c53a4f0d849e3c32434c869087e002a867ca9f0aca2a52528c9ff0aca27f2520d0cf14b9264e52889930a562902006c0d30132032406a80d7268a421400654a996d6122aa3cc9b71cca51e4af2400da6120254006530fac2a52a419852f38192035417c930e9a7334e475148b18132025406480d525e500360068d411161545634a951eaa1f53fca84509fa2a640ac1544d49a4c6470a657d09f03e532561788d49048a357261eccaf187a092c64a50cfa19e2d8a8a4c39304ea4522a85c45301c90a3614695d32871542634e869b01c90bee02a82faaa0b2e9c33d8a94aa0719ec59254cfa99e29524e5cbb9175214ac4e554e78696480412f84472325539610a9462a9bb11642b791f90ab21b0438f868ca9b719dc5d354d58d8219aa80ac3dd2029533e33b8a34a987) (ReplayFast.packedGroup 6 0xe061c085d1066e26f456593190f3a2e2298cd5d107032b2c1c08e73866a2d1c5148a8504260cdc4de8d1b0fca1f1c18a8123024e49345bd438187022e24590802716311e7618282bd173a1b44a80957f16f62e0c093852b20990e0619b89bd15960af436889310ba60e0418f831b0bd655fc99f8b1917065d3c5bd4381911a174c3428221043e4c64739945b13350af6565879d16320e045a3934b05790e0619a8380857b1cac15e8b890e561e7458c83910e4a545c5bd95c50cca5402a8bc565024e14ac8ff94e38f8e2054a71479d8e5624c456582ff16422e245e689bd2a42545c5a38b7b0aca1e72ae8c6472d7d545e5659209a4122a1417f89312a2e2e7451495330f8e1f94a9090d9168d548619a95d0aa2f15eca8b52098af65484b268b9d11c21ccc904564d8e562382a90c57b00162e74a8bd05724132d1c852d5172b612c8663e8b21066a2d1a590d26b12622c849b28b9c96432b2c9f989bd16f6049cad849d180162e745c88acb0dae0794370886d13a22e542e79209214a2dba4e8c00b03ca2e745c88acb2a422a1449885d913a22dbc059964d04163ab458c85eb25c628ac96449d19722002c5ce9521150a1a040f286d70dc221ac7e3886d214a274458c8b210bd527465c883af001628045bd8681173a27448f28b470ae62e22852c677214948265c8800b173a2b2ca908a8503ca59341058ead0f5e4f5458c82fd024648241c68942ac9b02cc0058b9d0dae2e44565855316321214514564584160032a71c3110d6e538ab17c631241558a65f88a06aa430794a90527fa4fe3f52b10d5e716b9569636295a49d9f2a641708a489a37346c51449f58442087c01a49e593ca27d23dec2b3048a3d821f1c40b0eba1fc485183c122620f8c3018ece846b07bc12287bd056608d2a69c1e5049a29721fec6ff07f92b0631786ec94fb18bcb5f4a0983de1ef4122973a93f327e45048ac1042629f2806c2ab055a3fc6162940295272a4ca698ae0910b14544424e61a47a1b0c0a148318d6a271c418418986c215c433f84591cc25c4c0c486bd0d823fc4806561fa32618fc95955ff8ba654b43418da707f248ea238c6cb0cf6210c3da8857264611c41484f598d9e3d6257bc4c7091526b64d68af70a562b9aaf0c5152021563e14982249bd721b443588251f8e23c211bd2db2b1e08da463c459118e55f4818434f869e4a2a68bc7790fee12746f58d1688ef11dcaff4e539ca657844cb561d8382070ca4c5457ac1a3e54a2b86a2abc30b844cf5107952a0b845a74e5385c226ca6bdc26b05550a7e14f82f29af335e42098d7a851b0b841464d1ba1b22a12689c0e3220d34067298d0102b6055c6894d11abc206b2687d0f31885342e6858d1b2c3a055c0ad8d11049a343ab0ec0db1a9a584e1268d629a372f440ab815b1a3558269ac8460abf35834a38450f89ce143aafbc7030e0206b40de8c12abeb12a435155db8cfa576a438c1e510e157ce91490e10551579e52a82e11549550e16b951e9b6f09b42ee40dd8556037415641b5806202cc6db81b484cf0d9c183965f043e1a1432395472a860cb4194826d04ce0544881839aa44b0534912888ca9bb4b6cb1c83529b5b053ca6e8dad048557966288482a09f160c82792fe920715bc481504da09a496a097d70d07ee04baaf0c1bd1885413682692feabbf12a46d341d783ae1b1aa2fc30928bd04f609e832aabbb082c446544589d25112aedc5d32791511636985d3288949be36d926eaba30d941de55bf8ba61a32ac2c64d2b1555862558d5eaabb07dc11b54598bb21ecca2c514f8afa453aa9ec6cd0d9e2b92a92c6cd0d9e2b82a88ca110ca23b82a85c35f2a5153de17986430cae3b828f2c6cb23c953ce60593378aca2f9a319c4dd0c6529de33c9336900b086c4024a458de21bd453b4a3ba9e628ec2b08a44a9e7157caee54e5ab7e2bd28b9cb570aca2d3a534c2e114d529462f18a0d0aca294410a917294a3294410b8a68a12753948498a02a9cb085410d8a0e890f19fc2434a5394a6133a8b9c21b1415265633c8a0293171b448b9832e9313262c4c48217132953761849666a97704c44525495a90a2e5aa46c4532d8d521609c850e981f303c2b28bea87eb02bc99a43d38cfe0fd41e946eb9816159c5e144578bb2100c1e9c45707a5142e37584e10e02142a80ac6cb0ad240529ccc4572af92dde2728b770272144a927caf70aca2b9a5a8cb510aca2d62832c6f1249d17ae18292088a0314042f55031a66a41949cc9030a8b749848cc544588b23642280c6af0a0221229d4cc0b27522e6a2d4c5a901c948de33f923708b2466299bc6f12131262e10d898a93c71b744f1858b266d426610d86cb21314fd633c952493f3178c4fc528fa1164a3a9e8c26f11854e0e04c809505514cbe628912b25e30404245450190361402173c0b105cd4ae6b9586710d2e58f290acdad07ee473a901c6c51c752fce2be8bf2a3ab422c001500d8cfe403433591b701523a3a8ccd4850cd52c5e22b8b16a2e3115c01a513da1ca43c289ad135118f0d8473086c1118d44d633f857d06c244d4a5d8e60a26b061ca6e48c38ae2582446149e593ca557285dc4e925711326264905ea1331d04a889462a0cb19fc0718453040e0fe633f845309525b1a1fac3f907e940fe27388a49fbf2fc46bf49fd93fa))) (q (ReplayFast.packedGroup 6 0x174c565811f20790f3e542957d0d0a00c400f83cf2aae07ac06f937312852b2e54289f51e1d2a9e44694ff273227d2542c57d0d0a1b4c8e681df03a64cb4135957d1ace4f2a4d3c20b0fd63cea4a0c6ff06ce029cb9a47b18f62048c82887c50f8e1efc3f2894123151ec62be80b306ce269c0d645878b0e1ec21a3c36d016658d43f287c70fa64144a41834694db1b3483c4a299f3241ca502cb6b27952746508907286270c4ca5887cd0be226f640d937c935b160ca3295bd1749264e3e38825287d24c636792e69033049c9f3881891f73e5404448c181fa36ca3cec731277e3a74a4c91030f3a0c7c29143739f1a0dcc6bc48519e623d741258d988fb7186c16a92d08f3b4fec7ff84eb23a2147a39cc3c308d61ce4ae680a08cbf1b2ca9243758db22144a554373885a106c7c5435d86ba49e413b88fb0f3a0dcc369867d0e220d741ba43738cbe07941ae88fb0f3a5cfc82b8651044a00341b98c831dd60ee48b043738f3a197cb9f8225001a415c47d865106e60d748b0927904ee0dd618294dd13790dce32f800d03ca0d7493c8277060a23eca6e82752c9e5cfca5c837b198e325c0de82bf06e61f6c8548f610f7a574ca5e8cb086e707941bd8cc70d7619fc93c8275067a0e741b9837503761c4c671919903be0baa32fc8fb2e7e415c32f86d3142219441128c830a17142c502465fa4f20c1447d88c12e7e0dec82b95d712621bfc33e865b0cfe197c5088725267e264a498c35d24f209dc18288fb29ba50943ce83b90e2123ee182837b2ae20c14b2794b9126223ec38291ed037a26b247dd73f0bb223ec498879d24f209dc4e88225001a19fc112800d060a593c6c680af091127461ae867d2476059c388861b137b0ee4a1244e78272139a47dc8fb29720c1449886ff23da593c0bf89ac91f717643ce927920ae23ec31781670c8626f49a0865b2add26f649894b9037a0c14b27870523da26b60ef908a91f7078ca5c81bd0bb20c14b2788fb03be3b6247dd71720ae0d74b9f95d70f3a49e44d6865b0e22409c36988fa935b5c5c82b89312bae1764182973f24764cfc47d4931abae5c5c3ce927904ea0c14b27973f29720d7482b866103be24c438881bd0daa1b4c072822523aa420c006862f1327078c47d4931a9720c142ec86fd0d8e047c93c82772c9e4d6401a971704ea5cfc0ef86670cc2575c82b817f1c1203946b39083267e18bc7f9866712620894028930707723f6403449318e6a003447d841927b923ee5fe94b7174223ec4c98931135923ee5fe94b71742297428588fb1263221c60b48fb95b22b9c577907115f9142e28596fd2a1a29b23cec1952971142e52b96fd154d0e061b286d30e5e453a034c069173607940348b9b07022e74565850b16320bfc3ce820b21664f143e788770dc225ec5c48e9b0a6e55aa3cec381173a2234005450b87022e74005888d06c20e045ce800b0da6142c33e91508a170e045ce850b168e01a45cd820b2ace2e0c1b0952703f2097ca948183060a002c364893117121e541108055150a28a417085d30cfa3f5c99f8b6f243e2dea3cac6d32615142e1c08b9d001601a40b397170ca90e060348b9b13a20e045a38acb00d22e6c85c886d0f8e21bc36486d3111a082c8598b190a162dbc3ca90350cea50dcaeb8b828f2b142c5b78acb00d22e6c85c886d0f8e223410590b316322e242b380272af22a12285c381168e2b2c0348b9b217221b43e3888d041642cc58c86d30afa1a0c3ca8b890d0621b43e390b3163201a45cd85d3226a2e0ca438dea870301a45cd90b910ee1fac1c0850b0f3a22323e4c5611b851e761b68b1906d20c14b4d818306c20d4c369893103f2346c110930a8a1701a48648b9a875f1a24438438180d227445cd43358df6538445b42bd82464f4a133d04320a101a6565879d137a01a45a387c9066a15e41338b9112620e0415e8b190416086c542813b04da2dda19acb7b0a162e243ce89bd00d22d1c29585650f920cd41338b910d960ebc8aa83a911f612dc9e5406980d21f2682b8b6f0a162e245a3856704ce2e4433b83350d960ebc8aa479d86722b2c1338b911452085c5a382bd857a2e742858b89066a0e843e487e30d560bfc7e38b19209215fc2c192088a171b44398850b2d761e7244ac57723c2164456e84770b95142e285879d96422c62285c2bd20ae2d1c1338b9116de19dc2bb8335173a459caf892270d964a4a19ac369066a2c642858acb0bd639ca285c30506561e744de9057057a2e7463e8fff17121c0c1aa81c50a162dec295960d23b216c45c185831f011e761828337247d0cd615e8b9d06da415c5a3426784ce0da43ce89bd066a0af45ce923f06720c145a3836d1631099e15e8b9d0f3a26f419a90a52b720ce4a9b8b4714522e5474686db2092223c44a87c70fd650e45428267159658e491296550246414458c50a58f3a26f419a82bd2b7248fcb0d86ff0d8654dc11b4e8d8afe0af45ce87010e622e242c18b8309d2147493085548f3b2b2c7468b19214a2e242e9879ca41348745c150a5866a31f2746c33518fa0bfc19a86d1075e2e241c08b470e663a345bd81270aca4bec8208b830cea573a746c3811d1a2d1a1c0c2bd173a0bfc1b695b3024e2dec2bd90a4866b0af45ce8acb066a0cdc5a389bd07022c641b6920905fe2dec98cc1272b65) (q (ReplayFast.packedGroup 6 0x1e4c5c08f0527362e4c8ce8f21252e3b0c7e0822c8577011c6a28f1b02b638f405181530c1206fc0c78ea1034a07ac1d98ded007203a40098f1907060e1c6b391431e2e3fbc78e87391e25010e0238d450c1206fc0098f190146010c26384c5162646ac0098f190b863c742d980471a8a0ecc6f680e900ba3c44b0a96190576045e16e952f1fe63a840638f168087011c6a286091e36056c71e8111037e0ecc6f680e900263c640a980a323ba063c78896151d422e04589939b1e0a467402192971d85011e0098f19022e170c78e8f1b02a63c4c5498439086a3c7c78a96b30ff21fbc84e92b11c7a011c7614117822e427471e41179e36004c78c8f130146048c0ab8e7d037e493408b87010afa0ef478b92631acd0ef678d83b31bda054c2358ba31ffe272a08bc0131e32054c0918f1b02ae39f492680a3037e49cc8768f13076637b4aa281ad022e0ef4a1290571f9e26e42a084e9081210d428e8f1527ee112c78b43b3a1220eca009c01302a6454c00983b38766068471e43b388ce3512009c0131e250bb69748fde852f01c40344239885e01a2027ca27230d004e0a980a30026102421180891a89004e6f6846f096e013c268801301aa46ac24190d08027286c6a2805d08de054c8d5823904f6477c3b1881110f616cc68782ed07660eec13d91df0eb23c4450d8c8903a60bbc00982bb05860a5c790871124f60e2c25781951c7a3c7478b905b1d41004e78880ed011a028c41e8013036e06cc78e8e7d1d4212b408b892d06520c14b2c4239a3563c4450d8d4500ba03b404680a323121d643f682f522020abc162883d002606dc0d98f1d222e39f47508f17022e08e2241cf11012e026404d97031d423c142418341121d13460278d451e0e37b43f8846f0eba201c4078861223a09fc7908f050cce134478b47f19a8a054c85190a721e23f042338e3d00ae1fc483f8f150c1214649b947f19c7a0444304404f9bda2164028804f1d8638f45288f1f0bce11bc0228a850fe20f9c27e8f1a9527054c25d4a858eba4622528c1530146022421b8f1b27da3c5242cc15310b128ee3c28160943712542498f2107163c7242cc0a3210912fe23788588977028c044446782b63c6a16ecf1b02b6063c71e40a3957203f46a28f1b0146041478c8f1305ba18249f68a3a85bb3c4c54980c901a2028c0678b111e0e03f46a28f1b14a2041478c90f525be1d343ab827f0fda204478291091e42199c88b8f168147041478c8f1d014616d478d40a3820a3c6478e849314a203dc6f680fd02063514783803909763c5c2338a8501460b749b744bb81fa35140818f07097e041478c849314a2039c54984bb101a1d2c50d8860952704145498f18897f3c8456681051e32294407384bf101a1d2c07e8d4500722a9a566c1031e0d2ae607b8dec954f0284549c46f1e252a166a2803900ba3c1c04681051e32124c52880e7019e119c05184bb26de09ec13f880b1f823c14890801325663a841a88f1094a3041478c8f1b083e3c4a51dc51b1e29286e13f86671e0924d663087108d1b1b4439596ba8687116433f868d246e46646d386bd0ab212a4796916081f32944a34929f232a28ec50d862f150a24d433f834301f21be48b98aa71f4a0db410a87e50fc6210c3e98fc7106217b2542c93508b20d0c07c95bf23261a2412f917305c23e941b687e5272e1f4c3559616947724d489a946e943724d489a946f253e28ec07c82e102ce286c8ca910f29c9294649a887928d128ee1a19172851b0d84182818723b20d641b4825f05190d0e1a18934943703e413d8a51141a159454949e388b2587a481c6d3229d0d0e94f890306862a9ca8994e4920751a434180f904f644d4a2243438aba0d941a1926d29e50d0e33f893481f3240c50d80f9068624d48678a8513c62b3250dc935219e27a605993349207433c49a8343120651a21a1c3431269279643f940f137113ee0d6825f240d0dfe0c3889686870dfc27d9337068513ee1a184fb219d278e37c89e289f72dbc2b286f915ca0c3494f434386fe433c1a180f909f621e460744fb81f244d458c8b5106ce15741a3924e86870dfc86784fb068645ca27dcb6f168e0c1413884fa93c72bac1868a3a89f70d9c37c813b06b2082c0c3951d15d50d0e8678b6f0df20d0c55c830d14350d0e1bf90cf16de02cc5a383670aba1be41a18aeb2a3a082c59c434386fe433c27d8b6f168e1be44f18f0f041642c41a18af293c754741058f0e89f72d1c9058b6f179e2f644f4886d0f8e13ec4d38af889f72f3c37c89e509f613e4828934309d205344f149e98dca52ac4f28b8d269e13a44f449a785fe1b949e289a710ed2dbe0da8aa6968f0794a794b3982762c8412f81231e7606b4a4987e4964350a416d945c96332cbc2b28b389597390cb12803486ff0dfc86744f1830a13c48fc437fa8d21b442ae8367126a06d419196431596061c92883051e1e0d645f8941b0d220dfc6bf4acb926a0c8c5654afdac3a07aa577c1c318852b9e3408367055a459405693d095970d9c2ae917328de2b2c2b28c0d068e2bd2565c36715ca0d1c5f44aa797ba159460043cf844a0bcc77041b5836a2a9c36985d322b106d65738027159606d41e74ae7a9fe15f4369836722c22a14059868522a2171c08c933104d62692565c3670afa02cc0d694ff0da6) (ReplayFast.packedGroup 6 0xe4b56877f1bda200483b81910eae3a8403c962d021a03bc39d81291e0e08348e58ec300aa0a82008c011016a3c5420480c31ee900460088ded1e3202d406380f10171031e00a8f171e2a5ab44008757002237b405a80431c7a004cb1680b9a29a351205ac0b5002a3c5c78a83c7092e02e4bad877a817339f40218e3d00264d2205ace7d002a3c5c78a8f1308d637b40218e3d0216005478b8497002606447508f1b036210348be81410edd028e0868ea0802b3c4c05a81171d42028c78e80431c7a043400a8ded1e36004c8be876f0ef2432c8a68e7c816b028c78e81171d4200546f68f1b088e06640a28f19045a031c78a40a3802a37b405180b3008638f478d80151bda028c78984fd009211ec78c841f08c6045c750810d002645f43bb87f507ce178c1128043002a37b405193d31e2638f408b8ea1021a118c23d8f1908fa32240d485c501f2004c78d917d0eea1d4cb988d450092107c27e87770fea0f841e296ab1e2a0f9c3b7878d0afe111c6438ec30bd2179c78f812b086e05f422581b11cf9028e25680431c7a045c750810d002a37b478d801301463c4c09080b51dfe007c6a2917d0e7e11843b780b90a824632090c0431c7a3c4c02481171d42043404780151bda3c6c00980a304f6048402680551a8a3b0c02e842705d60abc1358f0503e2098c3d690a70e7a5cc403a83c11e3208b478a41219e26010c71e81171d42043478d801322fa1dbc3408ea10136010c05182eb04d63c148d38f1112de19b40908ec8828b35140788198822f00540c88dec802b00546a280131e36045c78a841b21ea1d4c40f874f0fde1d343fb80431c7a3c4c27e83c126f24ee429e83e5093e18c41ba4117888e00541d98f1d0146351478d8043022e3a8400881c30136170c9fb851b2a1205cc1c49168822f03a402181451c79005678d80431c7a004c0518c89002a0f2478984fd002210d47f6835b077a112c73e83011d42045c87b43018bb2026c0de8b8506024a3c13a96588603498404d802f003604749eb40159e263c5478d8015018639f40218e3d08ce00447fe8f1c81873c6c0218e3d00260594789924d143d005678a8f1b008638f40098409002212dc21c8f131e3e13f400a8e7d01863c74b5987fd103e04b60f2853c818705948b486ef249a01060f289d6802b3c541e080431c7a13f40318041011a004c0518c871916042c2338f1d038611cc9bc93b901861814692812d002a3a3c3bd878306023c143f7882103e20f943d7853c88e713f402087f90ffa1fbc40f83e10a76159c239904a88cf432c81096b28897059425d43bd9912028c1ad84790956135c56e85c687673514074819886b712ac269422d9e36010c71e847b1fe64954ba18433086a3c4c78f81671a8a13f40778f0705f63b0c69985e71479066678d8f17008638f46a2803b0026066487f8f1883333c6c6a280a30946066426a80431c7a00ec009846308f637b47898427085d06666a285b31e36010c71e803b00263c4c21384fd1651004678c8f130022107c78d40119e323c4c00980431c7a3c6c8c4875d0ee603b427e917d002212fa0a2c73f1e25045e8ad876e818f010c71e810d00263c4cb59959322f9010e021835a8177106c78d40439e26010c074909d1a89010e0218f1a8143129485b40438146028473e818f017601140218013084e10bc8de91bb08c63c6478b84a30b8635445698932817702046a240a18086011400980c70ffa1d7c05d80a11e2a118c2358f171fe615040c78ea103620512063c013022d02eeb5896b31e32170c78e40438026028c644822d0812031c78983b30086118c23d8ded008a10bc6a28439086a020478f8f151cfa0f0405d80a10eba1d64851877d1a2e4a0c8468f1d1e423a840cc93f70e3e11da05dc22d018e004c204804308c60ecc23d8ded1e2601142178d45086a3c5478d80a3010239f405d83bd26f110be87a80e92371010e063804307673c6c1ad80a3076602046a28f131e2e004c8dd43b39e3639f478b80c7045a102400983b3086a3c54b5683bd8ffa045e80f811687673c5c6a28f13002646ec1adc1a11bd9031e0638f1282d712d407241418fee1de41f580110281031e063842f1e3a3c6c78c83b31cfa16d411684092a62004c84683bd0f06407c78a88210ea614fcb988d4502d610dc78f95d502ce0d6a1d9c0a301020ecc6a2442fa13a028c116842f1cfa3c640098d452e621d343bc8116885f020463f43bda55641fa1d9c013034246f46f6422d845a0b767898f1b1a8a0aee2138068845b028c54d4117a11a031e0c78ea0808f5cc423283c3273a1d3a021c0a30946135201cc3c7092e4ecc87a40138146054c0098f19008e351478d8609037e010c01c81eb20ae26e42708b8128e100e60098f19008e351478d815b1c7a054c0d18c8924d6063c56985c31e3a172475083b31bda00e407494911e261ce478b84770ea1010e0238d451e36056c71e818f00863c1c0238d450c1206fc0098f19045a13140518117161e3c1415885c31e3a16cc78d815b1c7a0ecc6f680e900ba054c7508ad3018e3c5c3ad906a822f004c78c822d0b863c7426385b300863c1c0238d45076637b4074805d1e225854b0c82b5022d08b6051815300263c641d98ded008e351430481bf1e36056c71e80431e0e04440f5818f073a3a8415d8f112c2a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8b4b028ac303ca482a150c1e50dc102761468027051a19f4a98811d0da61b241b082a122a241f4115886f013a240cab6409d823a1b2404e956c854354c45728b07045a0a8429881dd13550a861b0828d0cfa1b4c583822d206a2b0ca988ae5023a2bb42b0922b287a21b443b9559104a1fac2e383a12d8e558caf68369162d08b614685d30cfa0474576953115ca2bd483e82732455062ea1c8a0e823b54c414686d30cfa062c116836322ea41f447f888d0442047458385d3054215fc15793e285430a34446822d043e0884461422daa622b941508ad70ad20474583818b2ab250f4a988ae520fa14c40f389aa83170474583953115ca0a8456b856903165564116418b823a2c1c14682a1111a23fc0c58abd05ba2b0ca98857f22f2164483e42dd91fe0a34446821f0442390ca988ae505ba14b43d0806885bb23fc14682a1111a062c110811d0ba61b4c7e482af8d1258c45bc411d851a04742b5872d263e04743968595102e25eca988ae505422b5c2b49559055e2af437a92d7116d0abe563811d851a223447f811d055e464c0fc82dd1c8657ea16ec28d05ba2232157c28d111a047415782dd80ae015445442af88be23fc146811d0ba61b4c58d957e8317174c0a1821f0442062c22f8034823b15c41468abd0dea0794a98907d0ba62b941508ad70ad2223436988ff281a479cabf845f023a27d4a1d42a190f2491422c828d2bfe231a146cafb051a2bd493a82af00d20a8458094ab11fe2bec1468af524ea0abc034953115ca0a8458085cf10da210c2278ad70aea247458386f1098e21dc3f5882510d61b64364924515da13742b086b905fa19fc2408447240215140ba857f24962b0cb1a94e9157a48f453542afaa622b9429683db0dca21b440a8dc52abe491456b42a1a4ea0a3457a8afb2a622b9436e83ff03c6011c15089ab0a620d343728ad710da2054412914b2abe553457684ff02890a861ff828d15ea0a848a58aec85431b741468af524ea0ffc0f1804706ce2b0ca988ae529121da42bf859b0d8a2c1c85c93e514620a461b68abc851b0a3457d8b01295621b441288152a622b94afe872115ae15941508b070de253a4535953115ca15942948290854354c457295fd0e422b5c58094ab10da209440a85650a5221e457686f329d20a44535428d851a0794a988ae50a522bec372886d104a205436e872115ae15940238291828a02cc99a8aec851b54c4572852915f6079439086e515ae21d441d953115ca1594294867f2e2e1764583827321762bb2139c4dd1bd5098e265905e845b07946e1409da33a1cb483e809d10da08ae0f286e4813b2b9443c8aed0de61cb483e80f90e5e2b0c57a87030dfa1bfc47f87b5102a20940a28a6b29d22bec2e98167111a18bc10586e5243e21dc04e80af0fd624241068abd2966111c507920105c250e41a0828a841b549c18282770f2906665348a0e827f13c422c867f0b7e00a424380af113a1914139813e82fb0d8c988900e828b137422441418afa0d9c05984fb027504b636c884d0c25048601580990032026c11586810ce1045e6a88932821702b415440c79aea092c7a440c3ad1635d205dc68128d502e61b68870816b49c442587cf061e1ac441a40a3933a26a4109898e808f028c021822505e602d4b108aa516ba295457d8213008e5444a7b833b1dba25b405c90cd17ba14a40a68c0123464d945fa87c9183102e6a1780b918321a548ce90fb28f102e655282130dae443c86e874728ee08bc1b49066816b028c0218225212602d405c80bb0cae01a4780954b0a5a15dc8b38a94817729aca8e942f2a2629fc05d886d10ea21dc3e393d510761fac9e0830f024651dc17e80c31562031c9e98a9f28ee51e48fe925b1531031e09193d3152a55cc0ee899e818750bc33a88e50186399480280a90b3d030e436881514d60e448ce8879152a2a64abb899f029a55a4ae284c92bd256b401640bba85e42e437086e5156225ec8ce94788173010c05180b52126113411282f30cf202e456188ff14d227dc768951129ee0cec2048153017642e458387b9219a03e205dc67910da21cc42187b508e21e9c991829104ba00fc21740b98086028c92b40b58be6283a051c1e50085011e17996212b862952021caaf05e62904112850b2a223b4419d8047261249dc63a89b729364cf452e80a300861ee460f910f168214341468fb4814729747ea94f9176a097c1b48b41060a5062023cc17155e2c145b18a5d10aa566a021c50d01f10106358930c80770d9caa74039871251fa00ac4b3095210ea009cd4d2c263682008cf131e36010420480431c7a00e46a2803b0022005478b801319120f0c27e80471e3212942198f1f09363b0c051874f21ea01e46f68d73034e472c17d914708fd028e0218e3d1e3613f400980391a8a005478b83c3008200ec20487ef20ee0f842358ded0322028c8be404185ba00e678d80391e32004400a8f17008638f40098f1300920f0c20f846509fa0f843f9881f008210dc0968f1e8083010c71e8f13002a3c5c01c8f1908ca3c6c27e841f008257945b440418086493201cc011007207747f54039802210d425d4011808638f40098f15016a004401c81651e263c6c061924d09fa10e478f86ed008100e678a8d450176010c71e803b0022005478b8f15078e018c04980131912) (ReplayFast.packedGroup 6 0x4d450e957b041a048c50786cf060a1d0481b831504165274849433994be1bc4007813d2af608340918a0f0d9e0ce4a618741206e577418a4339890e04d6007813d2af608340918a0f0dea0bfc19c8a2120a241043e294cf29861efc09a8a5f138e046209ac33d026a297409e800f2af608340918a0f05fe1bd419c8a4f14424104a6194cf2c9a1cac2828a3e86730cf409a847c827b283c09e8a1d041a048c82887c70fca04d452e83390e661cac510963514bd0ce609e813514ba56e409e813514ba1b44507820d0246287437a800f13220ce48ce8a3f235e29247f39031147e283c0078a4f24ce29544ca88028673003c527852b233a28fa09aca1d041a048c507800f149e5a8c0f28a3f262a04d429b8990827b003c1ae813d14ba1a3452f8a0f0cfe0d841068123149e0c148ce8a3f01f20fa499d904d067229241b484e929a248ca1f4c20d0246283c0078a4f0a56149c4c88069029a0cdc09995850dda36ec90a906114aa18bc9688a772a8e280a19cc30506c208340918a0f001e293c8ec8355149205d42af858324b6264c41b413d941e28841068123001e293c36e96a3147e04d44c8833b0a6e47041b4830503ca04f41f440dd8dfe0372106c1450af6144c0a2c00f01f2283c19c8a5d147e11fc5108a4f21121b3c46281e50dca21b443a887710de2054412883b0fd614ec1b091fd14921bcc26e87410cea14fc90f81451e6e02bc0238583111a297c797820c8a7f533c01394c28a7729740f286e510da1f1c5078a1d126242cc105853b111a533a29dca0f14ba0794372886d0f8e2874859820b1442269c446804688ff283c19c8a5d001e28fc07c957303b6264219cc53f067211fc29f87330a76297c368800f01f228fc5078a4f1322049c29592f90dd21d2452a862f14b6173c56f8a77146a3f9c501453f941e288429d8a5f147e003c527853f1322049c295904d2b6229247488a1c8a7f11fc29f8a5b0c96562a29fc47f0a7e4be452a453f941e14ec52f86f1001e11fc07c8a3f149e165429f8a03132a424c4028573106916562f18a0f001e293c51a94cf202a200c2b9c62f2b16264229fc367141e2884462857d01660d1c0d68a1d02fe04a499694fd21a114ee51f8a0f001e293c395905714421416a8b8bcd132111fe23f8bcd14be11fc0078a4f147e01a42938505149218cc2c1817520a628d4adc97090afa1c0c62881ac8a0b01a400784e90ae256e4b848769066e1bfc6288feb1ef2122c9e7447f932211fc51f8a0f001e293c395951714422314a90447f801e293c51f80690a4e283c4c8812714be413452480f90de21b4450785a70a0a1cccae7867508fd1416507800f144207acad880f711522872085c367021513fe3408d7a88af138422b44fb8af62dda269c569163d13462b091c6897f06c4b764189831244d225dc09d16090d3e0e3834e80071a5c001449b8d02426a247d6692951120e362930e88f700cc72b44198d76277a1ebc31913810d362ec865883cf28bc20c400f801e11ec9358a3f03ba26440f38a2107ae297c1a681e524d22924af8920b14390d360938a0e801f54c451f800f141e0d3452e833713220f5c52f81270e621b440f38a212d7656c450e43d7918a4d921a6c1e70dba0d32007ca0f2a6228fc51a8483298615dc0078a5d066e264453e8a352986280c46283d726ca297a1ebc1270ad21bc484c8a6d14aa0f5c97c8068801f15a40f388c50dba07946e1833b001e297a243c0271439120eb6981e7069b077419d41e7941e14142bb905714ba079cac48a5483d30f5c03441e783ce23140f2848303d20d3452f90971469120e0f285f2869b079439a88c506c60d340f48fd30d76297c59a8dc30ac229220f3c6f90aee120c52a89950c7a15cc52e8a3f2ae6079c4c844838cea561a23fc6cf10ae21b4233847da0ae297223dcc7d14b911e627486d10e6215ac44a916288e70db441843358d920cd2238c03d130a1ef2233c1e52171118681785ea889f20544128144889b36f459b444b89c25252224c0e308c110be9bb8a5e87cf394c4c843e5a05e4d8a1e2cd1321e6041c8e18b1329f90ef668991ac87674db49788088871342f48594375842e0b8442a92dc86d7307c1b68b6286b730fc66a841119990d361b1849086831caca7a8391060a4c3a180d641226d0bee291899b0c32505a124c24919d50bae6f48df3048e33e2157c6db272d08ae33d8740840341b48749414831741b4230417994262964554821315fd05de2858c7681472624051415f8e221afc1a9412984d2281208ec5a32439027647c88fd0d9254c4572811d15da1bcc26e8561013a2af41578ac305d62bd483e822b10da21d443b8815104a215c3c4883b0fd6557caa6818b04020b7c09485810a8a123c2db412982f205dc02487fb107a1dcc3be880b02523ea4444846d097a108c0af42dfad3e3ea2100d53105d641f415781e5013a2b0c55e836b21f20b7c507418b851a0474a9882eb20fa08ac436888d104a21bc04e85d30cfa062c55e8aed0da62b9447f82dd24020bf42238201230627d4a5942eb831623fc9b242dd904e1f54a7342af83161cbc47f9351070e1a84116c69d2e2234fa0c5c09d160e2af4146822d03160db4ac48ac283172c1c116828d0cfa0abc53586d303ca42e443b87eb206a062c56142af960e027455e828d0da6)) (q (ReplayFast.packedGroup 6 0x23dc2a4942b044e1f5cb91882924022522292c2950e561b4434281a885c70a540c8950a8533247c4af8955240220ac3ec942b12090a560c8829512d2225c2924295832202cc4b48929127e261c14c806909720a541b4836d26be246a14cc19112d215c44c38929014e02b4045808f01220dfc48d92530fae20ec090921b0b46169c4a6857f01ca3a244538337029a485214ac5710ee2029c056808f0126024475d8ea71d6a0a6414a82cf0ff60b8c25681cf1a3d1fee9078ae68ee3435c8a14525811e024c0488929130e246c4ac903b24a513161a6814288f306347f986d11e561494b0480e11d89003eb6987f3001d0f6605b8009011a02446768dff0ee237ea007c08f011a02441ec800f044e131423c85770e62172c926893f0ad2158c2c88944898b003c2629247001e089c1ec88fd127e15a42bb808b0b863e14386808f0ff6248c4aa8c4f12251316047808d012211e60c781a11ba219846ec400f87b2003caf58479098a022c2bb960f0e621b44047808d0122170c0d48193134a3e146ed8dd11bb20b3c3338dd52596377223cd60f06c225e42bb87310da2023c04680910b964bd40f081a9032637446ec8e8f0f6637746e7860f1bae2b747f943d98cfe1cc400785770da206a457b400f91fa1cc4007960f044e0f6448184792a6224fc2b4856312890f66b5f862f001e583c113808d01221ff42b495311292236449583d920dd1ff649f87310da25aec47187fd1235003e9f98361114e003c09387f5121614bc91784791229003e1b0808f012249ac46c800f12251ff60478091001f5154109800e8ff7583c11387310cfe24e42b188ab12890df6340827106f91fd6920942a8fe7415c4c047f18c36567a2d5d12517a116a6573826b014e16ac2d447eda90a2c6a3e4c57d0cfe5b1c24580af0ee91ef636e80468f731b740f2925709750e161c183848c8b191457a47af8132026c06a80d72e950dce1b980688f43041c267868714a51e5683d82a48f273a1c6b681591ef11e3687782ac8f073fccb1f477f80661a042f0826f0ee51dee01a8b1b2e391de691c82288eef194c376475f8e1608a498041218a1a1d7c2ea8309024213849b94775813645c23afc13902431754182875f02411dce3368e290ce11d7e00c868106ce5c8c056959929f6250427f8daa8a1f0c241828265285a41a2090c5d5060e0d9c34081212602143a090c5d50d861d7ca7f81208ebf1754183850e8c1b0e64b8845d5a49a4cfc09885d30d020d9c27086d505da4c0409c88a48b83424c55245af8baa4c12241c2471de50dbeb5e8f5a864b53fc44682ef82ce0bbc19286d3003a0e1c8088399072e0dbc0a68519090642bc21e448396d656721b7c5f7064a0bbc369801d03fa00cc5bc81f907320e5cad680e509924c4a192c2ef0da6174c1b782ef07320e5c1c8832500aa120c5b59118864b0bbc8c18795006a1b1419283f70a41145e2e08af48907007c110827926250dbe27485a5232e147a177c5d305de00740288057249a0dbc397935126722444ac8857f2b42082c36981e72b3e120c36382fd0a2e12ec02789f117ce18345fc451785fa03e40f28a270dca21b443a87c710760c3c2dc8af486df015c9268221003a1b4c484820b2b4210240f3851703ca16bc19d875f144e0dba3afd647178e567c39445af8da624240f3887f029a1dd43af8331133616bc3b94775acb2064c745477383b21dbca8787248ebf0074acf87728a2f0bcc02b805100aa0074520851710fe1d7cab492d125b6567c06f938b0ee71c943b7c7010e061a423afc14d02a61b14182923504ca2f9c3af8d631c0e3a148868eae8ebf1dbc72484fd0ebd1dbe0008e271c56443467f475f9d52356c7018e8103664dec87a451786763d0c79e8e471ab213f40ad89d686df1b9443687c706c70bf43ad42efab42145c1fb930509d60dbc01982ef06c614723aec30f09751d6e187809c86c71b4c48483f7260a41b41b384eb06de565c18285a504ca1da43ad83630e022e2a1b1c6850e4a36fc333909f087a435c6a9970a85df4d4433382230d421cbc369836305de1a140d482a88a2f1b4c4848b6d006a1b1c0fb96470662145c99c41e787fe079a3acc05108790e562e78635072900e63508c6d00721a747b5475798b61c420b5c1c302d51d4e0fb92d485d727b431a89e684930bac1248ce9049e377a124c25504911d4694b8f2f036a506a3a3c63517ad1ce631a941c8e6b085c1098a8a885b10b40344733883601a2044c089010e0344baf43138ad2085c33b83dd0625005600a8ce68e3f454c8b582ac8ddf506c94b4697842e532232cca2b1b6119168288b3681b7036c9d08d6281b7504406d40cb819633f4128824b1c5d18f66a0813c8c6320dc2de4609a75a35b2302d61d182517ce1ed88188bd31f3c61645c9824e29b22e3c6b1202917068598b3680e30b84038825d208e43622dfc3670921167e35582a08b2b085c18a83f3137a1f322b9c53b135511463678451176a1bec16d820b0fb2594c152453f8abe160cac0453b842e04f2282c6770ace221a243c5d314ca4a9a23fc5350a5e2f5223ecfc102790fa62bb931e8673028c5da413d867204f439586d1026a28741b0820d2a52066c4b38710827b04d450e800f027a55ec1068123141e29740f2853f0b810ce609e8a5f0672533c52a86f1001e) (q (ReplayFast.packedGroup 6 0x13405797092aa21c047ff831f00e50306029811f0306517a05ec57b0a26014e08f800904ee0c14368808b00a6139c09c94ba80a7030408f800904ee014c05e885f066e09d43688133031e3762099c123011e024c0cb95a321ce454c7558d271d3e456412885d3028d02f60478093011a3ac40cb8e0e80a7047c0048277060a1b44045808f011a4d643349159006a014c05e818f1ba502f6060811f001209dc04586d1060a4d643349159006a015c4468053256e19840918361011a051c05e831f06420d54099819b13a502f6368811f060a0304004813504ee0d8404680732d761a3422987c90dce4284179852319de4b6c1ff947080e71b449ac87828013047c182836106b2063c08f8361060a0d4c0608135031a0cdc045808d0122002483682250cfa174ca8f91930ee612bc97c902f0b1a02a46ff8ced0002056c4534009823e0d841828353031a0c7c19b94a506b2002405e808d012206440008dc71bc2310c6098df519da0554039418d860a0d841ac808d012206446fb4185824e2f5209ac11f030e13bc1b086d1011604d4395938f0cba089c07c84e30fda444a09ac11f030e03040c4892906c20c148ec813506b20da41c7831d066e09dcad4885f1826061445788b3117a22e446586cf0cf6159c94941858da2023c049808d02661b9c9c782f30cc234e2099cd41026609220a3c08d012222bc45987b7117d04d6182808f01260234b4e8187071e0e347588dd308ba26d2099c2c521cd047e08f80c1011e04d409988cf189e233209ac0c111a2241c0478091026904ce08f8133123504d64769455042622d2099c36d011e02441a487d30fca3e9409a411f823e0304474891f011e024448293871195047e08f95530266051ca4c95232cfe199c1cc89b52181051e08f80c10266051c860872b0da254c407c82270351051eaa986d1011e02343d986690cce312c0e796e7161e15340548dcf1bba145431693ef1bad04ce08f80c10da204cc3339523189617f4b734133823e051caa9872b0da204cc2a881c9251658242be819322c104ce368808d01225264a9181c71d8a37dc18b934c823f1cac06086d1023e04cc0c280c10116023c04980911d4a40cc167801d005e00cc0c68207044e388c07c418d8126023c0488ea501821cac08f86d103190616060811f0e561b4404780930122312c0c28ea5031b196c0d441858182047c0a3c72b0da204ce0ce819f032e1c44113851301f1047e3688093011a02446fe8dd9023e5264625854f0cb619946c8411f811a024c0488dfd1bb240cc017836e81831b44049808d01220a54099852504ca06146fe8dd901825264a918f5b069e047ca9c40c185320a540c28dd9011a024c0488dfd0a4a030470b9627075903060498185011a0a540d78e1f026614946ec818d1b96099470e8009018202f405f87150f02051a0d7c2990266149414a81851bb206341328093011a47cc70b8523012602346ec818d1b9602446fe8ce7016e0304049808d0c06188c0d78dee853304cc2928295030a0994340808d012602446fe8dd901c241a408f928b0da254e46ec818d201619aa0c2c2650a4a04cc0c280e301c2554c257839b0532114c23c418584ca1494099829505c606141b382cb07b2434499643d988f24302165c2cb22ad061614a90c104ca14941b39523030a438c8ab4185811a0a5404882652a4614940c28df885c7099429281330cce548c36882e324520a649458ec50f3d0a6613295230a4a04cc14a808f012602346ed8ddd1baa1c54090829885c7099429286672a460a541b3808f011a0f642be9661037a376c6ee81ad1baa1c5409182e287b304ccb1e8ff30a3a09960e181330a4a0a54368808f011a024433183d9095a2a442d8803126b209946e88dd30cce0c5c62543d98da23764834928b0a9e00bc36383d90b62048439585490ba6258449288f7129256e4a8b88a087b3023404980e3096a12c42ec83d912f1198e19186870b6212b4253931a8a4b0a54292808f011a02440bf87708a4b0a54047808d01221dc429282950f420d44996866318851e8629287a104ea4cb416590be8f430a5429293cb011628142be87a1259114961388525052a198e0468091066e37da292c52502660a54368866304e243041a787f5ac1a5822331c295026614942a98027217e198cb14477184e23742292c295011a024c04882711bf90f6670c82431bdd04ce1bf813285c7247c3fa8904826704cc14a9334830b0614494413386ce1b4409080f902661cac113938e82670a54047808d012224a40998dd12cc206146ea413392520a54049808d012206040998dfd2452385c0c2c98706da246a099d3f709d2061414a83670da2022c0468fc308be04cc6d584ff04d642b46bf83d9000104ce7e1857123d213a41b3829503021a04af981850242022c04680cf02660b8c33386691b52147c18d8e131c164b2c70a42e386ce0aac15492971a2104ce9c2845f0d0215c41b386d113fe04cc461826f1afe0aaa14ac3670da20a5439582e30ae21242171c2e3052a1cac05983670da214942a4857b0921152607c808f0122169c2a4893b122a4b4c47a4549811e024c37985492401169e04780911272244c96988f28a931b2c41485492a3223ba2a4c82b0fb220a4365942b2a322432292c2e3052a1cac059808f0126149448b896112ae) (ReplayFast.packedGroup 6 0x2ec45f78567176a082c4468bf5035f0c3409e41a9801606a45768b3316a6256c0d781e502422f2c4d3852926ca2fba0d4c00b15da2ccc034952d17ee079436c86e110da1f1c0cdd5dd2165002e0e381a9036a071c1af81a90016256c182952704d2066a0e3c1c7035f07940d741c783521a0c576806912b654b45fb81e50db21b8443687c70992174c446955d025a0bdc1059149061e039417e95e8835306a403487bd111a082c1c8830515322ec45a9867b064a0ddc150886d0f6a3b3cae39418835f2bb454c925717e906a603481a9269607945fa8bef17621c840908bca83534d2c192419f819e03444d2419d82821f4479d419babd228120c6c3770649062612c90b303ea0afc1bc879b0475051e2e9926120324a9a09ac12729c504ce0998283050e3262099cc7104fe31ca098c1bf1725047e08f824b04ae3cca08fcf0d1ec503068ae9296817f104c03440ab881a01a2049c40b00d102463c69316811f10f432a408d8a5e01a2045c635295900a609181408047113c9e588372441005eb038ace8013002436e84bb0012005c43682a10046022c01486ab011a0244aee81fe8117030402680228053008c004801710da030415086a708ce0794046802912ea162446540298046002400b886d05421b644bc81e50dca4d1c3dc89610a5214dc29989491142433400540238012005c43682a10db225e40f286e508ce008c474934711ba14a429b853311b2226486688d28047008c004801710da0a8436c897902424d1c004801710da079437289690a522532011c009002e21b40a340178046005c004808b041600a4047892f08ce0c142ea8954811f022c105802900461f4c047942b0242244a047c12111e5022e0458023002e1f1c004892f08ce0a84a6c89048117005c004808b054100a6049808f104a48040118017001202fc01480ab08ce257a05fc093011e2094900802310121f4c08f8133033d02ae2798023015600a405f4023804604c447188fd043625aa098c0230f6a02340488131051e19e44b540238f6a223410580228263005c3e38009119a02f62cf830e81171f4c3e3808f01221aac1a5830f11d5008e060808d012206a4471401791fa1f4ca15891b017a20943e387b5011e024c04680910312005c011820b062a0c3c09186b724aa022c0ce828f038e24ea045c08f012623540c688da8047005c0c48009017a21bc41287c70f6a1b240468091111a15eca47808b026a418c46a802311b5022e1b0808b24aa061c277813902622c6c9fc8034802f02f43e3801704160af418a412d8cfe114c1fc866a802f02f40458017003a13ea00bc0bd09ca022c05e8579033604b413b8017011604b413b911e825b1ad40d7808b025a447a0d7c6b50af2022c00b812d80120794045802f149617842ee8f9d045e25e4344812c833706240608009017a1f1c1ce86dd0622048c7dd80468313048405e4135811e024c49e818d12ad02f63e980bd031206bc49c81351226222c0cd80271291066e00481af017a07940c488770fd6251447988250f8e002404780930336082c187951d0d6e071e37c854a835f02f40c4808d012206bc4f480bf04e20d7ca7e80b3265a3fe46fb41af8126023c41292010fa6067e49d837f121a50ac477419b8182168405f402981820e7422c80b328520d9c01484ff238506260cd888d0416067c0c4820b0f6a0304046809103530134145419f8f6a0304046809111b20a2c17088ba83371ed4060808d12d6066c46c932b1175066e4b587b501820234048818920c64cac459418991aa2334049808f104a480446d87d32856062446740bd90ee1fac0cd819f017a06a4446896a8353024c047882524021f4c3da80c10416067446d88cd285647f446740bd8126023c412819f24021f4c05e811f911a047a05ec1a9104a1f4c045808f012223dc05e86d30ba6088410f80271c8623ac19f834a8353067c049808f104a48043e9942b0352047e4ab837f023d06a6013891a833f1f4c3da8949111a082c0ce88d911e650ac0138912833b0234048975683372024099867708c621bc00481e5033623cc4aa819d24ae03e42d3892f11b1066e404813310ee1fac3e980c1011e0244929891323fa002433b886f0d92066a0cec0090d922554970819ba86e25120c6c5630a95051e2338986818303044b588fd0a7624a447e808f012251541ae891a8183051c060800908ce0a844bd8986828f04f4060800912d23f14916806903ce25e2060c0c1125104d6a1588f28267024c046867708e9047e47b942b122d02fe41287d3011e024c05e811f285602fa08fc8250fa6244ca1580bc81830d7448d886d0fa650ac04e8008817f480448a40bd811e024c479920111e902de109813c80a71f4486a404d85c204f2007c6cb1e9500264c087f3001e047c004804d06a2014c3338c4b27ee02dc19b9662816f01340298009023e04d413b808b01821b441829359006a02f407c822704ea58345c28bf32c1101ce23f806880a7047c026817f00a6024c04680730002383c19b8c1319ea386c4534073832201360298009023e0c1405b80bf011e024cb4d804d1c5a37647588337063a0c7c87591531d4639c474f8e5b1a4d0136029811f060a04d41b086d1011e023402681ad1ba615f419b87f4809b0304368811f060a4d6409a800904ee022c01a969b00a6)))) (q (q (ReplayFast.packedGroup 6 0x2f72165c52d0595104e005886d01f25552206d4d702790e5e2bb839706ce24742bb81dd26390e5e1fc91bf072e10321c3c00b10da1f1c0f2888d04160e1a206c72d29fe514c4d243f980321ef21c3c37705c508b6112863c80334d441c386a100321cbca7f822c873343a43b9438b89b216e20efc727096a1c9205ec931013900660f181db06ca02f41fc81df005600643af931c83bf0fe499c81d326a2077c74781db0d421b741c5869f265a194400684d5073245ac22243f9817a002c43a883b10da1f1c99c857f03b60d741d680f9144e16e205ec12101790fde4e190b325390f664e183afa1662cea1d6ca0d0a2d0e669428bf126ce21a21c7c4a922810ddeaac90b32a050dbe17e875c869f03e47ac434bac1a44ba1a4ccaf26a90c4eb8d825a85cf1bcc8d8422b8456174418290290da6016471d42a186c2522a141c0f309260a0a0e4c21b0391099682086b71319004e08f801284b33fec300423f8dba0964132422b843e36da104c58d0bfd04be34a867d0ba20c141c895bb25d5005e005886d03ca1b2442b8dc30de62fea005c00b24d6079485c8017181a04bc00b800b0242079437290b90a6614dc1048069219a26843dc89ea841304bc00b800b0242079415086a521721b248ce888d03ce49945b8820b150e2b3c5d9822a825f005c005812109c21b540f286e505421b6485c897d155a30243dc85330a6e30545cc89ef111a4934808812e802f002c09081e50dca0a8436c80170412076c72a823f170e2a7419287b917fd08fe00586d5047e13847c9844a847f0a8436c81e50dca002c00b820903b604844b2831303ce226a104c017001604840f286e50a6601a419280bda33a291a00bc1e50dca005c1928f890a1a002a00bc00b02421ef2005c1e50dca08245138209047e0794372800b06de3a6a005c23f03ca1b9436e80170412279407c90b91d3610241ff800b291215fc04e82e70a5202f460042e7813a03e45ee80bd85421aa409e830d042e19d405e88272bb24a6211fc017054225ec15086d903ca4af43724209869e005e15086d903ca42e460e81e50dca42e400b8be90a5a01a202cc2211119005e0f290b90dca0ffc1a58531002e13ac3b489f2802f079485c86e5069614c400b82e7069227cc1b3930107fe0534b4284ed00b200d411f820880b301f402c43498d02005a173c1e50dca0d2c29890b90692005c1bb868105cd0dde0ee88ac85cf02741c7820b03ca42e41a4837717f60d2c2b086e50a620ffc00b82a10d5204f44f9830d029a52243b480bd0dbe15fc2cc882705ce1514712844703f2541c87e91a0871f0dbc0f290b918310dbe00b868526490d2e0f290b917d10d260f286e52172512200bc1e50dca0a8436c90b90dba0dbc1a5836f03ca42e400b834906ee2fec2b08be886ef079437290b9257e4d6c29c434985421b640f286e521724d5c5f292bf0ac22fea00bc36f05421b640f290b9183a005c1b7834903ca1b9485c86dd071e19d45f4852d00d24c94023401786de0d240f286e521721b741bb801703ce011a1c7c2a10d4a1b243a0903706de079415086ab21722ac4a99813c86ef0794581436f854225ec1a481e50dca1b7474d8325008d0d3e4bd82a086972e349a78a8103ce1ee4a2583348693076c0f181e5144e1b9219fc305071a0904ab4422b817a08aa19acc050f722a82189c8df0f72258a17bcb310a6226ba177cb8f156d02f681b886f01790b8e19a86a50d621eaa165c53317a900260049392858b002474a42bf80121daa15ec00922090a660048766852b002439d428f80121db2145c009224d0a0e00490b484ff002439e4269a4ba2cda132c30506520da40f285d106ba0bcc13286491e8e189c1d7842e84cb0c1419692eb0b3a2234034835d05e60c141948369065a4bac2e885191f9a10bc79f8f3d2762102c20690031eb909660348259111a195a12cc61d00de181a124c12727a908ee1ee82170cee0c4c35a86b70be251f4269422789d60fdc28e420789d20fec2d1851c83ff111c26841c98cf220d20c6c7130319071e82b8b5317f62bb43958a4903922a6410981c713b6002cae0807083eb1b4463e91bf0b3643ecb5f831f05f61e720e4cbfb15da071c4ed818d17ea1cac0908bcb2a2e0fa45f741c7979a2fea0c6cbfb031a256c0e3855d123a03e20e3caed001606345e583db038e2fbc9f989db0a5e14ec40c41c78016071c320813c838f2fec576818d1796002c29383db0bc6071c9fa86b315320c8c15341c787b61ab437b8500835f3b3c5a9418d97f61cacadc905716a62fec5768e9d0c5e002c4ed8a49042e01c40908a9880172fec0058bf9031a01a20d4c3150df21f2c423808a831b063457695eb17ee56845fa8a4912b64d2c5998ac9124e0a9a0c6c18d2b422fd20c6d05717de06a45e58b530e56063457641a99d3a18bc0d440418dee01020d4caed1492085c5a985e3233a04845d882f3044a3b3c63a8504831b3ffca8b833713b5002e005806906ba0634576872f0702076c5fa89db14921ee4a899573153238045e5418d966606340068bb117de159c4ad8aed04162ed417782a6831b256c9b2400b801606a45768b3300d206341bb872d038e07245fa81af15d90726446820b0391071e5d882a70cf60fa454c418d96662bb40e382a7111a082c0c681c9a1661f3c43b82a0838f) (ReplayFast.packedGroup 6 0x17401e82b503760a1c3a2435b8da61b443828f9f09ce01a4327946106b5139e35d86fd07861c9c1da87051b4e435c2318131000a10245ef8c3f1962320c6298251227a3eca1f0c00501de03a462643b58da61b4425284c100d2193c1da43c3894e04c400283c917be333461f8cb1190603bc12881051ffa170c26a840908c601dc3a7874b0fde3ecc62990d719b20f0c1f087070e121bf43828cdf09fa068449a43c9879230d40258c28883b1aec38295df0cd50eae002824f049a30ba098c1310da61b445088131083a0ffc31784408263107420483ab000a1c1c36987090dfa1b54382813108665ce461f8cb1007e139c49a970f192e05b4060827b14c5139e20e813108665d22098c41d02621102272cfaf04490aa60b686ee82631b4436983ab0ca20894974841d000a1c1c35d87090e0a1af427283210c5a04140df81310d3e0aa4a5f85c31fde435c0c8914289cb1af42c5441d92e201a42698c3f09561072269c6d30da2190a1d5ccb5000a1b4c3688ca3186200fc2698cbf0cae194421984090c0632dc65d83ab00224a3426cc74d0fee4ee21d5c005194603bc38387090dfa1c143ed83ab19821d5c24f815b1e11134e0028ca3095b095c09e44ab8862109c666441d999610a466f43c9807e00f463c43b586b60ed44a38c36876b103c20e8c348757015c8964343998a0c7465d42f58c5228420bbc6d1178503b6247800c800b03b435f800502ee0ed41944177875603b2002c0050d7a05dc30e85210686054c36a8321029e0bd463b92972ea10bd60bb86d30da2082c32b87090642040c0a8834302a60b1c36886d50e0a0bd49808a4d009e32ea1a1c1770c5e0b1c11780ed05b61b4c36883c9029a05444f889ab027a0d0c10b820b0146228c0068a050cad0f2600281770c3a1d821a1c9f1027a436c005417781da0ed400280ed0e0e1b4c35d87090dfa1b4436a87050d7a32fc98481e524ee190c5f383ff2ade1da44f881270eae074c6a9909d087d05a636986d1044a05da0b1c6bd0b1605a4bb040ed8d7e1b4486882c9058e591a002c6d30da2194400240438da61b548f587b91331001636986d1142200141da8cbe800b12a437e8d130cb21b4436990f3000a010c35d86bf0e0a3fd411b921121c2591a002c00509525ccc076816318421aec38296410daa045c38386fd0da24aa4436881509762f8c5008d1d178201a41a18a8d17ed058e36a8be3001621b436886d5022e308438386bb0dfa1c1425d8c1d180e28041398bc106862fda076c0050da63042002c6d30da2284435d86d5022e1c14b2093c90952058c3338ce509564b6c64b860f19aa49848d4866719ca183c66a82c119ba10241e487070e0a001462980ed09a6320c2568c3f2f52448c24592ae89a71b4cac744ad83de091c8b791d6895712ac2568e9319aa183c64b8321197d058e36a81170d761c1435e91991b4e058c33544b1a2da04f2254c6bb0e0a026404d867088ff142c62a447981c2269223ac26b2c82455a234d2971f9d008e295802288ab0db48aa444b8ae21a1c0598454854315dc15040238b06008a209c67910090676091819c87f31be4045821727490f6605380ad0bd60c14817923d25c6060c44e4211a50e2bd205cc00b10d63f1c43687c703ca42cc9e39039017258bc1088586872f048408b439386ce0d1a185c2f31da108ce33e85d30dba19542fc420d8132026c8db418986164fe2097c0af0afa19fc0bf8183030e025c5f984892aae2e14a84827507263824361938a822f006436e8117125e011cae28275060a0e4400c86dd02f6223409792d12c8d05ee33e85d3060a57a4a77812d028b555c0724117822e08340da83d90032174c33f8397001621dc3f58875107621cc3d3886d104a1f1c0f280f90e2602742ff820b2966145c859830f062a111c22c852912322c2c53a86b70606048c59982df09a2152c2c2858102f605143c882e12c5650e40c4823305150f66005886d0f8e027454a840d1659083608b8019041a2d3c171800b10ee1fac43687c7013a2cb47d590b285c72a543dc8bdc841b1b7425d81170cfe002c43687d30f8e0e5c07c8019041a082c1ec82e31cca2cdc014864485c7045c33f82e307f10f6633f86dd001621b44988b37008e0b8e0f29368841b002c43687c703ca145c171800b10da1f1c85981e526d251da08bc397001621b43e380f90896045c10585170a5208341ec8413210242cc8f14413956a270c20943d98416002c43687c70d920f641c3837713f50f66a7f85d30da6082c36e8221043e0f6425d4467864a19521ecc00b10da1f1c233420d8896002c43687c7072e045c10585170a52079407c8721041a1b4c2e994ff07b20ddc110821f013a119e18782fd1c750f66105908101390836005886d0f8e079407c83d908260b8c55d411788960e5c00c800b10ee1fac07c888d08ea0834209942f0cee045c5ae896d29da119a209c6f50825045e36e800b10ea20ec436881503ca19d45db89c30cee14a4ab98bf528ce4fa46e0846d08d201a42db814d0afe56b408b8fb925321942106c4750dea2234005886d0f8e1b2442b8bb7138642cc5de888d0d92215c4e196a30246085c1064475911a2cdc59281e50e422cea225c39717aa112c37a8b2c88cf0d9c8b285a92d05112e005886d0f8e1b7425d8b2d2166082c4468ba723ca)) (q (ReplayFast.packedGroup 6 0x32fc0808cb9026232dc03c8cba826332e4034840b196904060808db481e301a465a8425197503b60768cb901e201a40988421196904c679480f1802a03c465f80fb886e005407e86bd2ec21482078c005194603b498480150e0e1bf436885cb01fa05ac16a94d3002103b600a86d30d761b440628439086a32fc17a8015018a10e465f930905aa2f4c4a940c58da61b4432b86d10da64ef203cc015086e32d4032c41f00d100f64f9812717d1005609e8079007a005436986d100ca03140768c2b075630fc32b837107fe30da076c6d30da21b5412b824b1922325c32b80ed02a61bbc62b815b192503b63018c8d2e621d343fb913107fe323a062c0c5000a1b4c01e8079002a1b446558c99190a0eac6588657194e180c00283ff195244c489987fe818b005400286d3018a08940fc90eb04f647c402b80ed195630bc6268ca718b211bc21192df02b632b2076c13d018a07e48f88057006e1b4c112827b21d601e401e80150da203b412b824b1922311c6468c57192e477c23784230ec60f8c96f8811191e056c88e861919c103b600a80c521d604f40fc91f1006e1b4c112827b00f200f43688c391856308c61a83ab23be11bc61f876307c6195c4088c370812447430c8c40818b00f409e8065818a0194614824b18dd01961288064818b00146178c73048e321203cc03d000a1b4c3688651142230fc6588c9700bb092c09e403d800a1b4c38486d10e0a00f43288a1125b630fc658805d00f2320c1528251140501e600286d30e121c140fb84e480bb1b4c13d8225000a32c4641827d194100f60628079007a0054369861d0c4630fc66e8ce500ba04f41288cbf19060ba43a9831d064233346298cc718d611bc0db82bc818b00f400a80c50c36073421f8068818b005436986bb0da2189421e865680f300f43018015000a32c46558c2f0c3a186c0788ca91966105c651831d0642329463282c3036e0b14653403d802a001438386d30e0a01e465580c50ea6329c245803d189903160028079185e31cc12a813c80f312b400a8c390e0e1b4c382813d04a630a43a9848b184630d401ec46f03ca05da00ac079002a18bc22083ff007901e6269801480ef00140998c4d188a09f4624403dae66005635e8b81036604c436986d1002a337c64084330836194200ac2990366102400a8131000a0b3407d83c900ee03b401e874d00f231cc9468c6e80f3102400282b1190a091c03c403d800a1fdc843815f007a03120afc00518e631bc638824b0f2d03166548c85194e0f0412380c4807b0944b9e803d2772323203bc1310366005414c82cd01f60f2403b80ed820a2c5203bc2d3081200143848705054a01dc3a6815f0e0e1b4c3688705038226d428580ed008d0ac612896a680ef00143848705054a10243fb82b100ee326c9dc8c9c8563102463d93b918f101de3fb8409000a01dc65493b9194d01de20486d30da2094407782b104fa01dc3aa87c305ca0e7402340fb853206cc2048015026200142198cb119060f2412880ef00ee1d3c3a5835b190600146588b1501f644ec62942cd8366102409882cd053210cc64180051962005425483a708e2325a1d3c2d323510b360d984410c062f7a14cc0150da21b4c61f865103661af42c5831f186106ce36986d10cae0a6461f403d800a32a4b9e8c8e802b00543018131076a0f0c204803d185231ec64083c918f213640afc00518e603bc946807518de056463b832118c500f61e18409076a005430180050dfa1af401e8c2f187e30cc61b8063186a0f040d9824502be30aa0d9c03d078630fc61a8015076a30dc0028c2f0812180c0d98c2b203a5cf20d9cc37186a0f040318c330812180c37e86bd02bf186c3928c41093e0fb4851851d000a30bc253815f26ba308c0e182411369057e25387070e0a06cc61381051fde170c2a884d5184a0684244403d878610241da80150c06001401e815f19523354661825101de0ad403b874d210e5cf4647861b19ae0e9c2508c9d19a60264166897682bf00f400a83b50786106c2048603000a11040af8ca704a203bc03b874d0fee421cb9e8c8d0c36214c667415f8812180c00283c107de32941f082471946321430d8cb302be0b0c00282c5036e0c8463243e1807a1024301800500f21d343fb908707da031424f8c850c3632ca03cc409000a01dc03c83e102b6068462c43ef878200f4204860304a203bc03b874d0fee0fba20dc4090c06001466f8c3b195a334401e825101de332c03b83c10e9a1fdc84383ed093e338430d8c93018b07bc06243c3876a1b4c3688cf300d24f840348427083633221dac015076a1b4c3688b74876b30fc66f83ff095601a2073c125126900560738bdf187e0054263829980d212ac66f4015878604c437e872701ce2f7c6718cc7037630fc641803d000a32c412882b501de1c1c66f829919aa12946dc84ab09ce00541adc3a719410a6620d849d0531057e1f081a1024a3162073c6fd07861c9c09880e7099e498c20495f517be139a073c6fd07861c9c09880050e121c1407382ad21ae1072073c4630dfa0f0c39381310e0e1b4c38486d10e0a0ed41ad815f19ce039c204865109cf001461f8cb11906331c6718ce501de094401e82b5094306ec250829881cf0f0c09880050da61b4426b864f01ce03ec61f8cb11906331c6718c5319ca) (q (ReplayFast.packedGroup 6 0xd7ca7e8eca88e302cc4fe43bd8d0e15d412a4227877a415c32b41f5a2063a742cd91bf21f607d418f82270a4612642bb91d288b705bc92f443d9a46150c6c0421d843a10f4034444981ca2c3cada4295852a1fe2014d0b320a2082c0144441a3b2010a21fd2e100850016002903e886b00143ca4427800a16fa17dc00505f5107e0028884883b001423b441b800a57820ebc00503ad0bb600282ec88270014538440b800a12421f7c0052b9d0fb6002960487c700145bf43e1800a406a1e5c005271d0f260029160878b00149eb43c3800a45421dac00520690ec6002894a875700146c843a7800a38ea1d2c0052d750dc600283a486b70014bb2434f800a5ec21a3c0051a5d0d0e0028d0c85eb0014b7742e9800a5bc2172c0052dcd0b4e0028fe6859b001448442c5800a565a161c0052afd0af60028b78856f00148ac42b1800a54ea153c0051fc10a66002921884fb00141d84255800a409210dc0050795080600291cc839b001480841c9800a1c420e3c0050d8d06ce3659054835f40bc819419d800a1b04901418d8d0240a42f5827108c225bca1841778a520eb20b2d02f1d15052e00296230d8d04c60fc877281f715bc021c04320ae03ea021cb5300862bb2038c3610d0209c42f583d917da0aaa021c04301f60cdc9f98071031a2fec3788bef0262562c317813d1ffe141437f87010e062ec428680f903922a6405983471666052c2f5838d091d04c607d804327e62fbc19b807100d214345e583db0a4e3dba021c07113b6059402181310de21b3c2098679033a05dc2bd821b21b24c843f34177808605940bb86cf13b604c437884130cf2086c8d2819d1f5a28620cec5b30de203e4a638a3882ef010c0388bf7108a04f20b2c07117de03ec021827b073a5afc31781af10aa058e3f283a281db13cc093834e808705940388bef027a276c0b28a99024204c41ce954902c61bc410b8bcb234a14ac4018043166619d415380ed00d105ae1ec855282d314d4034416595325b4c07d41638bc601c20afd633027904ce1b684508263071c07d407197ea03ec0388a99038e1c4c1ce8119004e097c59995dd248501c60988bfb04f60e7407d8bf5026618bc326864700d206bc09e821300e2443c4ed8b33066e0c1433e85d3046e4182099c16717e904c607d8713038d04be10982e10d9e49fc7f440fb825e2fd407d8bf9001621b43e38027111a082c57690b3166503ee09880fb16a504c65fc80fb035e5014005412f825e04f410b8aec825f2bb409780fb0bc6011c5fc800b10da1f1c85980fb06ce4bcc3408bf7166617641ec92c908ea4342097c0fb0bc6011c1b38bf90db242c409e8aed054e121405993cb16660f1496440fb81f62fe400c8bfb15da0d742588b3281f703ec1ae8b3281f703ec5764125a0da04062e9867d0ee64acc224961e81f72fe40f28bf517f200645fd95dd1d59003e33b86f122be17a400740f58ba619f48c9877308b6007c100888c81db03b426480f186c20c1481783532d3609d40bf80e481db1304a4640e7833a2c82062c3db00d1020e2f187bc80f33f2c3c74077a9fe460c2e984e10af2235c711404f826a20da021c2170be500561c883052b8a2234b4d812f21d1001603c8077002a1c1c36987090dfa1b4438286bd000a4274021858b0105010e00a800500f21af4a784005802a059400a86bb008601e402784370da21b4c002870508721944316806f0e0e1c248a9848b055a011c523832102d1020e50880e6809f1b5404180770da61b440628a11197e0cec0f1804e818b010cb7a80788107059400a40798da61b444b88643018a005403c808300ee1c1c38486fd0e0a039a03cc06900ee1b4c36889710c86333420f8cdc80ef1b4c36880770cae01dc03c8043002a1b4c35d86d1086e19443168321197501e636986d100f23ae44b880798812010c6708005195a0adc63480150da61aec3688077086e10e46688ccb19b603cc32886030c5a0b140db834280ef1b4466f86d31422010c0028cad19be005435d862700de3204129813c80870054382870900f2010c369822500a247c435e80050f1a42ac28f801500f21c1438480430da6089402891f1000a1e3485580f525d201bc35f896f0661010e03b8125008601e400a80050da61c2436887051902142c89482ac80ef01dc0218079002a1af40768437211e005400286d30e121b443829153213a0ab423f40ed802a427438280050e1203b415680430da61b4423f40ed81da454c00a40ed808601e400a80050e0e1b4c38486fd0da21c140b78c5518b224d41298a570bce3172021c079002a05c407e80050e0e1b4c38486d10e0a010c03b81e50e3e454c19d8a47091610e466f407780f2230400a404380ee01e400a817100864efc07693ae808701dc03c8015224a05c400287090e0a1af40218bd30a3a0ab415284b305a226d2076c0150d7a41d49df40778d1215fc03b81e5112101de00287090e0a01e400a912501fa070c74782a502e21b5407680f1225201da078c117134214c454b40ed81da005484e8c5e81db01e400a912501fa070c747857f02e203b4344812527c503b600287090e0a0a9436a8117024a32b46408c9f04fa268454b812714dd01e6076807901e203ec00a807f197e1b4c3688163142103ee65d86d10daa013a078c0fb002901e6076801501e2) (ReplayFast.packedGroup 6 0x4a436482070dbe215c2b48adb2166085c51b420780e207940d3800b10ee1fac09496351695069e2b4868e80e304a45d38129034e0c14041902929b6045c005886b1f8e21b4412884303ca1a041ae923d02d601c41bf81750216082ca6f8043088e50d42f641a78252536c08b800b10da1b24832885715ca0c3450a81e5001621b4041811720ca47945ea83ed169e04a4a6d8ae5061a482c521413b860a549c93c94fd29462dcc39b4129813a002c436813b04164f54091812901060d7c13894fd128502c60d39335016208a2094c1e50276082c04e812900d2002c43693c307b61f1c859808302422cb209dc13b1e1e020a100c121010506ee18186b882770d7404183bd025201a404e800b10da1f4c3e381e50d0e178c36e86570afa00a4a14827d166e14cc7c141298252467408b80830dba076c2be83670d0e0f8a094c09d001621b4041813b060a04a409193d504165272094c30506ce46742be931d0166002c43b87eb10da209434381ad24a205d40bf80430252040c10081bb07ca07ac90084c32c0104a60bf8129265904ee041919d013a002c43687d30f8e00a41b3857d263a02cc43b87eb0d0e26bc09d93d50246049c0d681bd03764cb41358a0483770b6c10083a3169d04ee005886d0106467404e87d30f8e00a40dd86d7135e0d9c2be931d0416085c09d8a170dc6010c1fa844b04de13c401a41bb813a002c43687d30f8e020c01489af233a045c1b3857d263a205459882f7024e4bfc02183f50896116456581a784de185a0c9c3650afa0f22041c7b90106002c43687c721260d7453a90b3013905de2aa804282cb007400f82790ee505067e38472827f1b2442b8dc3157d04c62bd919d17922e5c01985e10261047609080b9822e010c005886f0d9250dc00b8b2b15a21584a898a2c805b076c0ee850d022e03e40ec81d10d92002c0a6887710de1fac0bb802d02820b2c2948069169e0474832874107420e8c33a8369230a0b6c3dc80b902ca13a46aa813f01c656acb25918082cb0534862851f18ce15c40b28d1e81732d3c0f2811714ce2a5c05c82ee82cb09ac21a413f83a20774286814d005a05040dd81db0a522d3c08b800b10ee1fac0ec8177023a0e8c16d83a1230a0da483286c901f221bc3a08675218a355496d9345093208f47d7411d8a1a2d3c1658069029a045c07c811d0f7205940dd813e82cb0c1400588770fd621b4412814d022e319cad5820709b615fc021854720ba05d40d38a96823b0c142868b4f059601a4005886d104a05340f2811701f22f84864848f06d206ecb96858b23b20d542bf84db129e010a016c00b10da205428681dd17aa05940c9811d0506010c1fd80690a5a00b20c9c28b03ba14345ea8af502ee002c43687d30f8e076c0c9428b82ca077457a800b10da053428680f9080a0a0c59b89310cea592cb96428382ca07742868bd502ee053408b80f903b6047402184dd175a0a0a016d5b700590a0e182800b10ee1fac43688250a8e41740ba8b5b066a069e909935e82cb0534286811703b607740e881a703760594010833f16f906ee08b82cb00d2162c1ff8dc8834f07742868bd515ea05dc005886d0fa61f1c0ed811703b204fc0c9cb370a2e191437a82ff02ca123c27e84f70932085c5008867005228ca0b2c1dd15ea2cdc2868bd5001621b43e987c703ca076c08b802d0f72371422680291692482c5dd413f80420592016c1dd028207440ec850d03b605dc09f800b10ee1fac0a6811709222d54602830507420da48fe8e8b06a60cc4021802d146215fcb96414183ba14340ed8177027e002c43b87eb10ea20ec43688150fa61f1c43781e5022e03e436485bd0716124c0c981a715fe25cc5af944107460e8409180f3056a06ec147828b10661f742c7837905ce4fa4859846d04160a245df81411551069e0ee850d001621d441d80f903ca0e2c2bf814d034d064e0058875107614340ee80f903ca0e2c2bf814d0326069e92d919b0085064e0ed850d03ba03e408b81e5001621b41c587b910ea20ec2de849310ee1fac40a87c7032629bc4738a8307460b7c1d082b503760a2c3ee882d06f2163c85995e31261064e28681dd01f207941c5857f029a466c28681dd01f2045c005886d0086005c22786de827f002c43a883b03ca03e45a78bd5071615fc171819303ca0e2c0058875107616f443b87eb10da045c1d083a3056a06ec09f8ae912a20a0c3ef83790dea269c8f28baa827f002c43b87eb07460b6c1d0836910ea20ec2de84b710da1bc4a1e8dbd24b6479433a80432706476409f8b1c83272d3c08b8be12192496cbb3921d008505de005886f03b60774286811701f21b24386870f06c20d9c0d3819302ee1ee452287410932122c226caa1089a29ea245c00b10ea20ec0f2848a89331ee4005886d0f8e079408b86dd150229e490583ad0a520bba0bbc00b10ee1fac43687c710de045c07c86c915aa1d0424c8177001621d441d81e50922122e2de838b096e15fc90d80430b06122c5474499969e46141d0449196aa1134602448f8dba2f6c36c8b4d03ca045c90b83691d1646142948c0524162cda242d11b0071039e5da820b01cd050e182837f247a0f640218175259241643f287e3104a3f1ca4f885c8217060c13884c5028619bc08585d91fe911fe26e85650e85014e029964888ef))))) (q (q (q (ReplayFast.packedGroup 6 0x1cdc013836103120e9408e867d0ba6557483687651b2904760288222820f0374446802729fe440488585d30cfa5904072810721864464103800d0316369a06ec0dd0d0219fc0b240dd801a03741b09745060a0d741bf827107b248f4a7e92c90306047a066c361001a03341ae9745023a1a041bf827102d60f64a7e941b2592047e9e48ff51a26470c1a68bf3295d047606680dd86ba1ef2066c00d046502e69818b2c812331447fd8090815b160c1004083801621b43e3813d00e21b740238aa506ba535c59d407781be48a4aa1402d95560b845b040198d02176413596410d320b62006c019268e01dc041816500ee00640168305233e020c18482fd001621b43e385d9017204744e1830f0622082c091800d0aee0d9c05e8fcf04d602b45b68479233e067c34085d9134a422c9da40b980ee0064016919f0d020c2418382fd0d8a002c43687c70ad6095414684270b2e126c1b3830f04160372041c02d0d8a079403b85d900e2020c59a8c18810700b400c8083077a0c142ba83090d8a01dc05983671e1e0bb47e7408380ee006433f823e803300b4183830505fa002c4358fc710da20943e380770bb204f436e80830cfe03341d693a7008e116400c8043017223c4139809d05c615e4a4740cd810600b403b8397019a048403886dd18061b7432b82d30afa1cdc0ed867f03ca04f41d98f831b420c6413e811e819b176410686c50dba0f4c2098b3d07fe143c169876f0e6e0eeca1440b980e22aa4a998afe810701dc0b2802d060a002c43687c700ee01c4041800d04160ebc1464083805a0c1403b8071001621b404180b915aa0d9c34082fd0fa61f1c2ec86dd0d922cec39b88572e460f2c4e180432166082c05e825f068a461426e822a817300b41828083001621b403b8071233e0c1c3628117167615ec3e386c90dea215c4e19485258a4142041c02d06120c1c362807700e21b742ae80f913b2020c0d786812e461cdca428f54805b00b405c824106ce000c33f85d9041a0b0c021933f022e0b340e384db001621b440a87c700ee01c40dc8145019a11842be80b31f9e048c322929b1bd62f820a2c02d01720904001867f0bb208340a242418bb2083406780df04d64a3a0dcc02d0006176410689a4817300b400185d9041a01dc99f82c3038e136c05c81b90cfe01dc11fc6dd076a011a0dcc00b10da1f1c0388bd5075a2bd4506836101e20c54093857d019e048c4ff89dc817319fc2ec8043022e002c03b8071037100b60d7802d0bb20b0c99f81c70bb21a0403b804309b602e4115c117001601c45db81b99bd63062016c5d905860b1499f82cd038e01dc0d78681233e0d9c50392b90efe09ac1d3857707da067c056802d05f211a415641af80ee059636e8a47008d01de2ec86dd29fe19f48c1932500ee4d1c0d7888d03720b140e382c313ea49243b991b521d20a3c0288165047e0d7419d94892c96450410e41b985fa002c43687c7111a082c3ad41af80ee002c43687c70456007402c888d00aa082c0dc836302ce19f4a7f85d9038e09040d7428f8bb21a64ae54241899617640a8851916e64a3c845827507a106be26580030cfa53fc99281af0662090430e83bf16e506bea7f81af2a3e25bc17d422b80ee22340ced18329fe17640ce830716da1dd45d7419d8cfa53fc992857502ce4cbc2ec81c7078a07e487e951f0c3208745b981510396569203bc1670bb201dc446819d044208aca7d82c3022e03e4182828b801621b43e3888d04160ddc0f28387027d08ae03b888d033a014433e9325236a0a3a0cec077111a19f42ec819d056a0a2c1cc419d911a082c33e94ff264a01a40058875107621b441287c7230617641158121043e27d428b82cb033a100c982847b0a3a111c021857f09a21f045d34077836a0b7c03b8117000619f499285d905ce08fca22945905de4184b0d814d0d8a49f41728f2b0c32547a177c069059619f410492ba85cf0b7c33e932500d201dc16581170bb204f436e82e7067608241ae944528b20bbc0e382f71cfe0edc7f142f78bb2071c33e94592c3e087430c85192522220419842ef8cfa51142ec86c506365a141d590c5111a186494880df25650b9e005886d0f8e1b7417382fd111a082c3ae42e7866619f4a7f85d905de51641739569019e037c167928e85df0ccc36e801485cf01dc446820b0bb20b0c02181c709b60bcc16f81170cfa4c94034800b10da1f1ca2c92b30a2e55a4a8f8deb2c4e1864217912b1b110b7e33e9325000651c215ad06d111901de33e845700ed0aae6f8824b1c090a3e267821c806326bc85989aa803700bc00d80311b590a2e2fa92f720da0af2141cf2f20da348213cd0b910da1f4c3e38ead0052591211ecd4f0085081e2b88187025108064318042834f4b24a6685ea82530d84348917a802b0054aad40bd8d020a9418082aa81071de400640718402079403881a7017a01c40948207164a020c340800b10da209418285eb04e248f41b4817510e21a24337844724020dfc0214207822e020c3408207017a01c4005886d104a04a45938305247a05d41bf810b2b2a010a103c071025202f41ae81e5164a0d7404186810e422cdc2bb8254817b020c3408207047a0cf4005886d0f8e04a42f180bd2c8a0fda05ec00b017a21b211ec55d04aa03e2103c6f500e2002c43687c7022e) (ReplayFast.packedGroup 6 0x67c44188290a9605ec1d38e8b064a029411f89b9099e06bc08e8e2108d601c42e484ba82f70d841e1839100be52041be80a91fca12ec005810b06c254a40c386f3289a03e40cf8865108e0e44745823f023a05ec1ee807082f7081c00585cf27d6172451240a986c25d1418295e92a12571433380a90911017e1b0810b2a52061cae2827502ea15fc1d5817b0326017a1d5c19f00bd0df608583612a52061c0ba87010afa15eca53819f0afe017e02f807086f70bec44f410b925e042c1f685eb071a025486892c886e31374038428b8586010a085c10b059a061c1b082711cc2109c1ab809b05c60df439b410b81ba1bc4013800b0d960d84085828b04e248f41ab86c306d2484407a81950d1214fa085c0f5004e002c1b8810b01ba1bc42af86cb2a35042e0ba80dd2462111c340835d02150dc604b811f074a1cdc1bd8470851709c434080b30afa0e94996873706e20a2a1ccc58301e90e5e14b813c85db061c16682ec87271c4c04e8233071704b43d884ba870f0d7404e40e181c2034406b9560870b0b941b743838ad202340f4850885070a0c4dd437f9b4a365c69542879c223d041438ee68597002c10b84ba802f005c165851086f30cec09e4377894625fa1b7c2c302ed0dae161812900850d9620484bc80eb102403a4145881205121b1c40907d50d3620483f080d31044034434b882e01a21a2c42300d10cfe2158068867718ec03443358c8201a2199c42100d10ca62078068861b10a40344307884a01a2180c43100d10bee293806885ef15042d842ef8a8241a2021c55700850bb62ac804285cf156c02142e588b2010a171c45d008506060c0804285bf117c02142d98b26010a16bc5910085061e0c38042859b15c402142cb8ada010a161c4e900850af62be83928437086c20f42b5acb60d2a04cc099089105ae814816a812b02541ec42ab83ea1812147c1f515f90a362b0904e83af0c240eb428bae0627f2141c5e312b909f636d8206815b15fc056427990f2010a139cef11e4609147a7426398a2187a11ac2350021095621d841500d104a62d28042824b12e4034411d82520494401811c84831f1c3e980288017002c60b423f801627c2119c00b06d508ae00586ea840f002c60d41e5801657ba0dcc00b294106be00593a8833f002ca5b419580163e9a0c9c00b136d062e0058a4082cb002c4c14145801614f209fc00b161904c60058b58825b002c5b1412980162ea2092c00b15b1047e0058bc2823b002c5dc411780162b12083c00b14c104060058ab281eb002c60540f180162d9a06ec00b183d03360058b448163002c5f5409d80162d02047c00b165d020e0058b0880ef002c511407180162f9a02cc12725c901260058aae803f0d44a4b401789c6010a00ac305038d00362ba83c8801702740058121003d002e005800d00b20054024888d04163ab4596400d80b2003431c400b809222341058017002a2d0c85987cf10ee002a02dc8e107d22f5202cc00b10da1f1c0f284f30092007c0da888d04160d9c3408017002a1b7402c85772b1201dc04e957307c600c202cc6dd09760124005886d0f8e0054446820b002e42cc5a1800b10da007c02487c7002a2234105851703ca087c2e9805929fe1a041398043118615fc44886892c620af2024c049003e005c00a800d00e21b745088c19167609e425d404980e2005400b800d0dba284460c8b3b24162d72003c3670afa02cc7878007283608a402b80b11f9d001e34085e1259a09bc23a8006803f016c0248017002a0034a7f867d0ba6223411b961f003e15f47cf89e308a63cbc04183650326076c94b8fcf015e02a45b6838507720ca2041c00d111a3cbc00b8015003e278cb0f84530afa174c33e86dd010600742fc805700aa558ca23865509923f3c21980df098e16c4a44927281070054006888d002e007c7cf867d0ba608dca7f86dd16da43a4a8f93fd05ae591a00fc015002e22340928015002e2234b0f85d3003e53fc22f82bc80ef005c00a9473013a3ab49b8401f801a223410580170cfa174c11b8049001621b43e381e5002a007400f944702020ddc03b958907060fbc07c83b906520bf4187813e80ef005c4468015003e0404024828b01f22b7433e86dd002e00344468015003e04042e9801d288e01dc2b8820b046e002c43687c707c60cec1b783288093005c00a8049003e016c4469389233a0402024c04900b7020c04e4049a9fe0a0c4464015802a005ea988116802b033406e888d002a19f42bb80270ba653fc103906d025205fc00b80f504ea43a44a9805103c21d643b28d5e802f174c33e94ff025a098c078401581ba223436e94ff0cfa005c0218015026201241d2873703b6289a024c017019a037444686dd004e174c33e800d01ea09d483690e902ce01443b2923b1b4e57d4259808e802f03744468027040d0056005886d102a012497f85410dba0374013867d06c20d7439b8015039201ec2ae9505002d012608f800d01ba009c005886d102a041c33e80cd111a174caae8409027a01c408e93e9088e01248c9923b0c7e369c87590e92bea1234028936b00b611ac23282aa823f047c37980dd004e2234094855d0afa15eca8285ac823f1b7406e867d06c206540e4835d0e6d04762a086dd01ba041c066888d001a04f40f292a910da209490081752972)) (q (ReplayFast.packedGroup 6 0x37408583928073017c33a84bb0326011c080812d000a027412087e503b200e2080c67500be12ec0c9817d008d00e601c89370745008e0ed805f032615f41d880dd077a03d403886f9047e008c172957c80ef073c17b405f8976017c1c08077036a19d4002807100920374ac480f50202041ca3284472c3e2232083c827206e1032080c5d305ca08048c993a7023a466202fc077025a017c25d8101020e037202fc4bb025a01dc17f81b5020201c402480dd04f202dc18787c7206e1f9416e805f05025d1a02fc07705fe04040da80490cea037405b830f0f9a20ec3e287bf104609e41b880f523160da4192805f02ce3cdc2bf8fe50ca901de33a8076820306d41b6804902520a24142810121a904a69218281221d04862e982df0b5e48ec33884030802339a08ec20501c1041e0ee804680bf017c07a4047808e05949b24047847e01c40238127002e027482887cd103609e4abb80f480f71d0481b840d0091005e08e81070dea02ec25d807b002e01c4401823f02520b0c91a401780f604742d984bb020e08ac05d86f505fe4104091801680f704742d984bb020e08ac05d86f505fe4c9c08f953100e201ec090853b0015048608e85b3064904760b280f5023a008448e411dae9a03d208bd53101f1041e023809c81e3049c11f40bb832a067c05d8027013902ee08f84bb05fe067c0ca85d301e202ec21f8165022e0c443e6881b020e08fca988071064a0e0a08bc19f032a174c07880bb09760594a988071024e041c11f40bb85c602ea083c1d903a22df4a87933282031f448c540f1833e12ec33a953100e2041c3e6881b06ce0f0c07a9577047e076c08387cd103654c403884bb0cea067c1b383c301ea55dc11f81950216027417f903705ba05d408f85d30042045c0918101035a07640e890eb01e1045e03884dd0df2141c19281e8820f12ec023809d05fe0654aee830e820306540cf81650cea040424280208203174c33a84271282074401c80f1aa1e19b2072cfaf03ee4d82070c2c325d5035ea2883a6819b0b0c16b80c9830e010a058cebf1f7e150c7db40a59a0e399c1808e6a81373b6c2168d30811f070c17b40839b26150c6cd4077800a027201cc25f06ce0f0c07a827b01a6027425d82ff02ca09ac137812100723dac038802100ee06541c5838506d24bec394813b047d01de0108f6b00ee0dac161818102ee0b8c072407780420bfc97d823f00ee05d4aee945480ef3dac2e98367014a2df407085df029200d2023c0470cfa0012010c70b059a15f42bb802100ee065409680832a3e464ca8a869b12fe119ca3d4083804215f403b819f04d6097c3858005013a05940ca84bb0af615dc380808306d2077c038809b01e9020e8c587d5206e066a03bc021025619dc00585d301ae1c2c002857b0afa0b3425d819f01ba01c4096809d02320db417f825f2316434c3eb8689105207fc3354021825615dc16686f30aba15eca26887d01ae1c2c0028139011e137401080f100ee045c09f813105fe2ed423f80c90d72082c16582fb0db60472010c2cd0af6513406b81390e160014010809d06da0372010c55d0de61bec3f5870f0e1600841cf80cd0106041c17084510201023e2bd944d01ae1c2c00282cd011e2d3c058836d004104e62bb857b059a04e42ae944d01ae03d4379904a827304ac16686f30aba15eca26887d1046035c03884d108ca12ec09c85c9047d04e616686f30aba15eca26887d1046035c095807109a2111c232870b253204e40b2869d02771a6c5be41398aba1c2c335923b0b9a2744005412b8afa047a08ed223040d00862ae871b04fa1bcc2ae887d1f8e1c6c354802081af15dc16680d70732037206bc57f0e0215ecb3a87230aee059425d8071025a03d434d809baa2e2df411f407b83d20dea010c55d0e1604ac38e86892e49007e28a821c800b0d84182801f000a1ebc02380d3004206e42e981890afa02941d3402180f601c436680210ac21bcc1828361003e0d541b4810b297204b40c58fe8803f026c18282c5003d026e2e98046803f0d7409680050f5e011c00f835d06c2240c39b807b00e2034c25d809b06a20e3409d95db2ac60d0c0ce85dc803f05d4010807b00e21b343798005008e034c1ae80d70272111c8c9801f023a026c25d411d86ba04b203dc4bb00f602dc069407b81a601ec8ce81b880f74674023810b00f60014a5c80210ba6060c3d7857b09c2235c9ed811c80f700848ce807b0ac6047a03dc07b000a1cdc01086f3248e048c7ac84ba81931bcc44188290191011e1ae8046827315847ee411d806a09dc7648671095e25fa06bc10b033d034e08580488193173435389ac81370c141b08355030605fc1a98021073a1584379809b015304bc09e409b800a1ebc33d827504ee047c153873716e61f22010c187000a0b34054809b0192034c06a80d700420bb41da8d1e81530d8416681c90152047409c86c506aa0d6416789a482730b342e28042823b0b3416c828a81530d8416681c9000a047405482e305da0b9c25a94d4823b0d8413a835906ae1b0c57840a98e6e074c69f40a58d2217fa02fc2fb00e1011e0858046800b0d84ae2974500be09dca948183060a001409c924c80bf0d841e1810b2e8a0df4a9481870de6571413b8175060a57a41c8944d01f2017c7f294810cca542415884db0152) (q (ReplayFast.packedGroup 6 0x3cc47338d991d2e214489f40978106476a029caf5000a00d439880530e924eac09e8afb000a2c0442296d314d5014e572800500360cdc0294081ad7e0012029c9ab011a569c1cb8d98806b020c561401b800a047409080351dce01fc326801b135604f410b811880370014090807f0c9a00d47739103027a006c02982171831014e002910300362c1a025c217160d006e0028083027a0484881807f0c9600d47738053042e012c00d8f7f1fea1a047a0824501020042025c0050106048403f864d006a3b9c17989f914d23d0200dc12100fe00d4773813d00a61a2410c820f042a006c04b8681259a027c00880610096182479c866d00fa10dc0f9889d1eda3dc43d68109078209fa04fc005024201fc325803506ce4ab2029c005010604f4090807f0c9a192c01a8ee7013e36bc57d8b5d154a4b340298f4127e20914010801106da58e47b34053800a020c090807f0c9a00d47738daf154a1a045ae8afb0c96006c0ba82db1fb6014c0088021009611da04fc005010604f4090910300fe193432580351dce3fd47a082452c42004434080818fe2080c11b407f8dda001201ac005024236ec0029103000a006c04b8121006a3df4326941b044a09ec03f8f7b01023dc43ac85230a3a127411481c5058607b40fc81f705de3ce4008833d02020ae486f87ad21460d8c1a683c70c1e3ddc2668f7e81030014a988121006a3df4326801b086e3db46b680810452073428c818f1ef20474728817309fa2752040c03f02423de408e805500ae384472880e909fa01d4950814480ff00140908fff0e021bfc7bc8c7d2a62193400d811d27ee3ddc03f851b083614547b6848104520bd402a83cd1ca238348e2407f844a09ec00d81211ee21d6424b83c704520d8c0f681f903ee07343fc8f390022153c84a82b92ac900d656080048037001437680050106048432680351dce006c17989f91e82424caf3401b800a00d40908dbb00363ce496d8011027a012e0418ee7048a18247f88f408037020c13d80351dce048400d8eb303e204f404f801100c209143048f4100fe10dca0180811eda3dc4164804b07823d9c13f87ad04c1027e0028035024236ec3408367006f020caa34035800a048432692e928362fc401b803503ee07ec830801a8103043c0868e870102394201bc12100363de4759807d00aa015c6b68f6d1c223944074873e80370014090811d135604f400d811f04f60d7c085864d0232085c773902d0452014401b80551ada3844074809f21ca01d208cc11d13cd042e08c810b247a006a085cf7d023a04f4361810b2daa0baa08cc0051b76048200dc129027a046408d8f4100360014090864b03ce3df4a0d82531dcd046e041830921e6438419581d72c06046c16385d905d104a6881800482330014041811d027a048408580bb06ce54c47ff86ed0e02192c08c965b1a1e59446b6898b1e820944aa092971dcd04860028083024254dc7ff86ff0e0604a46288091201a001404181212a6e04a47ff86ff0e0602447738c5118fa3de41798a0d050e0bec096d531152902460488224825304a47bc41219ef204a409680050242498488186ed20461ddc7ca923a825b00144468776825712cc35141219ee204847bc41299ada0aec7b6412181563db208fc10b023b047c08e83971ad9047e0418005023a35b40a9811f037e54c463e86ed029e5834b2d8d0f1ef2192c4da8f4102b6384472895af252e090c11a8ee6823f1e4c08ec1530176046604180052b4e42748a9965b182643b4afb81c12002192c4c5410b81060f9c952410786763072080c033163609b49ba40f5810610bc185409b810608940bc842f05e6026c041822502f210bc1798edc81e302346be40e7817e0bc206ec3670019034e5da8b2c819303142ca40bb98fa001205bc57f0b060b3406440938652024c73540b1aa6256ba054c379160102760c28af48107415c002407b866a279a038c125153d017ea9f84ce80b3016402f807100f60c340418d2880f73e6c2a18eb680e308e4199843c80bf017c11c83331b0d017e6cd830d1f4101661bf8901068a02c2024c1872d35011e0b48be3007204d411c86308073049c09a8a3a8053356415d8f3c804304f410b8b3a802f1b2c37d887d20e61f640a0400b9ade3dbc0348f72800b54c400b8005013a1bd401c80f9002e01c436680210df61f3c3ec800b005212ea005c039008e002c04e80f9004212ec0f28bb4808f008403886cd002e027401c80f9036a1bd403d84ba8073078c01c4017827a005c01c827b00e2047c2b480210976034c04e8059008d005e25d8071023e15a43668021002e037437886fb0f9e00e402494d7070d00e60108071025a00e406e8017004612ec002809d01ce017a002c67f0009017e01c80dd097601c40118021176a12ec05b8048807312ec09687130de201c4366802100720274119805f023e15a422a405f813a1ec40af804880731bc4069800506c20c1433f811f0ad202a2011c0f90ac210fa010c023033e008c0ca8165004202ec33a8039043e08848c18121006900e6011888d0329008625d8023004200e404e819500e20bfcac480f525f6011e0ed823e8073008c01381948043042c04e80710046008407a84bb004602ec11981950232097c13381dd01e100862d9836701761cdc010840a8047008c02f81930072) (ReplayFast.packedGroup 6 0x15616380550485001604c8004800f020c00341f583ea001205ec083017900b6041802c84b3020c15a425385420012020c04100090946ac58004849f020c64a424d81064bb2123c0832cb50906a138004847f020c155800484731d240024235810610ba119c487000908ae04183e684430d04002421f800a020c14742198106588210ac0832ca1083e041959c840f020cafc42058106343a100c083079d07fe041829e83f7020c68941f7864600120f9c08321a107c6041945683d7020c88341e78106394a0f2c08321e5078ea9b800483c3020cafb41df810644520edc08325dd075e0418d4883a7020c78741d18106501a0e7c0832b05071696180048373020c87041b18106500a0d7c0832a9106ae04196cc833f020c7fa419dada600120cdc08321d90656b8480048327020cb5c418d8106589a0c5d60f00090626ad08004830b548c0024183810648a20c0d46d000905fe863800482fb5264002417b9d3a00120bbc81d000905ce625800482db0cdc00241658dce00120b1c72b0009057e398800482bb020c5a7414f81062d2a0a4c083073505160418b5c8283020c0f5413f810626c209dc083136504e60418b608263191c00241218c96001208fc08305e50476326800482333ffc00240ff8106265a077c08316ad02c60418b648147020c5854087800a0294b878d3b1ac2094c6ce864b02325c3c96d82a30356459203acd9d1a9609346b0403f807e01b4222403f800a00fc025801b0c9a192c03a8337010e5c3c96d831906420c740588edb1e6a3d3407780a326ea0a8c4d78197124102c616380b1048503be7ae81591d05021e00280830036193478582f3010e0bd41b381a109fe3fe2043c06d043a14648d58d5480eb00fc025813d010e091c00280830c9a006c19b89ab2a621bbc03a8d0f1db5021e09e8247007e4f543f2808701de532400280830c962d84326862f24e219dca0393cb169503be01f813d048e03a69ea8162810f020c002864d07462d7203ac00500360cdc0368731275615dc37785cb1df6056473b851b0439014e3748004807f0174a988053010e04f400280ef0036095c1288efd1d8e3bcc3259639007e3bec77683211cee05640db937b00e9021e025801b00ab05b4ad740538096006c05282a88097001404380530c9a192c08e804b01d2392c07f811f1a0e08a402a8367027a092c71f92db22ad047e00280ff0096021c029864d262d03fe025801b01fe449468340ff809607dc71f80e900ba392a074c0050096006c0748d07066e40aa074c083000a012c08e829d00020a6c043829f274603a407f807502a6583c68740ff800a021c029804b0c964b6471f811d0526391413d874d0f5207ca025c083000a014c08e88b11c6e006c373811f1c96344c09e86591c9603fc0258083000a021c029864b1fea39b407f811d0c9a30543408fdb1c7e091c3078d07086e397a07fc0050106021c0298d1321e6047413d864b0e263fd473686811fb638fc1238d07086e03fc72f8b130c1e0d24722411f827a001416d8e37023a021c029864b003609441228d071c7e4b6c151833722a504760418005010e014c32682f31c96588411290931c6d04660419621042e29a44fc405382120014735813d0232392c0298e692d7e020c57740538afe39ac043813d0232392c029811d0b66020c08c8e4b0036343c8688171058e341c1278e3e823b020c08e86350102301c1ff844328ea5b34314411d800a5afc6004119849a095c1298e3f1a0e01bc71b4087800a006c7338e590576341c08c8337010d046608e8e4b023239ac7338e590576341c0558e5f250238fc0288e37048a04f208ec0831cb2399c15d8d0718a203fc7fd82f305f20d9c27f41199cb20c1c73340a5a5f20012029c00525f2020c05282590d0a0bca021c04317aa014c08e800500862f5402981190aee19d415087310cf2109c0418b4f2996469453941198232010c5ea8053023b0014041801b066e2f7409e89d527560a5c08d910705e62a546b082130b1a3b6a08dd42300090466041800500862f5400d8053027a02dc19b89d50e622d3c2bb8119052e0dd42138a948233020c0028577169e1cc4af585cb17c607845648845165a063454a40b794fa001203bc201174d010e0418b4f00a601dc1b48043074101de0298083169e010cb1a83a3027a020c88385eb1659010e04185b301f22d3c3f4883b201216ec16182cd0afe02dc0218175189e2cb2029cae5000a006c19b89ab00ee014c2958f8f0106014c03b85b301f22b0c002801b066e26ac295836d0b7a20dc4128abd02170c14b4d81751fee061a03bc01b063e001404180530b661c4c00d810b066e01dc0c3965080ef001404180530b6601e400d83371356583403b410b810601e402985b30e2604244d5810d00ee0b34161804317160d84b2840778b661c4c2c1807702150436041960c8217020c7348e9902aa3ec46cd4109800a0cdc00d4079800a006c084801b0216014c087831f02463a5c572828d031e01e475e410b80a6042c086810f8a562b92086c0830246014c2d980f9021a160c14685b7169e282c41f87eb2c6a436455b8a67031e4d7a03cc1b1021e01e425f410d8216063c09180530b6603e47c78ebd0b7a20e43c3815d021e12fc3c7877d26a5042e002801b02130cdc4d541018f1616f204fcf8f1eba)))) (q (q (ReplayFast.packedGroup 6 0x4b240a4961a805f046437f807f0e0202ecb678033044a01440178222806754c405d81190dfe01fc38096cf0036017c62883fd04222234019405f824a01c406c80ef027a0b8479e4033827a481439a80651dc500a609480bb00be0812008c129002200a408881e503f6047c019811906ce1bfc03380bb2a62303402f89f30a562fa2033d1112719017eb0d9655037100ce008802903ca07ec1268033003601ac0948111033e01fc2198067183900ce25b812900522c1c0888c1d197a004408f813d2a62046403f81c517d218bc60c9015042e2f14774829d07f900a609480332a622fa402f81e30052306202fc1290176303400881df0036584408c87010dfe00cc0cf8099183a03840d58066802304a4008807f024204640af953103c630640738be9005303147b740118252307403f8029023a03d402f801101c6037c067807502321bfc381871f00fa021c9b08b0f2c35021e06a8bf1256901d603a8029023a03d409e805f0022030c168808701764cb40894087896e087203ac029023a04f402f801101aa10dc7e08bf10176091c8308327032900a602f801101c6033c09e8029020601d400d80bb09ad017e00882d525b6046402f87030dfe047407280f480bf547c329401182520044121820302321bfc11b401180fe004401480bb2a6203e4094811d01ea18bc09e8b071832085c05a8fd10dbd00a609e8029240a00ce09495310176039a014cc510252400c00d80bb02320ff40834011827a35cc7e0963b002204a4afa812b0036021c3ac811d045203d40fc81fd0d024f22008c13d2c7635cc0618011005210cc00d8129017630342da80331e8900460948011027a092c05d81190dfe1c04063801b0866017a063cc0d0b6a35c4019c51b0065030e00880c3018d044e094813d0036075c2679263022257d40e280f50226004403f84330872031c60e80c38186183c9c040f5825208940bc80f482274b6c968936102310446090807e81a3046438186ff00fe04840f1813d02220344b1d861d1ee504467a18c5101223ba41568109a1260862081d63b2256481202fc4a524c2017a073cc0d05f62fa2070d261090103660f4812517a9034605f834b1add023e2908523011e0b0a055c0ab1ad60aec7b440ab81561ccc6b4409980ea35bc1a28f6e80eb01942168d6880670cb41978305039d00be017801d0bae00cc0158b6d00ea014c12886ff02be4f640e380990b3a025c1984075803a00cc0158b6d00ea04c4119409980ea0074019802b16da08ca042c2fb13a901d6017801d010a0872034c45b0251011e023807500d2358a043c42d017e35aa041c11f135604f44d7822b008e0e2403a806980d23d5a03cc22508f901d605582bb1ab9011e6ad8f4f0e663d4a017c0f7020603440438033008e4fec02987030dfe1e34a98808101f2101c311802b005e00742ed810501fa01e42fd944f23f6464c10581cd01c2111c26d8519010645ec0ba818f03b2152c41387a5013204f40098d0b03ce01d41808f5e813304f40098d0b03ce0cfc216825c8107021c01980d101ee011c9fd802b005e007420385db00a61bfc08180fd0106188c03c85fb039a14648fd810880f31c0c37f878d0459011e04c80e700f21c2c01980d1010e03dc081810501fa101c30e81312a6203643018083084e011a084c18d0661041eb088c0c81cf00cc068808701ee040c08280fd080e187409895310c06020c1b3804680f302640688033010e101c04180f70206041407e861d026254c43c68603008f026c1128043827a39fc0218065085a34d46788d5b1412351a021c047008613f403c40d98dfe1c0c0af816507fa1e3400d82251f82572204cc03301a2021c06c8406810f041407e821c8107041407e812902f6020c025821c8107041407e80d10066101c10e4025804a039c73f40579cfe04f2023d531008d009642882f10e66009202ac319069d011e023813c809718640c28173080a0c5c10d40478096006c02a845b0212041c043804700a6090410e8615056e1874377805700f20a0c0418d3b1a9609146b081930131041e043804700aa042402580530036116c10e95310ca65244953408780aa04240258107010e04f2083c01b2a62116c10e815f292215dcb1b85ca810f54c40af80530482180c00d845b0dde087408986190c3a1c2c08885cb0106007c6cf8d4b07c20b04083818f063634a4bdc80868227006c0af82410dde014c22d821d0c3a01e40418d4b1a7609146b0811f06ce062a088cd831e4a01e412581ff1ea1041e0f681ef23ee34ea04cc13d0036116c37795a300f2582c14140879a320aec74b408385764f7c77d40799b06120c792404780aa012c00d813d02da54c400d816502c61bfc22d8057008e36747de82bb1f45011e1bc8335008e06044f34057852e01cc6cc404781f2041c4f68c07008e01e202ac13d007f54c4025909d01060154025803f010e352c19e80a51ac2091469d805723ee2fc4a0d92e9044a1dec0f681f91b06065c6ab929519ed021e041804b014a047c08486ef02d5020e02a804b007e006c041816d014a1bbc69d8d4b048a3584102819d023d020e02a804b003605bc8bb96cb0222044c198818d02c6014c21b84ec80ab012c00d805502de45dc06795312d9656bc08a811304860d3c088852080ab012c01f9531010e006c02a81210889) (q (ReplayFast.packedGroup 6 0x7a45ee40038056002c00992c10242230409880030096089402a8edd057634c202ad09300a9012e005800300264b04098822500963b5402ac13d1b5e2a92025c00b002604c400182252582424c76a40038026000c0988079044a002c009812125821874460804b00d6002a025c08d00ad00ae005801302ca0b4a001c105002604840019471001619fc2ec820d002605940ea83a505a64f32012c15d15ca46945f44015a59209c4a5289b48027002c025805302be1c0c38086ff02da076c1239531002600540e981b501664f2c37781ad037a2daa00ac00b0026014c0af816d005a083caba401380a61bfc0c0800b009605b4029815f040a081c9e59531005a09540128073002a1884009813c802b002ca98805302be05b4103804b040a4f2c012807304aa00b438086ff002a007c9db836f0a3201640c781910c3e16ac3cc813d066a2ef2012c13d0506341403d8fa2802b002c029815f02da081ca98804b040a4f2c12a802d01f2043438187010dfe05ec00a81c7086a015418d825f10b6147c0e1914502ea063c01589ab004a26ba025d531009501f60ba8633030d01e60ae804d809a2a5203ac073010a2782034c15d152a01341d1404b8016014c0af816d00d200b407c86ff00ea01e418e83190c42015431185f909b60b0c32f86f300fa5a6c8f68175088e152c414888327fe012c09e407d8f6619b203cc00b00a6057c0b6802d023e1bfc8d9822c80eb002c029815f02da04340bd808f06424642034c00b00a6057c0b6802d035e04340bd83ff2aea023c08282588097002c0b6805302be081437f82972a6201cc6d08d63066a3e5c10c4041852e342467f808d03d500ee005816d1aaa007c2e580968067048430c838f043900ae005807301f205b41038205000a085404f8d01020e0844ae48269052e0db401c815c800b00ac00294010016058c0028239009605ea002c00b02da00cc11f80048067002c0fa816d04090096a33920c800b002c020806902f618bc0b6800504160094112906d023a00cc0414025801605b402089ab00d226bc002820b216607d4a98813d005605ec0fb8025023a133c6828851010a07d44f04025801607d4a9880f902da01044d586cf00e9001600581f52a6203e40b68041135601a44d786cf00f207dc002818900ea42cc2b989e6800b01e41b381f7005604f40fa816302ee133c342807d0076009415280a7026e001203cc17b00f204740b1888d02ed01e600581f52a6203e4034816d008226bc4d593ff06710106a98800b02da087c08281f5040a08fc015804115ea04f403c810f03ea03e40bd862f1cfe30f4428820b042206244e1806715f501e6005813d02da087c0fa8205047e00ac0bd816305a601e473f82250bee555a03cc00b008204f40fa8af502da268c2958a9503122b840ae884515c5010609e800b02da08fc0fa8205043e041403c81f701f201a4015816300820274093815d00fe39fc8ff820b017101fe09381f501f205a40c48bdd042e536c0694041801605b411f81f5040a087c082807903ee03e4020802b02f618bc065820b00fe0624043809917ba536c05a8be2813301a40fa852b166e2edc5da40879a1239341258e4080ff0a5c0398d0880f30104015817b00f2049c09e80cb044a41b408e8033043901e600581f501f20104015817b0c5e2f540ae813d03d601e41d1831f0fca1fa40be883b0afe16e40b48a95031221545ee407983d6036a03ac00b00d205b44d786f528ce404a034c02b00d10106015804100d30e4411095c50cca05ca020c0690312058c11c8079027a01045358b0115f6211401a4041801601e40fa953101f201a40c4813d0036048c0b693d50fca01040e8947700ea0e8a020cbb51eb22cec356804080f3058c0d2842680d3002c0b69531292207d4015816300d200cc10e81df099e011c1698751045601cc02b4033801605ec02580328057002c0bd831d02e61fc4015817d05aa3dac1ad8079020a087203ec1630c1901e6005816d047d01d6026806f156207d454f81630456545c096407182da002a037c00b00d60db417f804d2b66049c096406b82da08aa032c04d14e9017e0af86750aee0a62028c427285d00de127917e8067058c951402fa7960892016d153213a078200dcdaf0b810046016813c8017004408c86ff02520144005811105d21b0411b400b8066006c0f182250015006e028801100fe04a496d95db0ca5002e019802f02321c0437f807f017600dc00d96cf001500de0f1811f01a202fc79f81091dc900ce028801102321c0c37f807f006e048401981b100de098a01bd2d1006d014605d802f239e0534123402f802202ec03f861d005e053428c824705d100be03f80110c3a046437f8129083208da014c1cb02a25a1a008c011038206fc197401180fe02ec0178011086e066ca054011805e071401481190e061bfc02881db027a3f045f88065005204f47e09531005e071402f820b2c76044403f862f01760044378806b18022f7429589e680d703e4033d463110e173c580405f805e0714014813d1f822fc4b1d81190dfe1c0c02881db017654c4032805f176e519c29594db17b90196830814d079a2db202fd5570281014601781c5005201e2017c02f0067026400d80bb00161294a38400b8156002a017c1290052046437f8c51005e187c89580cf0b1a) (ReplayFast.packedGroup 6 0x34014806d001250bc8ce846303a21be438980210f5e04f400d82e1033201bc03b806504a62a7a014c13d023a006c112811f0c5e00a410c802b045e183c022807f086634ec69a804319d201540d08cfa80ab13f4a9881ea808b04f408e801b044a047c8a991c9086e379477b8273008703ac022846f06ca2324406402b84b6507c39c87a314d650bc9ea8127233a2a52014cd3122a6472421b80288043001c02b813d023a006c112811f001a01c431786750e1600ac0369153239210dc01080299bc63b6c76a93ed1dad008600d8225023e08640108739024608bc3078513005209ca015c70b0cea001c02b813d023a006c112811f001a18bc0048d310042048c2898d35005313f403c4009800e015c09e811d0036089408f800d0c5e056c0ac80211cea00240158ed31d821c543078edf0a360bc2010c01b043249c442587cf062a00665348034801b001c03880570c5e1a2c3018689001a047409e811f044a006c76e81e70432008473f8d3d00324b6c01586750e1a39e4938804302aa212c71c87cf03423b34b6e4021827a01c40369153239210dc6f38efb1dea3be4075846f0c1e0d94a0f9395101900660388e7f1a7a006496d802b1dde19bc4178e7905d205541238e390346062a006c00700ae180c344800d00e2004c08f8177045648ec33e85d304124984023400d80e2015c00986030d1204f40bb82972a3e48ec33e85d304124b6c9308d4d0c1e363a003c0570c061a24003807b0d0201c40098713084e00344d783050bd6484491e82710012402c337857727ed003600984270aba0d9c038871313561a043d792cd0de20cf41b68133001a0474a8f923b0ba64964104926100aa00a436284eb0586060c06b837706e50036038808328cd001e34087130f5e04f413d8057002618bc344805d00b20a5c08e953106ce109c003855d001a0bfc02d814517ba0db498c400d80ae004c31786f101462cec5968021202a2c9403b800d166d016e02b80130c5e1b6c2e7821721661f143e38dcd0fca58d404340598d12015c02e862f0e26016c55e803506da0164003cafb0e26180c378953115ca40540038ad680b3017409e92cd0d0201c4301811d2a3e48ec2e9925904124984a98802915ca060c02c405b80ae04f436d805b0112082c10b888d02890226344805d014604f4009862f0c0642cc18987c50c16373426d8087028a047491d85d324c20152043d0b30f96211c9388677029e54c40ae84dd00eb03ec213405da59a1a04043405b8d124b34340805700260174093805b234a01d4043c5eb23ea0e341af827103e63eba03ad7231659016e02e8127027a015c105821702d601d41b69531024e004c5ee819d0f62016c08e80f900e62e9c09283a880eb54c4596405d80ba082cad8816b111a008202ed531062a1f1c3f291a500ba2cb404a81a680bb0c543e387e500ae469400986f10d12067416980f901da01d402e91f5176d01fe696860f1a6d015e0b3805680eb01d40274057827a015c31a807e80af54c402b8bdd00e22bec04089e701f23004295804f026a1c54944407f810204f402b86f12a6203e41ca868900e201fc57a89e1013a2a7c10b93d50fca0e841b4836d217e2cda03fc071027a015c378953101f20e54344807f135629ac572852b010a49bc1b4836d217e2af2042c57f0b060b0c7c880090a3d01fe038813d00ae1bc4a9880f9072a180c3898689042e141444386750f5e01dc9ff9467010609c403f866f0b060b92041c713000d01fe38987af00fd01de8d28077009e2a54596807f8bd60da40a1404f8a56013c9dd40778afe1c542c183a100ee09243f240758e2a0e8202bc13d00f6015c03a860302a60224a98815d00ea023414b833b1b41015ea98815d00ea0cec01a807b00e2049c14b808d00fe368402b93af0126397203fcd8f00ae398a03dc071027501d601a9531010203bc038813b02ba14ac09380a5028a18d410b806b9e0201863778e6e80bb067459b4059852e03c2005c8c10015015e22d800a80ab052c005404387ae002a01dd129001500ce803800a805f4494005402b8642002a00fc1710015006618e800a802705940054009863e002a001d5310016000c00981211182087430e802b0076007c00480191ab610b47a8401f9e4a10b46a34009801600ac00981211182000c10e82b300ba360c079813d048a34d402a8d03001235dc20280428013002c0098121118200bc001802b1b0600cc6c5849500c200ec10e8603057e361c00f83e1063634540db81570011010e0058013024200bc46080030076010c10e40558016004c09882a8808701c403a800b02ca0c5c2bb821b1b7100ee005802b002604844608003043a18746c28f27007604f41258f528077002c00981211182000c10e861d0033047c7fc824d03f628ac00c402b802604c4090802b005f002c009816505a6047ca988003024223040988603043a1874002802f0136010c005801302422304001821d0806185430e939f0afa059407b80af068e146401d4003aa62002c00981310242000c08280a11182089c023802b2282128c267838f1ffa077402a819d00f101560fa8121026218bc02a813d00ae0234a338573135627cc3dd86f1135e0bb42b0901680af002c6c28297049627cc793831d1f0d01560908131027a279c025c297011a3612015c7e1177a))) (q (ReplayFast.packedGroup 6 0xe9418785c71399003e0098071002a0064093813d0c6a1bc400783a5202a2722007c00f000e1b6c03880150032049c09e8217135e00c482287cb29d603fa007c01305a6001c36d8071002a0064093813d042e18d400789af006241143e5813f108e273a007c0150032049c09e8635033a0c1400386f100e240544e285eb247a0da400740138026002200ec6770169006600a813d0032001410b8747003e18d410b93d50b9e1bdca19802b062a0f541ef87c5003a009e03889f2803b1b6c01386cf0606137c35c4019802a04f400f8635042e4f542e786cf000a006400e852b005e508404585ef0dee0f541ef84f5062a1f1401986db0376009a019c0090026303455880dd0dbd00be00a86970279007e10b81a8803b006431a821727aa08ec2e7801d284217bc1ea83df26760c543e6881b25fe140c26f801f004f223c42780070e2e1844309849d00c608c414a8362803f00240098bc500ea2ac200ec8491096206c3e794c0803318d42e780c507e5005ea988bdd183207d4a8b8c00802b04f400a8009003a04c45804015802e00540528afa802b005457a81f50032001c5834019805e005457a81f50c06007c00b8afb003201c44d595a7052e009c6d18037008635f2017c01515ea07d4301801f160e001c03889ab004b0a5c010c021033e4ca46d140219eca23ec6b14015802a008400f80350db6001c31b8719157a009c22081992a69008601086030047194c0044021814a007200fc009003a54c408e807123de26aa00ecafb002f54c400f801d002e2e7c08f85e3044a00d40cc8009002618bc00d8b071dba31d40fa802315ea019c11c82fa803f007400b811f0bc6089401a81990012004c00d801f0472031476a401f801200d400b8199023e178c112801b1dba1bc400e8b9f0c5e019c27c8ed4802f0054010802d2a622b940048013000e2c0411c80c5006a1bc431785e313862b5c2b48681003e005c55e4021aa622b9400a87130de20024009862f0d96178c0108043004a08e4062802d13862b5c2b48a28805b002400982d2804b00540108abd006a2c0436d8718804354c457286f10012004c3178021160240541698ad6804354c457286f10012004c11c80c50012004c11c835f0c5e178c340840b04e25a942ec855d0c3202f4338820b0122405c10e841d0c55007e34480072d4a2c0200ed53115c900560028b06801704840044001aa6201b409e8009002601e411a800b003e4274019803b087210dc115801d004200540cd85770b960b5c2b08019000200e2010c009001604740018011000e007c1158437087200ec07e909d005e04f400980970aee172c8c7801b004900560018015004100960008f0280435a1c96d85211aca148c4178672802b000cacf9686800354c4004811d044a01e409e80190036049c01f80011c664fb471a400f82ea061c7fb85831052224c38e400980e2059ca98817b001226ac4f989d513ce15cc00a89c9281215a400740158012279c2b9813d002a08ac100800305d50056a988009135605ec4f9813b0d0e0af44d7830504a60054377949c802b1a1c05983670afa06b4123810d2aae39ea004c0812a6200b437880210012049c0ae80f9027a005454a81b302ce2f7200ad53102a600240108127005a05ec00a8bdd004e2cb4012820b28250056a98813d02ba085c8d28b2d06ce0814123810d002900b6a9880210012049c0bd8be8804354c4572802102f600b4021cb07052200d2016c08115ea14ac010836902f60c14b4d807d160d0086a98815301022bd4572813d0a5600b414b8021000602a2016c0032a62020407c8af502f62c1c572852b014a2bec0a9813d160218d493781f101090086029802d1b410026a98800902f604f45838ae5006a008455e8043052e0234a629634808754c40bd8b07006a0db43788ae52a7a020407c8af5074245543f480a51076270c0568e88804354c40048ae502f62c1c021830501022bd4295904d0041010e0048043003204f2021d53102ce054c08f813d0086393c060801b1dc1010e09e8167001205ec05b953101f229ac583803515f61bc40d9400981020022010c1872479003618280491026042a004d531001a0574010852b01f200240a9813d02ce051410b94430bca01aa010c0ef001b54c400686f1010203e401095b1008604f40528045165a2f7410b81b31eb20c5454a94db0f8e02cc3f281a6808b14ac027904d026a15fc16187852272147a021c021010204f4014d53100e603e414b803902c204043c484b72b1a1fa403493cb174d0086040800d0de200a401081671cc900a6a98813d17aa03e400480ed00e6085c0528c00804354c4040813d17aa03e4006802900423004015c335019100862f18020805304f404080a518022edc10b83150f8e1f9401482bd166d00a605981a6804302040b38c00801b54c4006808101f2054c0bd813d17d23034295813500721f9414b83a3014a5da412b8060801b05ec058400984ca1abc35892fc800f015c003800d001201c400986030d1204f408f81772a3e48ec33e85d304124b6c9308021052e0234014953100f100a69bf8d428043047c11580468013001c0388057023a04f4004899f00f621144f34009800e015c09e811d0036089408f800d00e2004c34580210052056c0048e31034606940e4400980ae0474003868b00e2) (q (ReplayFast.packedGroup 5 0xe8486c801318222aac02f8886801f00442bb8015027a1f1c42b8315001e085c109802d1545006e00185770ac215a416b80cd02fe2c8a00cc001001a00046038019022e001400a8127008900660008016800b00040028c1c802f01c44f64013967e3072008c0a5000701c40018009026200044f6801300060024098813d00020a5c006808d2b4e046c008811f1ac5004e001800902620004603800300e200240988015027a000400689ed024e00a2001c0030045003e0098050801b54c45f14007802a0514003813d001a0024a988013042e05743178121018a15f41d280a30f76109c0e8400d800204e2003d531028a057400a814f027a08ec093807a8003003c00381452a62001c0ae813d014a00040da814f03d201c403d95a70095001e0388013002a003c00c801b003e005c00e80070a563002003d531024e001c07c8135111e4b1c1b4836d1802003459d401f833a000200ed53117b9006e00e80198002046c00080050c06029434281b52b4e133c0a3821c800300140008ab1002a003c000813d00e2001411a82132a620024317803d1832009c18a80a50f960a5c9c84001827a004c00c80070e261bc430180150002006c0528071003e0abc1b4836d004226bca958361060a1104a5a8561025e267a010c08d0049007e00a81e7024e577400f401b80020064007801500e2086400e81270035007600789e68037005400d80e88003007400c80070e2600540388001024e04ea000d531023e029430180150056082c10980ff011a0a5c01080010082368c73f95af2b3d00ae09d801faa62047c0528603011a0a5c0108001008234f4ad78f2f25ee26fa00ec00f0289006609e9531003a0064596801307490076a98815d002a0db4b198a948033005400c801f003a54c4a82401faa624b3c00a401daa62057400386db208a1bc402682af06d22cb454a8361060a04bc2b18048803354c45d3400faa6200542f1800f02ba006437886db000e00ac09e8635042e411400e8a89003e221c1fc82fd005e2e9a00ed531001e057400c8007002a1b6c09e8217208a00ac00e8677163a17ac04a92c906d20b6c157401d802a04f410b8635033a0072017c677000e02d44208563047900ae09e801305a6004ca98800f02ba006400380150db6085c82283a5003f54c40ae884514e50066009800f002a04f400c802d074a0014a988a970d262cc200cc015001e04f4a98801917d10076a9880f901690066a9882170c6a07d407c94db0169003e0098015027a0064002812700e2003c00f89a1003a0b4c4e6401d802a04f410b86350ad2007200fc01300e2085c31a867928422b2442589af0f9e) (ReplayFast.packedGroup 1 0x3001600040068017002200043668019001204f431780050e261bc400a8007024e56c400d800f0fca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36741 : (runProg 6 (evenMask 217) (s36741,get4 s36741 0) p36741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h80 h84 h90 h91 h98 h107 h108 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36741 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5067 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u107 Z1802 107),(R (R Z5840 u56 56) u120 120),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2612 u98 98),Z6980,(R Z2612 u98 98),(R Z2612 u98 98)⟩⟩,⟨⟨(R Z188 u84 84),Z3875,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1080,Z5245,Z1080,Z1080⟩,⟨(R Z1971 u98 98),(R Z6386 u108 108),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7240 u98 98),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4306 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2157,Z6739,Z2157,Z2157⟩,⟨(R u126 Z3202 126),(R Z7562 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4723 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1583,Z5681,Z1583,Z1583⟩,⟨Z2403,(R Z6857 u98 98),Z2403,Z2403⟩,⟨Z3428,(R (R Z7763 u28 28) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3732,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z909,(R (R (R Z5124 u56 56) u84 84) u120 120),Z909,Z909⟩,⟨Z1830,Z5947,Z1830,Z1830⟩,⟨Z2655,(R Z7027 u108 108),Z2655,Z2655⟩⟩,⟨⟨(R Z269 u14 14),Z4027,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1118,Z5297,Z1118,Z1118⟩,⟨(R u7 Z1997 7),Z6486,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,(R Z7322 u28 28),Z2869,Z2869⟩⟩,⟨⟨Z436,Z4422,Z436,Z436⟩,⟨(R u91 Z1375 91),Z5536,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),Z6768,(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,⟨Z3257,(R Z7596 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4783,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5709,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2437,(R Z6879 u108 108),Z2437,Z2437⟩,⟨Z3506,(R Z7809 u98 98),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3775,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z961 91),(R Z5155 u84 84),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6026,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2682,(R Z7103 u108 108),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z310 7),(R Z4172 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z5346 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2057,(R Z6566 u28 28),Z2057,Z2057⟩,⟨(R u121 Z2961 121),Z7490,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4546,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,(R (R Z5584 u56 56) u120 120),Z1461,Z1461⟩,⟨Z2295,Z6804,Z2295,Z2295⟩,⟨Z3323,(R Z7692 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4848,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1663 1),(R (R Z5744 u56 56) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,Z6898,Z2488,Z2488⟩,⟨Z3547,(R Z7849 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,(R Z5192 u84 84),Z1044,Z1044⟩,⟨Z1919,Z6162,Z1919,Z1919⟩,⟨(R u117 Z2755 117),(R Z7154 u108 108),(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4242 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1193,(R Z5376 u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6698 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7520,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4651,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u126 (R u78 Z1536 78) 126),(R (R Z5644 u56 56) u120 120),(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u62 Z2354 62),Z6834,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7727 u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R (R Z4886 u56 56) u120 120),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨Z1734,Z5778,Z1734,Z1734⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6947,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3672,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R (R Z5075 u84 84) u90 90),Z859,Z859⟩,⟨Z1818,Z5846,Z1818,Z1818⟩,⟨Z2623,Z6990,Z2623,Z2623⟩⟩,⟨⟨(R Z192 u84 84),Z3879,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1089,Z5258,Z1089,Z1089⟩,⟨(R Z1975 u98 98),(R Z6410 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2825,(R Z7261 u108 108),Z2825,Z2825⟩⟩,⟨⟨Z387,Z4374,Z387,Z387⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5417 u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2162,(R Z6744 u108 108),Z2162,Z2162⟩,⟨(R u126 Z3206 126),Z7581,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z641,(R Z4751 u84 84),Z641,Z641⟩,⟨Z1588,(R (R Z5690 u56 56) u120 120),Z1588,Z1588⟩,⟨Z2411,(R Z6861 u98 98),Z2411,Z2411⟩,⟨Z3437,(R Z7774 u98 98),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3739,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5135 u56 56) u84 84) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1834,Z5974,Z1834,Z1834⟩,⟨(R Z2663 u123 123),Z7044,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u78 Z288 78),Z4042,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1126,Z5302,Z1126,Z1126⟩,⟨(R u71 Z2013 71),Z6506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2940 57),(R Z7345 u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4459 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R u91 Z1389 91) u123 123),Z5544,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨Z2254,Z6774,Z2254,Z2254⟩,⟨(R (R Z3263 u123 123) u125 125),Z7613,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4793 u90 90),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u80 Z1638 80),Z5715,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2441,Z6885,Z2441,Z2441⟩,⟨Z3517,(R (R Z7814 u98 98) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3782,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z974,(R (R (R Z5169 u56 56) u84 84) u120 120),Z974,Z974⟩,⟨Z1873,Z6054,Z1873,Z1873⟩,⟨Z2695,Z7119,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z318 71),(R Z4186 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),(R Z5356 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2069,(R Z6602 u98 98),Z2069,Z2069⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7497 u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z523 107),Z4567,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1471 u30 30),Z5601,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z6811,Z2319,Z2319⟩,⟨Z3337,(R Z7696 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4856 u56 56) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z5762,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2500 80),(R Z6909 u98 98),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3566⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1051,(R Z5201 u90 90),Z1051,Z1051⟩,⟨Z1930,(R Z6218 u108 108),Z1930,Z1930⟩,⟨(R u117 Z2764 117),Z7164,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z335 7),Z4251,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1206 u56 56),(R Z5381 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6717,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R Z3118 u108 108) u123 123),(R (R Z7527 u28 28) u108 108),(R (R Z3118 u108 108) u123 123),(R (R Z3118 u108 108) u123 123)⟩⟩,⟨⟨Z580,(R (R Z4663 u56 56) u120 120),Z580,Z580⟩,⟨Z1553,Z5653,Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R (R Z6840 u28 28) u98 98),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R (R Z7741 u28 28) u98 98),Z3386,Z3386⟩⟩,⟨⟨(R u80 Z804 80),Z4892,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1765,(R (R Z5787 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2579,Z6957,Z2579,Z2579⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3696,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R Z5086 u84 84) u90 90),Z873,Z873⟩,⟨Z1822,(R (R Z5854 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2634,(R Z6996 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1102 u30 30),Z5270,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1984 7),Z6430,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),(R Z7274 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u65 Z415 65),Z4382,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5524,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2187 u98 98),Z6753,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z7588 u28 28),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u91 Z1592 91),(R (R Z5695 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u107 Z2428 107),Z6867,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3446,(R Z7792 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5142 u84 84),Z921,Z921⟩,⟨Z1838,(R Z5990 u28 28),Z1838,Z1838⟩,⟨Z2668,Z7084,Z2668,Z2668⟩⟩,⟨⟨Z292,(R Z4124 u84 84),Z292,Z292⟩,⟨(R u7 Z1132 7),(R (R Z5311 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6526,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2944 57),(R Z7356 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4504 u56 56) u120 120),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R u91 Z1393 91) u123 123),Z5550,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2258,Z6795,Z2258,Z2258⟩,⟨(R u126 Z3302 126),(R Z7623 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4827,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1643,(R (R Z5729 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2451,Z6890,Z2451,Z2451⟩,⟨Z3525,Z7825,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z982,(R Z5176 u84 84),Z982,Z982⟩,⟨(R Z1897 u53 53),Z6079,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7132 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4203,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5363 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2078,(R Z6638 u108 108),Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7512 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z4585,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1487,Z5615,Z1487,Z1487⟩,⟨Z2336,Z6816,Z2336,Z2336⟩,⟨Z3353,(R Z7707 u98 98),Z3353,Z3353⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z4862,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R u65 Z1704 65),Z5768,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),Z6920,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3589⟩⟩,⟨⟨⟨Z161,Z3861,Z161,Z161⟩,⟨(R u117 Z1058 117),Z5224,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1942,Z6354,Z1942,Z1942⟩,⟨(R (R u117 Z2770 117) u125 125),Z7182,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4274 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z5397 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2128 121),(R Z6723 u98 98),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7539 u98 98),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 Z589 80),Z4688,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1569,Z5662,Z1569,Z1569⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6845 u28 28),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3413,(R Z7749 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4901 u56 56) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),Z5821,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2585,Z6966,Z2585,Z2585⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3712,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z880,(R Z5107 u84 84),Z880,Z880⟩,⟨Z1826,(R (R Z5861 u56 56) u120 120),Z1826,Z1826⟩,⟨Z2645,Z7016,Z2645,Z2645⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3983,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5289 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6450,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2864 117),Z7284,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4409 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 Z1369 91),(R (R Z5529 u56 56) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u107 Z2230 107),Z6759,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3233 u64 64),(R Z7592 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4774,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 Z1598 91),Z5701,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u107 Z2432 107),(R Z6874 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3500,(R Z7801 u98 98),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z942 u27 27),(R Z5149 u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1863,Z6010,Z1863,Z1863⟩,⟨Z2675,(R Z7091 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u7 Z304 7),(R Z4147 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5333 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R Z6550 u28 28),Z2041,Z2041⟩,⟨(R u57 Z2948 57),(R Z7375 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z484 78),Z4515,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1439,Z5570,Z1439,Z1439⟩,⟨Z2262,Z6800,Z2262,Z2262⟩,⟨Z3318,(R Z7647 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4842,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1651 80),Z5736,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6894,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3531,(R Z7838 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3821,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z992 u28 28),(R Z5182 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u117 Z1905 117),Z6126,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2746 117),(R Z7147 u98 98),(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z327 71),Z4215,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1177,(R Z5371 u90 90),Z1177,Z1177⟩,⟨(R Z2082 u120 120),Z6666,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3020 57),Z7516,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z555,(R (R Z4639 u56 56) u120 120),Z555,Z555⟩,⟨(R Z1498 u125 125),Z5636,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2345 u125 125),(R Z6829 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3372,Z7715,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z795 78) 80),Z4867,(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨Z1724,Z5773,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩⟩,⟨⟨⟨Z165,Z3866,Z165,Z165⟩,⟨Z1070,Z5237,Z1070,Z1070⟩,⟨Z1953,(R Z6370 u98 98),Z1953,Z1953⟩,⟨(R u62 Z2790 62),(R Z7211 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5402 u90 90),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2147,Z6729,Z2147,Z2147⟩,⟨(R u62 Z3191 62),(R Z7548 u108 108),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z618,(R (R Z4699 u56 56) u120 120),Z618,Z618⟩,⟨(R Z1579 u27 27),Z5667,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u126 Z2391 126),Z6849,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3422,(R (R Z7759 u28 28) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z843 65),(R Z5060 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1794,(R (R Z5835 u56 56) u120 120),Z1794,Z1794⟩,⟨(R Z2607 u98 98),Z6973,(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z1805 107),Z5841,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,(R Z6984 u98 98),Z2613,Z2613⟩⟩,⟨⟨Z189,Z3876,Z189,Z189⟩,⟨Z1082,Z5246,Z1082,Z1082⟩,⟨(R Z1972 u98 98),Z6394,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u126 Z2815 126),Z7243,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4310 u90 90),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1245 57),(R Z5411 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2159,(R Z6740 u98 98),Z2159,Z2159⟩,⟨(R u126 Z3203 126),(R Z7563 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4724 u56 56) u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u91 Z1584 91),(R (R Z5684 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2404,(R Z6858 u98 98),Z2404,Z2404⟩,⟨Z3430,(R (R Z7764 u28 28) u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3733,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5125 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1831,Z5954,Z1831,Z1831⟩,⟨Z2658,Z7039,Z2658,Z2658⟩⟩,⟨⟨Z270,Z4028,Z270,Z270⟩,⟨Z1123,Z5298,Z1123,Z1123⟩,⟨(R u71 Z2007 71),(R Z6494 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2876 u120 120),Z7326,(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z440,Z4431,Z440,Z440⟩,⟨(R u91 Z1378 91),Z5537,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),(R Z6771 u98 98),(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,⟨(R (R Z3258 u123 123) u125 125),(R Z7605 u98 98),(R (R Z3258 u123 123) u125 125),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z4787 u90 90),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5710,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),(R Z6880 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3509,(R Z7810 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3776,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),(R Z5156 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1869 u108 108),Z6030,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2686,Z7105,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2058,Z6574,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7491 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z4558,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1464,(R (R Z5585 u56 56) u120 120),Z1464,Z1464⟩,⟨Z2310,Z6807,Z2310,Z2310⟩,⟨Z3326,(R (R Z7693 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4849,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1666 1),(R (R Z5750 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u80 Z2489 80),Z6899,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3550,(R Z7851 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5195 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1924,Z6178,Z1924,Z1924⟩,⟨(R u117 Z2757 117),Z7156,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4243 u56 56) u120 120),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,(R Z5377 u90 90),Z1199,Z1199⟩,⟨(R u121 Z2115 121),Z6702,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z7523 u28 28) u98 98),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z574,Z4652,Z574,Z574⟩,⟨(R u126 Z1541 126),(R (R Z5650 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2356 62),(R Z6835 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,(R Z7728 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),Z4887,(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨Z1735,(R (R Z5780 u56 56) u120 120),Z1735,Z1735⟩,⟨Z2560,Z6948,Z2560,Z2560⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R (R Z5078 u84 84) u90 90),Z864,Z864⟩,⟨Z1819,(R (R Z5850 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2626,(R Z6992 u28 28),Z2626,Z2626⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R Z1097 u30 30),Z5262,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1976 u98 98),(R Z6411 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2842,(R Z7266 u98 98),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),Z4375,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R (R Z5518 u56 56) u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2183 u98 98) u108 108),Z6746,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨(R u126 Z3207 126),Z7583,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z644,(R (R Z4752 u84 84) u90 90),Z644,Z644⟩,⟨Z1589,Z5691,Z1589,Z1589⟩,⟨(R Z2423 u43 43),(R Z6862 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3439,Z7777,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R Z5136 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1835,Z5978,Z1835,Z1835⟩,⟨(R Z2664 u123 123),Z7057,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z289,Z4046,Z289,Z289⟩,⟨Z1127,(R (R Z5304 u56 56) u120 120),Z1127,Z1127⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7347,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4475,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R u91 Z1390 91) u123 123),Z5545,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨Z2255,Z6777,Z2255,Z2255⟩,⟨(R u126 Z3291 126),(R Z7614 u108 108),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u80 Z1640 80),Z5716,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2443,Z6887,Z2443,Z2443⟩,⟨Z3519,(R Z7815 u98 98),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3783,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z976,(R Z5172 u84 84),Z976,Z976⟩,⟨Z1893,Z6055,Z1893,Z1893⟩,⟨Z2700,Z7123,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z319 71),(R Z4187 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2071,(R (R Z6614 u98 98) u108 108),Z2071,Z2071⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7499,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u91 Z525 91),(R (R Z4578 u56 56) u120 120),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R Z1472 u30 30),(R (R Z5605 u56 56) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,Z6813,Z2320,Z2320⟩,⟨Z3341,(R Z7697 u98 98),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),Z4857,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R (R Z5765 u56 56) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u108 108),Z6911,(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3568⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1931,Z6226,Z1931,Z1931⟩,⟨(R (R u117 Z2766 117) u125 125),Z7165,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4259 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R Z5390 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6718,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R Z3120 u108 108) u123 123),(R Z7529 u28 28),(R (R Z3120 u108 108) u123 123),(R (R Z3120 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z583 80),(R (R Z4683 u56 56) u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1555,Z5655,Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R Z6841 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3388,(R (R Z7742 u28 28) u98 98),Z3388,Z3388⟩⟩,⟨⟨(R u80 Z809 80),Z4893,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1787 u43 43),Z5788,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2581,Z6960,Z2581,Z2581⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3707,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,(R (R Z5087 u84 84) u90 90),Z875,Z875⟩,⟨Z1823,Z5855,Z1823,Z1823⟩,⟨Z2635,(R Z6998 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3885,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1103,Z5271,Z1103,Z1103⟩,⟨(R u7 Z1986 7),(R Z6434 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2851 u53 53),Z7275,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4383,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u28 28),Z5525,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2188 u98 98) u108 108),Z6755,(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨Z3211,(R (R Z7589 u28 28) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u78 Z681 78) 80),(R Z4766 u84 84),(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1594,Z5696,Z1594,Z1594⟩,⟨Z2429,Z6869,Z2429,Z2429⟩,⟨Z3447,(R Z7798 u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3757,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,(R Z5143 u84 84),Z924,Z924⟩,⟨Z1850,Z5994,Z1850,Z1850⟩,⟨Z2669,(R Z7087 u98 98),Z2669,Z2669⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z4127 u84 84) u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1135 7),Z5312,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6530,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2945 57),(R Z7357 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4506,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u91 Z1426 91),(R (R Z5563 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2259,(R Z6796 u28 28),Z2259,Z2259⟩,⟨(R u126 Z3303 126),(R Z7628 u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4835 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1646 80),Z5731,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2454,(R Z6891 u28 28),Z2454,Z2454⟩,⟨Z3527,(R Z7827 u108 108),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R Z5178 u84 84),Z983,Z983⟩,⟨(R u117 Z1900 117),Z6094,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7141 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4207,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),(R Z5365 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u120 120),Z6642,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7513,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨(R Z1495 u125 125),(R (R Z5629 u56 56) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3355,(R (R Z7708 u98 98) u108 108),Z3355,Z3355⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4863,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R Z1706 u98 98),Z5769,(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6922 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3591⟩⟩,⟨⟨⟨Z162,Z3862,Z162,Z162⟩,⟨(R u117 Z1062 117),Z5225,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1943,Z6358,Z1943,Z1943⟩,⟨(R (R u117 Z2771 117) u125 125),Z7202,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4275 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5398 u90 90),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2136,Z6724,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7541 u98 98),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z596 u108 108),Z4689,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1574 u27 27),Z5664,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u126 Z2386 126),(R Z6846 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3415,(R (R Z7750 u28 28) u108 108),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4902 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),Z5822,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2586,Z6969,Z2586,Z2586⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3713,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z882,(R Z5108 u84 84),Z882,Z882⟩,⟨Z1827,(R (R Z5866 u56 56) u120 120),Z1827,Z1827⟩,⟨Z2646,(R Z7023 u108 108),Z2646,Z2646⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4004,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1113,Z5292,Z1113,Z1113⟩,⟨(R u7 Z1993 7),(R Z6462 u98 98),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2865 117),(R Z7288 u108 108),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4411 u56 56) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 Z1370 91),Z5530,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u107 Z2233 107),Z6762,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3234 u64 64),(R (R Z7593 u28 28) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),Z4777,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1603,(R (R Z5705 u56 56) u120 120),Z1603,Z1603⟩,⟨(R u107 Z2433 107),Z6875,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3501,(R Z7803 u98 98),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z943 u27 27),(R Z5150 u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R (R Z1865 u98 98) u108 108),(R Z6014 u108 108),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2676,Z7096,Z2676,Z2676⟩⟩,⟨⟨(R u7 Z306 7),(R Z4151 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5334 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R (R Z6554 u28 28) u108 108),Z2052,Z2052⟩,⟨(R u121 Z2951 121),Z7383,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4523,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5574 u56 56) u120 120),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R Z2264 u43 43),Z6801,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3319,(R Z7665 u98 98),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4843,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u80 Z1652 80),Z5737,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6895,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3534,(R Z7843 u108 108),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z88,Z3822,Z88,Z88⟩,⟨(R Z994 u28 28),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u117 Z1909 117),(R Z6130 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),(R (R Z7148 u98 98) u108 108),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z328 71),Z4223,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1182,(R Z5372 u90 90),Z1182,Z1182⟩,⟨Z2083,(R Z6674 u108 108),Z2083,Z2083⟩,⟨(R u57 Z3029 57),Z7517,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z561,(R (R Z4640 u56 56) u120 120),Z561,Z561⟩,⟨(R Z1499 u125 125),Z5637,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2346 u125 125),(R Z6831 u98 98),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3373,(R Z7719 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R (R Z4880 u56 56) u120 120),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1726,Z5774,Z1726,Z1726⟩,⟨(R u121 Z2547 121),Z6929,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3609⟩⟩,⟨⟨⟨Z166,Z3868,Z166,Z166⟩,⟨Z1076,Z5240,Z1076,Z1076⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨(R u62 Z2792 62),Z7216,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2149,Z6734,Z2149,Z2149⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7557 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z4700 u56 56) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u91 Z1580 91),(R (R Z5669 u56 56) u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6851,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3424,(R Z7760 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z845 65),(R Z5062 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1796 107),(R (R Z5836 u56 56) u120 120),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2608,(R Z6974 u98 98),Z2608,Z2608⟩,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z5071 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z1808 107),Z5842,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2619,Z6987,Z2619,Z2619⟩⟩,⟨⟨(R Z190 u84 84),Z3877,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1083,(R (R Z5255 u56 56) u120 120),Z1083,Z1083⟩,⟨(R Z1973 u98 98),Z6406,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u126 Z2816 126),(R Z7244 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4311 u90 90),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2160,Z6741,Z2160,Z2160⟩,⟨(R u126 Z3204 126),(R Z7568 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4726 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u91 Z1585 91),Z5687,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2405,(R (R Z6859 u98 98) u108 108),Z2405,Z2405⟩,⟨Z3433,(R (R Z7765 u28 28) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5131 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,Z5958,Z1832,Z1832⟩,⟨(R Z2660 u123 123),Z7040,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4038 u56 56) u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1124,(R (R Z5300 u56 56) u120 120),Z1124,Z1124⟩,⟨(R u71 Z2010 71),Z6498,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2938 57),Z7337,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z454,Z4447,Z454,Z454⟩,⟨(R u91 Z1379 91),(R (R Z5539 u56 56) u120 120),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R u107 Z2241 107) u123 123),Z6772,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R Z3259 u123 123) u125 125),(R Z7607 u98 98),(R (R Z3259 u123 123) u125 125),(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z4789 u90 90),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1634,Z5711,Z1634,Z1634⟩,⟨(R u107 Z2439 107),Z6881,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3510,(R (R Z7812 u98 98) u108 108),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3778,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z971,(R Z5165 u84 84),Z971,Z971⟩,⟨(R (R Z1870 u98 98) u108 108),Z6046,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2689 u56 56),Z7113,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),(R Z5350 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z6586 u108 108),Z2061,Z2061⟩,⟨(R u121 Z2963 121),Z7494,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z4559,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R Z1469 u30 30),Z5586,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,(R Z6808 u28 28),Z2316,Z2316⟩,⟨Z3328,(R Z7694 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1668 1),(R (R Z5751 u56 56) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u80 Z2490 80),Z6900,(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3833,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5197 u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1925,Z6190,Z1925,Z1925⟩,⟨(R u117 Z2758 117),Z7158,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4244 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z6710,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7524 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 Z577 80),Z4656,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5651 u56 56) u120 120),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u62 Z2360 62),Z6837,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,(R Z7729 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R u80 Z802 80),Z4888,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1736,Z5782,Z1736,Z1736⟩,⟨Z2572,Z6952,Z2572,Z2572⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z866,(R (R Z5081 u84 84) u90 90),Z866,Z866⟩,⟨Z1820,(R (R Z5851 u56 56) u120 120),Z1820,Z1820⟩,⟨Z2630,(R (R Z6993 u28 28) u98 98),Z2630,Z2630⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5265 u56 56) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1977,(R Z6418 u98 98),Z1977,Z1977⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7267 u98 98),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z392 1),Z4379,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),Z5519,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u108 108),Z6750,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3208 126),(R Z7584 u108 108),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z651,(R Z4754 u84 84),Z651,Z651⟩,⟨(R u91 Z1590 91),Z5692,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2426 u43 43),Z6864,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3441,(R Z7778 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3754,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5138 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1836,Z5982,Z1836,Z1836⟩,⟨(R Z2665 u123 123),Z7062,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u78 Z290 78),Z4048,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1128,Z5306,Z1128,Z1128⟩,⟨(R u71 Z2018 71),(R Z6518 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2942 57),Z7348,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z464,Z4488,Z464,Z464⟩,⟨(R (R u91 Z1391 91) u123 123),(R (R Z5548 u56 56) u120 120),(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2256,Z6793,Z2256,Z2256⟩,⟨(R u126 Z3293 126),Z7615,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4797 u90 90),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1641,Z5725,Z1641,Z1641⟩,⟨(R u107 Z2444 107),Z6888,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3521,(R Z7817 u98 98),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3784,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z977,(R Z5173 u84 84),Z977,Z977⟩,⟨(R Z1894 u53 53),Z6058,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2706,(R Z7124 u108 108),Z2706,Z2706⟩⟩,⟨⟨(R u71 Z320 71),(R Z4191 u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),(R Z5361 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R Z6622 u98 98),Z2074,Z2074⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7508 u108 108),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z4579 u56 56) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1475,Z5611,Z1475,Z1475⟩,⟨Z2332,(R Z6814 u108 108),Z2332,Z2332⟩,⟨Z3351,Z7700,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),Z4858,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z5766,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6912,Z2507,Z2507⟩,Z3569⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨Z1054,(R Z5206 u90 90),Z1054,Z1054⟩,⟨Z1936,Z6286,Z1936,Z1936⟩,⟨(R (R u117 Z2767 117) u125 125),Z7166,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4263 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1210,Z1210⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6719,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3121 u108 108) u123 123),Z7534,(R (R Z3121 u108 108) u123 123),(R (R Z3121 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z584 80),(R (R Z4684 u56 56) u120 120),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1557,Z5656,Z1557,Z1557⟩,⟨(R u126 Z2380 126),(R Z6843 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3390,(R (R Z7743 u28 28) u98 98),Z3390,Z3390⟩⟩,⟨⟨Z811,(R (R Z4895 u56 56) u120 120),Z811,Z811⟩,⟨Z1788,Z5817,Z1788,Z1788⟩,⟨Z2582,(R Z6961 u28 28),Z2582,Z2582⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z877,(R Z5104 u84 84),Z877,Z877⟩,⟨Z1824,Z5856,Z1824,Z1824⟩,⟨Z2642,(R Z7000 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3886,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1105,(R (R Z5274 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u7 Z1987 7),(R Z6435 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2862 117),Z7278,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4391,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5526,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u107 Z2226 107),(R Z6756 u98 98),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3231,(R Z7590 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z4768 u90 90),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1595,(R (R Z5699 u56 56) u120 120),Z1595,Z1595⟩,⟨Z2430,(R Z6870 u108 108),Z2430,Z2430⟩,⟨Z3488,(R (R Z7799 u98 98) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u27 27),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1851,(R Z5998 u98 98),Z1851,Z1851⟩,⟨Z2670,Z7088,Z2670,Z2670⟩⟩,⟨⟨Z296,(R Z4139 u84 84),Z296,Z296⟩,⟨(R u7 Z1137 7),(R Z5329 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),(R (R Z6538 u28 28) u98 98),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2946 57),Z7365,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4510,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u91 Z1427 91),Z5566,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2260,(R Z6798 u98 98),Z2260,Z2260⟩,⟨(R u126 Z3306 126),Z7638,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4838,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1649 80),Z5732,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2459,Z6892,Z2459,Z2459⟩,⟨Z3528,(R Z7828 u108 108),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z986,(R (R (R Z5180 u56 56) u84 84) u120 120),Z986,Z986⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z7145 u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4211,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R Z5367 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2080 u120 120),Z6646,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7514 u98 98),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z548,Z4587,Z548,Z548⟩,⟨(R Z1496 u125 125),Z5632,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2342 u125 125),Z6822,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3357,Z7713,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R (R Z4865 u56 56) u120 120),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨Z1720,(R (R Z5771 u56 56) u120 120),Z1720,Z1720⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3593⟩⟩,⟨⟨⟨Z163,Z3863,Z163,Z163⟩,⟨(R u117 Z1064 117),(R (R Z5232 u56 56) u120 120),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1949,Z6359,Z1949,Z1949⟩,⟨Z2772,Z7204,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z361 71),(R Z4283 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5400 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2138,Z6725,Z2138,Z2138⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7542 u98 98) u108 108),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z599,Z4691,Z599,Z599⟩,⟨(R Z1575 u27 27),Z5665,(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨(R u126 Z2388 126),(R Z6847 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3417,(R Z7753 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z825 1),Z4903,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1792,(R (R Z5825 u56 56) u120 120),Z1792,Z1792⟩,⟨Z2590,Z6971,Z2590,Z2590⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3715,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z887,(R (R (R Z5112 u56 56) u84 84) u120 120),Z887,Z887⟩,⟨Z1828,(R (R Z5867 u56 56) u120 120),Z1828,Z1828⟩,⟨Z2649,Z7024,Z2649,Z2649⟩⟩,⟨⟨Z247,Z4010,Z247,Z247⟩,⟨Z1114,Z5293,Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6466,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2866 117),Z7308,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4414,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1372 91),Z5532,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),Z6765,(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,⟨(R Z3235 u64 64),(R Z7594 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4778,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1606,(R (R Z5706 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z6876,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3503,(R Z7806 u98 98),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z954 91),(R Z5151 u84 84),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z1866 u98 98) u108 108),(R Z6015 u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2680,(R Z7097 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),(R Z4163 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2053 u56 56),(R (R Z6555 u28 28) u108 108),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2952 121),(R Z7388 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z493,Z4531,Z493,Z493⟩,⟨Z1447,Z5576,Z1447,Z1447⟩,⟨(R Z2266 u43 43),(R Z6802 u108 108),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3321,(R (R Z7689 u28 28) u98 98),Z3321,Z3321⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4846 u56 56) u120 120),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1654,(R (R Z5740 u56 56) u120 120),Z1654,Z1654⟩,⟨(R (R Z2480 u16 16) u64 64),Z6896,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3545,(R Z7844 u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3823,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z996 u28 28),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u117 Z1911 117),(R Z6138 u98 98),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2751 117),(R Z7150 u98 98),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4227,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1183,(R Z5374 u90 90),Z1183,Z1183⟩,⟨(R u57 Z2089 57),Z6682,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7518 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4642,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 Z1530 126),(R (R Z5640 u56 56) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2348,Z6832,Z2348,Z2348⟩,⟨Z3375,(R Z7723 u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),Z4883,(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1729,(R (R Z5776 u56 56) u120 120),Z1729,Z1729⟩,⟨(R u121 Z2548 121),Z6931,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3610⟩⟩,⟨⟨⟨Z182,Z3873,Z182,Z182⟩,⟨Z1077,Z5241,Z1077,Z1077⟩,⟨Z1960,Z6379,Z1960,Z1960⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7217 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R Z5406 u90 90),Z1235,Z1235⟩,⟨Z2151,Z6735,Z2151,Z2151⟩,⟨(R u126 Z3200 126),Z7559,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4708,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1581,Z5670,Z1581,Z1581⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z6852 u108 108),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3425,(R Z7761 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z847 65),(R Z5063 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1797,Z5837,Z1797,Z1797⟩,⟨(R Z2610 u98 98),Z6976,(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3665,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z5072 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R (R Z5844 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2620,(R Z6988 u108 108),Z2620,Z2620⟩⟩,⟨⟨(R Z191 u84 84),Z3878,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1088,Z5257,Z1088,Z1088⟩,⟨Z1974,(R Z6409 u28 28),Z1974,Z1974⟩,⟨(R u126 Z2818 126),(R Z7252 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4371,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2161,Z6743,Z2161,Z2161⟩,⟨(R u126 Z3205 126),(R Z7578 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4727 u56 56) u120 120),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u91 Z1586 91),Z5688,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2409,(R Z6860 u98 98),Z2409,Z2409⟩,⟨Z3434,(R (R Z7772 u98 98) u108 108),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3737,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R Z5132 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,Z5966,Z1833,Z1833⟩,⟨(R Z2661 u123 123),Z7042,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4039 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1125,Z5301,Z1125,Z1125⟩,⟨(R u71 Z2012 71),(R Z6502 u98 98),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2939 57),Z7338,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z456,(R (R Z4458 u56 56) u120 120),Z456,Z456⟩,⟨(R u91 Z1384 91),Z5541,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2253,Z6773,Z2253,Z2253⟩,⟨(R (R Z3260 u123 123) u125 125),(R (R Z7608 u98 98) u108 108),(R (R Z3260 u123 123) u125 125),(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R Z4792 u90 90),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1637,(R (R Z5714 u56 56) u120 120),Z1637,Z1637⟩,⟨(R u107 Z2440 107),Z6884,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3512,(R (R Z7813 u98 98) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z973,(R Z5166 u84 84),Z973,Z973⟩,⟨Z1871,Z6050,Z1871,Z1871⟩,⟨Z2694,(R Z7118 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u7 Z317 7),(R Z4182 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R Z5353 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2067,Z6594,Z2067,Z2067⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z7496,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z4562,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R Z1470 u30 30),(R (R Z5595 u56 56) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,(R Z6810 u98 98),Z2318,Z2318⟩,⟨Z3333,(R Z7695 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1672 1),Z5761,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2495 80),Z6905,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3564⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1050,(R Z5198 u90 90),Z1050,Z1050⟩,⟨Z1928,(R Z6194 u28 28),Z1928,Z1928⟩,⟨(R u117 Z2761 117),(R Z7163 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z334,Z4249,Z334,Z334⟩,⟨(R Z1205 u56 56),(R Z5380 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),Z6713,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3115,(R Z7526 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4662 u56 56) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5652,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u62 Z2362 62),Z6838,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,(R Z7736 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 Z803 80),(R (R Z4891 u56 56) u120 120),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1738,(R (R Z5786 u56 56) u120 120),Z1738,Z1738⟩,⟨Z2576,(R Z6955 u108 108),Z2576,Z2576⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z868,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z868,Z868⟩,⟨Z1821,Z5852,Z1821,Z1821⟩,⟨Z2632,(R Z6995 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1101 u30 30),Z5267,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1981 7),Z6422,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u53 53) u56 56),Z7273,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u1 Z398 1),Z4380,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5522,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6751,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R u126 Z3209 126),Z7586,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z4762 u84 84),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R u91 Z1591 91),Z5693,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2427 u43 43),(R Z6865 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3445,(R Z7787 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3755,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R Z5141 u84 84),Z917,Z917⟩,⟨Z1837,Z5986,Z1837,Z1837⟩,⟨Z2666,Z7082,Z2666,Z2666⟩⟩,⟨⟨(R u78 Z291 78),(R Z4123 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1129,(R (R Z5310 u56 56) u120 120),Z1129,Z1129⟩,⟨(R u71 Z2019 71),(R Z6519 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2943 57),(R Z7349 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z470,(R (R Z4502 u56 56) u120 120),Z470,Z470⟩,⟨(R (R u91 Z1392 91) u123 123),Z5549,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2257,Z6794,Z2257,Z2257⟩,⟨(R u126 Z3294 126),(R Z7619 u108 108),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z705,(R (R Z4823 u56 56) u120 120),Z705,Z705⟩,⟨(R u80 Z1642 80),Z5726,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u107 Z2446 107),Z6889,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,(R Z7823 u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R (R Z5175 u56 56) u84 84) u120 120),Z980,Z980⟩,⟨(R Z1895 u53 53),(R Z6062 u28 28),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2713 u120 120),Z7126,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4199,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R Z5362 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u120 120),(R Z6626 u98 98),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7510,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z4582,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1485,(R (R Z5614 u56 56) u120 120),Z1485,Z1485⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨Z3352,(R Z7705 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),Z4861,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z5767,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6919,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3570⟩⟩,⟨⟨⟨Z160,Z3860,Z160,Z160⟩,⟨(R u117 Z1056 117),(R Z5207 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1937,Z6350,Z1937,Z1937⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7168 u108 108),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4271 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5395 u90 90),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6720,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3123 u108 108),(R Z7535 u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z586,Z4686,Z586,Z586⟩,⟨Z1563,(R (R Z5660 u56 56) u120 120),Z1563,Z1563⟩,⟨(R u126 Z2382 126),(R (R Z6844 u28 28) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3412,(R (R (R Z7744 u28 28) u98 98) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z814 1),Z4897,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R (R Z5820 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2584,Z6965,Z2584,Z2584⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z879,(R Z5105 u84 84),Z879,Z879⟩,⟨Z1825,(R (R Z5860 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2643,Z7003,Z2643,Z2643⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3903 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1106,Z5276,Z1106,Z1106⟩,⟨(R u7 Z1990 7),Z6442,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2863 117),(R Z7283 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4399,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1368 91),Z5527,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u107 Z2228 107),Z6757,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3232 u64 64),(R Z7591 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4771,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1597 91),Z5700,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2431,Z6872,Z2431,Z2431⟩,⟨Z3498,(R Z7800 u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3759,Z35,Z35⟩,⟨Z940,(R Z5147 u84 84),Z940,Z940⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨Z2674,Z7090,Z2674,Z2674⟩⟩,⟨⟨(R u7 Z302 7),(R Z4144 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1139 7),(R Z5330 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z6542 u28 28),Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7372 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z481,Z4514,Z481,Z481⟩,⟨(R u91 Z1430 91),(R (R Z5569 u56 56) u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,⟨(R Z3315 u120 120),Z7641,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u7 Z722 7),Z4839,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1650,(R (R Z5735 u56 56) u120 120),Z1650,Z1650⟩,⟨(R Z2475 u64 64),(R Z6893 u98 98),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3530,Z7835,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z989,(R Z5181 u84 84),Z989,Z989⟩,⟨(R u117 Z1903 117),Z6118,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7146 u98 98),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4214,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2081 u120 120),Z6650,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3019 57),Z7515,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z550,Z4627,Z550,Z550⟩,⟨(R Z1497 u125 125),(R (R Z5635 u56 56) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2344 u125 125),Z6824,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3359,(R Z7714 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u80 Z791 80),Z4866,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1723,Z5772,Z1723,Z1723⟩,⟨(R u121 Z2542 121),Z6925,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3595⟩⟩,⟨⟨⟨Z164,Z3864,Z164,Z164⟩,⟨(R u117 Z1067 117),Z5234,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1952,(R Z6362 u28 28),Z1952,Z1952⟩,⟨(R u62 Z2789 62),Z7210,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4291 u90 90),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1232 u120 120),(R Z5401 u90 90),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2140,Z6726,Z2140,Z2140⟩,⟨(R u62 Z3181 62),Z7547,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z615,(R (R Z4698 u56 56) u120 120),Z615,Z615⟩,⟨(R Z1578 u27 27),Z5666,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6848 u98 98),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3420,(R Z7754 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5057 u84 84) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1793 107),(R (R Z5829 u56 56) u120 120),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2599,(R Z6972 u28 28),Z2599,Z2599⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨Z1829,(R (R Z5872 u56 56) u120 120),Z1829,Z1829⟩,⟨Z2652,Z7026,Z2652,Z2652⟩⟩,⟨⟨(R Z268 u14 14),Z4024,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1115,(R (R Z5295 u56 56) u120 120),Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R Z6478 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2868,Z7314,Z2868,Z2868⟩⟩,⟨⟨(R u65 Z431 65),Z4419,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1373 91),Z5535,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6766,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,⟨Z3245,(R Z7595 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4781 u56 56) u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5707,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2435,Z6877,Z2435,Z2435⟩,⟨Z3505,(R (R Z7808 u98 98) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z958 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1867 u98 98),Z6022,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2681,Z7102,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),(R Z4167 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z5339 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2055 u56 56),(R Z6562 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2953 121),Z7390,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4543 u56 56) u120 120),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1459,(R (R Z5578 u56 56) u120 120),Z1459,Z1459⟩,⟨(R Z2267 u43 43),Z6803,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3322,(R Z7690 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4847,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1659,Z5742,Z1659,Z1659⟩,⟨Z2482,(R Z6897 u108 108),Z2482,Z2482⟩,⟨Z3546,Z7846,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3824,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R (R (R Z5191 u56 56) u84 84) u120 120),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6154 u108 108),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2752 117),Z7153,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4228,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R Z5375 u90 90),Z1187,Z1187⟩,⟨(R u57 Z2093 57),(R Z6694 u108 108),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3092 u64 64),Z7519,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),Z4647,(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u126 Z1535 126),Z5642,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2351 62),Z6833,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,Z7725,Z3376,Z3376⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),Z4884,(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1732,Z5777,Z1732,Z1732⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6946,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3611⟩⟩,⟨⟨⟨Z185,Z3874,Z185,Z185⟩,⟨Z1079,(R (R Z5244 u56 56) u120 120),Z1079,Z1079⟩,⟨Z1966,Z6382,Z1966,Z1966⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7223 u108 108),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),(R Z5407 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2154,Z6737,Z2154,Z2154⟩,⟨(R u126 Z3201 126),(R Z7561 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u78 Z628 78),(R (R Z4722 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1582,Z5671,Z1582,Z1582⟩,⟨Z2401,(R Z6856 u98 98),Z2401,Z2401⟩,⟨Z3427,(R Z7762 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z849 65),(R Z5066 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u107 Z1799 107),Z5838,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2611 u98 98),(R Z6978 u108 108),(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3649⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36741 ok36741)
