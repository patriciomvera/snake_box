import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s34277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375473) (lf 90117) (lf 90117)) (node (lf 129205167022243) (lf 8265006121918684200988) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 7822338331533634011208) (lf 5302214727) (lf 5302214727)) (node (lf 7047258185) (lf 130851950936086) (lf 7047258185) (lf 7047258185))) (node (node (lf 647179) (lf 12214951990) (lf 647179) (lf 647179)) (node (lf 3959873587) (lf 8633913990591875072044) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907527) (lf 1117004865827897420) (lf 65427317907527) (lf 65427317907527)) (node (lf 13577312605488510992432) (lf 108863462883376) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 48929945346057) (lf 1106032) (lf 48929945346057) (lf 48929945346057)) (node (lf 106115624206496) (lf 8264979114614571089974) (lf 106115624206496) (lf 106115624206496)) (node (lf 14967005339) (lf 128658296356966) (lf 14967005339) (lf 14967005339)) (lf 17248821441)) (node (node (lf 53330676293661) (lf 1008922871206674456) (lf 53330676293661) (lf 53330676293661)) (node (lf 40136939708425) (lf 109963645616186) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772459235) (lf 118756383326216) (lf 15772459235) (lf 15772459235)) (lf 3309887))) (node (node (node (lf 873787397950750854) (lf 3187075) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 11879686315) (lf 8265060165114212745244) (lf 11879686315) (lf 11879686315)) (node (lf 13893214409) (lf 117661166649416) (lf 13893214409) (lf 13893214409)) (node (lf 61030076604459) (lf 91270202834976) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1695919) (lf 13422878792) (lf 1695919) (lf 1695919)) (node (lf 1531963) (lf 7896107278036934131756) (lf 1531963) (lf 1531963)) (node (lf 135804653068439) (lf 8634103163766457532500) (lf 135804653068439) (lf 135804653068439)) (node (lf 16510632146) (lf 127556100358206) (lf 16510632146) (lf 16510632146))) (node (node (lf 10671579283) (lf 10469212184) (lf 10671579283) (lf 10671579283)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 1810645) (lf 792721503199559712) (lf 1810645) (lf 1810645)) (lf 3244301)) (node (node (lf 8265006124671624773776) (lf 123152819290136) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 128107668906183) (lf 8634085135074296856634) (lf 128107668906183) (lf 128107668906183)) (node (lf 130307766132933) (lf 6493947545257412608012) (lf 130307766132933) (lf 130307766132933)) (lf 3293511))) (node (node (node (lf 79791760533807327459983364) (lf 136348502523928) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 117658213859356) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 136352864600136) (lf 5704933395) (lf 5704933395)) (node (lf 1941613) (lf 8781695102167609573408) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 14227767307) (lf 11879587985) (lf 11879587985)) (node (lf 4362575901) (lf 8486457131592242069548) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882121) (lf 123159664394326) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577650871) (lf 127558247841886) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537361549) (lf 963870381587218456) (lf 10537361549) (lf 10537361549)) (node (lf 125908377182403) (lf 8265105215404137693238) (lf 125908377182403) (lf 125908377182403)) (node (lf 15101321375) (lf 6124949611188743929864) (lf 15101321375) (lf 15101321375)) (lf 3522841)) (node (node (lf 1368103) (lf 6862963500321660567580) (lf 1368103) (lf 1368103)) (node (lf 12175328513094859710474) (lf 8486403099391829803072) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 131407277777095) (lf 96766418878476) (lf 131407277777095) (lf 131407277777095)) (lf 3490133))) (node (node (node (lf 42333143932933) (lf 918828887084204043) (lf 42333143932933) (lf 42333143932933)) (node (lf 7583703087) (lf 136349911810076) (lf 7583703087) (lf 7583703087)) (node (lf 12544308438262509879364) (lf 8634085144969901506636) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 15906480301) (lf 7969876236634862157862) (lf 15906480301) (lf 15906480301))) (node (node (lf 1237015) (lf 125353654616164) (lf 1237015) (lf 1237015)) (node (lf 864796144299327662) (lf 8486529189186280128556) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 119311441764553) (lf 126458870415456) (lf 119311441764553) (lf 119311441764553)) (lf 1007723)) (node (node (lf 6375596055) (lf 1053947873035026456) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768159698950) (lf 126456051843126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17248821471) (lf 6272640657369000624136) (lf 17248821471) (lf 17248821471)) (lf 3457321)) (node (node (lf 162734700625958) (lf 7896026204447548293148) (lf 162734700625958) (lf 162734700625958)) (node (lf 100344827939107644646129676) (lf 8486466149786613104704) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1908841) (lf 8191264172823892541452) (lf 1908841) (lf 1908841)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 8633913990596238000266) (lf 864776897878818844) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 7449731143) (lf 112163608428616) (lf 7449731143) (lf 7449731143)) (node (lf 8121032777) (lf 91269800181786) (lf 8121032777) (lf 8121032777))) (node (node (lf 1187975) (lf 12482723851) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 7379562415175108132908) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441748119) (lf 8412679184486756958292) (lf 119311441748119) (lf 119311441748119)) (node (lf 974947) (lf 130853695766576) (lf 974947) (lf 974947))) (node (node (lf 1261056276323049480) (lf 16643981323) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 140750441808032) (lf 837769593765707830) (lf 140750441808032) (lf 140750441808032)) (node (lf 122060556353690) (lf 1117021358502314090) (lf 122060556353690) (lf 122060556353690)) (lf 3350935)) (node (node (lf 87046200935750735069642768) (lf 116555749425176) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745221) (lf 112162668904506) (lf 57730333745221) (lf 57730333745221)) (node (lf 15504007363) (lf 7305766411889671651336) (lf 15504007363) (lf 15504007363)) (lf 3440961))) (node (node (node (lf 1105927) (lf 3441021) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 918820093407363100) (lf 11879686285) (lf 11879686285)) (node (lf 13758963857) (lf 8634103157169387765832) (lf 13758963857) (lf 13758963857)) (node (lf 131407546245347) (lf 104464342564896) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 1053954472319729740) (lf 2214731789) (lf 2214731789)) (node (lf 94905178124558541550665770) (lf 9150485875051465343020) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002144061571222) (lf 8634112170965712289876) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023543) (lf 122058944790596) (lf 2023543) (lf 2023543))) (node (node (lf 1286173) (lf 918828887084204056) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 8265060179407863906358) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305037) (lf 11141079078) (lf 15101305037) (lf 15101305037)) (lf 3162383)) (node (node (lf 2886000675) (lf 1053967664244621336) (lf 2886000675) (lf 2886000675)) (node (lf 15638012101) (lf 8634103149472806371386) (lf 15638012101) (lf 15638012101)) (node (lf 1062977070778040516) (lf 7969687071156861091852) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3195211))) (node (node (node (lf 13422895238) (lf 819740903148535836) (lf 13422895238) (lf 13422895238)) (node (lf 11879702699) (lf 1008892085954936860) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 8486457149184428113996) (lf 14295916691) (lf 14295916691)) (node (lf 7315742765) (lf 7305703377987562766374) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 1053959969609433174) (lf 1812127763) (lf 1812127763)) (node (lf 35738356244527) (lf 116559775957036) (lf 35738356244527) (lf 35738356244527)) (node (lf 66526963769429) (lf 125358687682646) (lf 66526963769429) (lf 66526963769429)) (node (lf 1693419988264583272) (lf 8191246189211708604484) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 121506840682637) (lf 918836583665713176) (lf 121506840682637) (lf 121506840682637)) (node (lf 125908377247941) (lf 9150548930943806783542) (lf 125908377247941) (lf 125908377247941)) (node (lf 1008928926440472734) (lf 7010393326728413020168) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277083)) (node (node (lf 100617059360931) (lf 7822194192156302082076) (lf 100617059360931) (lf 100617059360931)) (node (lf 13758980291) (lf 7822338327135587500096) (lf 13758980291) (lf 13758980291)) (node (lf 131407143526567) (lf 8560081960708442816524) (lf 131407143526567) (lf 131407143526567)) (lf 3277145))) (node (node (node (lf 81000834017446539126980612) (lf 1053936880133685292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 7822239236948668891180) (lf 62126769446957) (lf 62126769446957)) (node (lf 14564368595) (lf 8486529206778466173004) (lf 14564368595) (lf 14564368595)) (node (lf 62129856929871) (lf 8781650069469870669862) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 84023517438318590189256710) (lf 15301959780) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 860289795624386718) (lf 125355869110316) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 136903762043081) (lf 136354475212896) (lf 136903762043081) (lf 136903762043081)) (lf 1007677)) (node (node (lf 12819112095) (lf 918844280247222296) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 136351656640566) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709890961569) (lf 8560036922513145774088) (lf 123709890961569) (lf 123709890961569)) (lf 3375405)) (node (node (lf 58827831894059) (lf 100066027552796) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480331) (lf 8486511185782886891584) (lf 15906480331) (lf 15906480331)) (node (lf 7047274597) (lf 87970996813846) (lf 7047274597) (lf 7047274597)) (lf 3539301)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 33538124898317) (lf 7822320292945868685340) (lf 33538124898317) (lf 33538124898317)) (node (lf 1827023) (lf 8634031099575349706824) (lf 1827023) (lf 1827023)) (node (lf 136904835899593) (lf 7453250302382673575962) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1302667) (lf 963875882433953856) (lf 1302667) (lf 1302667)) (node (lf 135802505322663) (lf 8265006130714777223212) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804250415303) (lf 117661971955796) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007667) (lf 8191246178216592326704) (lf 1007667) (lf 1007667))) (node (node (lf 85231410240267290920763402) (lf 864776894657298456) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5033746499) (lf 7822284278442500816950) (lf 5033746499) (lf 5033746499)) (node (lf 1810525) (lf 675616918174089228) (lf 1810525) (lf 1810525)) (lf 3383707)) (node (node (lf 123708011454623) (lf 1026938369496236056) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098123534404) (lf 8634031091878768312378) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 8634112179769926238370) (lf 8781541966586139164680) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3547567))) (node (node (node (lf 581639) (lf 3383707) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 8486457122796149047324) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1008919579920498832) (lf 1035937872975020104) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 131407411962027) (lf 122056528871456) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 13691347020) (lf 3288604689) (lf 3288604689)) (node (lf 12752216234) (lf 8412634126500250615852) (lf 12752216234) (lf 12752216234)) (node (lf 1777753) (lf 1053958868554301524) (lf 1777753) (lf 1777753)) (node (lf 7986798679) (lf 118760544075846) (lf 7986798679) (lf 7986798679))) (node (node (lf 33537319477261) (lf 1026915279751708696) (lf 33537319477261) (lf 33537319477261)) (node (lf 97926090784102505085681668) (lf 7896161326730020814902) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832738461) (lf 11812167728) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 11476983971) (lf 126451354222616) (lf 11476983971) (lf 11476983971)) (node (lf 15638143177) (lf 126456320278586) (lf 15638143177) (lf 15638143177)) (node (lf 57731273252903) (lf 91268860657676) (lf 57731273252903) (lf 57731273252903)) (lf 3391821))) (node (node (node (lf 221195) (lf 1116978478823964700) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1026906484464451612) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 116561923440716) (lf 1728707) (lf 1728707)) (node (lf 7315693645) (lf 107763280150566) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403111059) (lf 14362402902) (lf 10403111059) (lf 10403111059)) (node (lf 96111964126363120197550110) (lf 9150548925446248644652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 66526426865689) (lf 14362214486) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303956299993) (lf 8560262135479863541828) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 2214846491) (lf 12482723864) (lf 2214846491) (lf 2214846491)) (node (lf 1026937276964839618) (lf 8634085132875273601078) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 12986944728738600517664) (lf 82472499068936) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178785)) (node (node (lf 1035923583015338118) (lf 8486276978811053899804) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15772278987) (lf 918839884616663104) (lf 15772278987) (lf 15772278987)) (node (lf 131407143297191) (lf 111060070252556) (lf 131407143297191) (lf 131407143297191)) (lf 3318163))) (node (node (node (lf 112711552966797) (lf 837769595577647158) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 819749697698054188) (lf 106114751783085) (lf 106114751783085)) (node (lf 14564368581) (lf 125358016593996) (lf 14564368581) (lf 14564368581)) (node (lf 131407411994799) (lf 7453277332776530870314) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 118209782210711) (lf 15436144742) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 1053936878321745964) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 136904298930377) (lf 126459138850916) (lf 136904298930377) (lf 136904298930377)) (lf 761917)) (node (node (lf 14966579355) (lf 1026930672914726936) (lf 14966579355) (lf 14966579355)) (node (lf 7896134315035445444742) (lf 8412580091001303466042) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 17248821409) (lf 8781415865796572561416) (lf 17248821409) (lf 17248821409)) (lf 3522861)) (node (node (lf 90068884532267569981440010) (lf 8633913981795782049820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832738501) (lf 8634103152771341254720) (lf 14832738501) (lf 14832738501)) (node (lf 66527500755017) (lf 93468555034646) (lf 66527500755017) (lf 66527500755017)) (lf 3457383)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786292748) (lf 900805694897848348) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040714443) (lf 8265105225299742343240) (lf 16040714443) (lf 16040714443)) (node (lf 1117020816129425608) (lf 104463939911706) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433735) (lf 12885426187) (lf 1433735) (lf 1433735)) (node (lf 135252682399910) (lf 864785693971841068) (lf 135252682399910) (lf 135252682399910)) (node (lf 122609976631447) (lf 1008922872280514644) (lf 122609976631447) (lf 122609976631447)) (node (lf 111830139851395718072385586) (lf 108864402407486) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671595675) (lf 1026906483658555416) (lf 10671595675) (lf 10671595675)) (node (lf 15235326147) (lf 105565330604086) (lf 15235326147) (lf 15235326147)) (node (lf 6241820749) (lf 972854493581082636) (lf 6241820749) (lf 6241820749)) (lf 3260681)) (node (node (lf 123708011454609) (lf 14362001432) (lf 123708011454609) (lf 123708011454609)) (node (lf 128106595147973) (lf 963872582355566650) (lf 128106595147973) (lf 128106595147973)) (node (lf 13134604255219359170628) (lf 82472767504396) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3162439))) (node (node (node (lf 1630343) (lf 116557292929048) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 8265105201110486532124) (lf 4228259887) (lf 4228259887)) (node (lf 123158994157712) (lf 9150639012831959007304) (lf 123158994157712) (lf 123158994157712)) (node (lf 1071986469458690218) (lf 8560172043696106668064) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1187981) (lf 1035944471588290644) (lf 1187981) (lf 1187981)) (node (lf 4362575931) (lf 112161729380396) (lf 4362575931) (lf 4362575931)) (node (lf 48934106603545) (lf 136353669906516) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130775) (lf 127556905664586) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736280076) (lf 11543085080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 117111478853827) (lf 8634031089679745056822) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913153249393488019486) (lf 13154345028) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3227927)) (node (node (lf 15369347235) (lf 136347495825432) (lf 15369347235) (lf 15369347235)) (node (lf 8560262138234951729288) (lf 7822320312737077985344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 131407277777123) (lf 93467883945996) (lf 131407277777123) (lf 131407277777123)) (lf 3375445))) (node (node (node (lf 1269899) (lf 819749693805658123) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 1053928082228723740) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 9150548943038434689100) (lf 51132995625029) (lf 51132995625029)) (node (lf 15906726093) (lf 122056931524646) (lf 15906726093) (lf 15906726093))) (node (node (lf 14295474323) (lf 15033491552) (lf 14295474323) (lf 14295474323)) (node (lf 106115691372719) (lf 8634085127377715462188) (lf 106115691372719) (lf 106115691372719)) (node (lf 66526426767385) (lf 1026943867859796064) (lf 66526426767385) (lf 66526426767385)) (node (lf 140754200477928) (lf 8781650087062056714310) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 2080595991) (lf 963875879145439256) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 8634103147273783115830) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025212065) (lf 84671522357256) (lf 123710025212065) (lf 123710025212065)) (lf 3211559)) (node (node (lf 3288653833) (lf 94568469331996) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 954868681635692608) (lf 42336231399437) (lf 42336231399437)) (node (lf 8781695141208057757862) (lf 7453367388276404027404) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3490145))) (node (node (node (lf 918828892453707914) (lf 1035927978913873974) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 97318457409680) (lf 7527109346167288709164) (lf 97318457409680) (lf 97318457409680)) (node (lf 52232775721031) (lf 126457528238156) (lf 52232775721031) (lf 52232775721031)) (node (lf 131407344681134) (lf 130853293113386) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 963870386419851398) (lf 1117021359777448042) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 106115691323553) (lf 11543642156) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117012018962530504) (lf 1117018059967430756) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 1941725)) (node (node (lf 1318945) (lf 954875276826345496) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 105565599039546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181475939) (lf 104462731952136) (lf 7181475939) (lf 7181475939)) (lf 3359035)) (node (node (lf 129204227498147) (lf 7379562406379015110684) (lf 129204227498147) (lf 129204227498147)) (node (lf 15906480269) (lf 128655746220096) (lf 15906480269) (lf 15906480269)) (node (lf 62129454227529) (lf 108861718052886) (lf 62129454227529) (lf 62129454227529)) (lf 3457387))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 6862972516324592599178) (lf 8412580074508629049372) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8265060189303468556360) (lf 6375989323) (lf 6375989323)) (node (lf 66528037642313) (lf 7305766419586253045782) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 647199) (lf 102263910432826) (lf 647199) (lf 647199)) (node (lf 1499191) (lf 837764096207568940) (lf 1499191) (lf 1499191)) (node (lf 52232641372183) (lf 13691125836) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792662171696) (lf 118759067680816) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 48930482233353) (lf 917515) (lf 48930482233353) (lf 48930482233353)) (node (lf 140750441922736) (lf 8412553067204515938358) (lf 140750441922736) (lf 140750441922736)) (node (lf 14966939803) (lf 1117019159479058534) (lf 14966939803) (lf 14966939803)) (lf 141303889002688)) (node (node (lf 35736342700049) (lf 1026937269984591896) (lf 35736342700049) (lf 35736342700049)) (node (lf 57730333745223) (lf 7822338323837052616762) (lf 57730333745223) (lf 57730333745223)) (node (lf 15369789635) (lf 122054918258696) (lf 15369789635) (lf 15369789635)) (lf 3350935))) (node (node (node (lf 872488965) (lf 3219847) (lf 872488965) (lf 872488965)) (node (lf 11611234445) (lf 8412634117704157593628) (lf 11611234445) (lf 11611234445)) (node (lf 15101190349) (lf 9150593976835685220424) (lf 15101190349) (lf 15101190349)) (node (lf 109412288176133265261609034) (lf 8560036935707285307424) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 7600842271574581133446) (lf 13422362635) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638576115755) (lf 8265042159511796252716) (lf 34638576115755) (lf 34638576115755)) (node (lf 135804116066455) (lf 1026937270790029396) (lf 135804116066455) (lf 135804116066455)) (node (lf 991349) (lf 130854635290686) (lf 991349) (lf 991349))) (node (node (lf 12550660251) (lf 819749693805658136) (lf 12550660251) (lf 12550660251)) (node (lf 15235375299) (lf 109963377180726) (lf 15235375299) (lf 15235375299)) (node (lf 1810637) (lf 792721503602212896) (lf 1810637) (lf 1810637)) (lf 3260685)) (node (node (lf 1008911880453079184) (lf 1117015860944044056) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 119310502125705) (lf 1008908578629353530) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906709733) (lf 7231817308207136849932) (lf 15906709733) (lf 15906709733)) (lf 3342663))) (node (node (node (lf 9664798854) (lf 196615) (lf 9664798854) (lf 9664798854)) (node (lf 4228243495) (lf 8412724189696705167388) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 7896161338824648720460) (lf 14430150867) (lf 14430150867)) (node (lf 7584194667) (lf 6494019617145101828134) (lf 7584194667) (lf 7584194667))) (node (node (lf 1319057) (lf 1026938371845161046) (lf 1319057) (lf 1319057)) (node (lf 4094009373) (lf 8634031084182186917932) (lf 4094009373) (lf 4094009373)) (node (lf 48934106505241) (lf 8634103164865969160278) (lf 48934106505241) (lf 48934106505241)) (node (lf 1117028512710705334) (lf 130856782774366) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 14832345243) (lf 1026920777309929496) (lf 14832345243) (lf 14832345243)) (node (lf 117111747322053) (lf 8412679167994082541622) (lf 117111747322053) (lf 117111747322053)) (node (lf 123710025162959) (lf 6272523563778688778248) (lf 123710025162959) (lf 123710025162959)) (lf 3162395)) (node (node (lf 3691372583) (lf 7084324429206577840156) (lf 3691372583) (lf 3691372583)) (node (lf 113813212455107) (lf 900825486107148352) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407277777063) (lf 7231916387398939181068) (lf 131407277777063) (lf 131407277777063)) (lf 3539285))) (node (node (node (lf 42334217805837) (lf 954857688062918700) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446959) (lf 6863008545114027376684) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262711230532) (lf 1008918474234003532) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1067481769849749676) (lf 8191246172719034187814) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 30238650343447) (lf 1117018061242564708) (lf 30238650343447) (lf 30238650343447)) (node (lf 864796144299327646) (lf 8634103141776224976940) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 136903762043093) (lf 1053965465624068192) (lf 136903762043093) (lf 136903762043093)) (lf 1007675)) (node (node (lf 6375858207) (lf 105560632983576) (lf 6375858207) (lf 6375858207)) (node (lf 113812943986883) (lf 1053942375879884854) (lf 113812943986883) (lf 113812943986883)) (node (lf 15101321377) (lf 91268592222216) (lf 15101321377) (lf 15101321377)) (lf 3522857)) (node (node (lf 162734700625928) (lf 8264961085922410414108) (lf 162734700625928) (lf 162734700625928)) (node (lf 12249124504285601103884) (lf 963875880890449984) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 62129454243941) (lf 8560199054298754662412) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359091) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913991695749628042) (lf 9150449837458353291292) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449862223) (lf 7896161336625625464904) (lf 7449862223) (lf 7449862223)) (node (lf 136904835916005) (lf 93468823470106) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1302673) (lf 12483387450) (lf 1302673) (lf 1302673)) (node (lf 11437512784544503578646) (lf 7527136367765052981292) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610110881991) (lf 8634040113371674230868) (lf 122610110881991) (lf 122610110881991)) (node (lf 974931) (lf 7305793455477668479024) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 16644137080) (lf 1269787) (lf 1269787)) (node (lf 1597507) (lf 102266795671606) (lf 1597507) (lf 1597507)) (node (lf 122060556288154) (lf 15704391786) (lf 122060556288154) (lf 122060556288154)) (lf 3482023)) (node (node (lf 87046201075363972919820304) (lf 1117009263874179096) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 8265096210403906191418) (lf 48933166948361) (lf 48933166948361)) (node (lf 15504007331) (lf 7453340364479616499720) (lf 15504007331) (lf 15504007331)) (lf 3473729))) (node (node (node (lf 73735) (lf 3473789) (lf 73735) (lf 73735)) (node (lf 15906250925) (lf 112160655638556) (lf 15906250925) (lf 15906250925)) (node (lf 15101173905) (lf 1026930673720262728) (lf 15101173905) (lf 15101173905)) (node (lf 131407546245323) (lf 107762877497376) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 1117004867103031372) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665754) (lf 109962706092076) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076770979996205891734) (lf 1035944470044786772) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147495) (lf 127556503011396) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236557) (lf 954857684640038936) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505183301) (lf 8412634131997808754742) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101304989) (lf 1044926381270302758) (lf 15101304989) (lf 15101304989)) (lf 3211535)) (node (node (lf 1368227) (lf 125351842578456) (lf 1368227) (lf 1368227)) (node (lf 13490495625) (lf 1026922977138868282) (lf 13490495625) (lf 13490495625)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 109960827576454) (lf 954848892238331932) (lf 109960827576454) (lf 109960827576454)) (node (lf 11879702695) (lf 123155772080156) (lf 11879702695) (lf 11879702695)) (node (lf 1761491) (lf 8634031101774372962380) (lf 1761491) (lf 1761491)) (node (lf 7584194661) (lf 8560081975002093977638) (lf 7584194661) (lf 7584194661))) (node (node (lf 1237139) (lf 1053959967663112203) (lf 1237139) (lf 1237139)) (node (lf 35738356244511) (lf 8265105209906579554348) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332287332377) (lf 126458199326806) (lf 53332287332377) (lf 53332287332377)) (node (lf 1693419988264583256) (lf 8560181070686570725444) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14832345229) (lf 954865381221548056) (lf 14832345229) (lf 14832345229)) (node (lf 954875284611965122) (lf 117659958689846) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1843297) (lf 7231754255613330292744) (lf 1843297) (lf 1843297)) (lf 3391773)) (node (node (lf 127005875298467) (lf 7895981168451274506268) (lf 127005875298467) (lf 127005875298467)) (node (lf 129206375243971) (lf 7896125303430559924288) (lf 129206375243971) (lf 129206375243971)) (node (lf 127008828350631) (lf 104463000387596) (lf 127008828350631) (lf 127008828350631)) (lf 3342681))) (node (node (node (lf 95118293082253) (lf 94567329038380) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583834161) (lf 8264961094718503436332) (lf 7583834161) (lf 7583834161)) (node (lf 14295916741) (lf 8634103159368411021388) (lf 14295916741) (lf 14295916741)) (node (lf 62129856929839) (lf 96768432144426) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84023517546408279781031942) (lf 1053968765970890854) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 8634112148975479734316) (lf 1581121) (lf 1581121)) (node (lf 123709622493385) (lf 8634112179761805312100) (lf 123709622493385) (lf 123709622493385)) (lf 958557)) (node (node (lf 14966595743) (lf 954873077803057176) (lf 14966595743) (lf 14966595743)) (node (lf 127008023060679) (lf 7379562422871689527354) (lf 127008023060679) (lf 127008023060679)) (node (lf 15101304993) (lf 93467615510536) (lf 15101304993) (lf 15101304993)) (lf 3391789)) (node (node (lf 58827831861283) (lf 7084387479601361141788) (lf 58827831861283) (lf 58827831861283)) (node (lf 13758980237) (lf 8634085138372831739968) (lf 13758980237) (lf 13758980237)) (node (lf 66528037642343) (lf 8560009908611962896406) (lf 66528037642343) (lf 66528037642343)) (lf 3359079)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 7896107269240841109532) (lf 33538393350157) (lf 33538393350157)) (node (lf 1958095) (lf 954873079682203720) (lf 1958095) (lf 1958095)) (node (lf 1117020816129425608) (lf 7969759136447480545306) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1433739) (lf 1035933476740448320) (lf 1433739) (lf 1433739)) (node (lf 135802505322647) (lf 8412580083304722071596) (lf 135802505322647) (lf 135802505322647)) (node (lf 119311441649815) (lf 8412724220483030745172) (lf 119311441649815) (lf 119311441649815)) (node (lf 811091) (lf 8191327243009885143088) (lf 811091) (lf 811091))) (node (node (lf 10404098780955983101962) (lf 900805692213133336) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 6510321749) (lf 792710508485935116) (lf 6510321749) (lf 6510321749)) (lf 3178761)) (node (node (lf 106113677893777) (lf 1053959967663112216) (lf 106113677893777) (lf 106113677893777)) (node (lf 12101532535098123517960) (lf 954865383100809274) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 1876069) (lf 8560262102494514708488) (lf 1876069) (lf 1876069)) (lf 3178821))) (node (node (node (lf 1122439) (lf 136348770959367) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 8634031075386093895708) (lf 1433647) (lf 1433647)) (node (lf 113263389507728) (lf 9150620998433449492552) (lf 113263389507728) (lf 113263389507728)) (node (lf 131407411765419) (lf 127554087092256) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 9731940489) (lf 963886877550231636) (lf 9731940489) (lf 9731940489)) (node (lf 12752216218) (lf 8633995055385167888428) (lf 12752216218) (lf 12752216218)) (node (lf 53332287348821) (lf 128657088397396) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986798647) (lf 122059079008326) (lf 7986798647) (lf 7986798647))) (node (node (lf 51129505521677) (lf 1053936877918584856) (lf 51129505521677) (lf 51129505521677)) (node (lf 97926681079912863791333380) (lf 8265096208204882935862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 855780694075883568) (lf 1826911) (lf 1826911)) (lf 3326223)) (node (node (lf 15235080355) (lf 15435874328) (lf 15235080355) (lf 15235080355)) (node (lf 14564270217) (lf 128655343566906) (lf 14564270217) (lf 14564270217)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231)) (lf 3457357))) (node (node (node (lf 352267) (lf 10469212167) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 125354795368476) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 8265105227498765598796) (lf 1728659) (lf 1728659)) (node (lf 7315693613) (lf 108862791794726) (lf 7315693613) (lf 7315693613))) (node (node (lf 14161207443) (lf 14362001419) (lf 14161207443) (lf 14161207443)) (node (lf 106115691405495) (lf 117659287601196) (lf 106115691405495) (lf 106115691405495)) (node (lf 66526963769417) (lf 136353804124246) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775456473) (lf 8191327255104513048646) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 2214846487) (lf 900825483422728216) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276964864197) (lf 1008906379606097974) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1585320401323098144) (lf 7010438362724686807048) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3211553)) (node (node (lf 1035927981061849222) (lf 8633850931400998748188) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15772246211) (lf 9150503900445091135552) (lf 15772246211) (lf 15772246211)) (node (lf 135805189808295) (lf 118756651761676) (lf 135805189808295) (lf 135805189808295)) (lf 3342687))) (node (node (node (lf 774704907479523466) (lf 918834388602028086) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751766673) (lf 100067101294636) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804037) (lf 8634112166567665778764) (lf 14832804037) (lf 14832804037)) (node (lf 131407344877774) (lf 108863060230186) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 819742003734659206) (lf 15435874315) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702560) (lf 9150638997438796218412) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9150593986187843240136) (lf 1053967664647323748) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 14020074998952721350716)) (node (node (lf 12819095703) (lf 109958679560216) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 8486367067296275890234) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9445746397716005191840) (lf 96766150443016) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3359031)) (node (node (lf 102816082665643) (lf 837755300114546716) (lf 102816082665643) (lf 102816082665643)) (node (lf 15906480325) (lf 1026926275673751616) (lf 15906480325) (lf 15906480325)) (node (lf 8121032807) (lf 96767089967126) (lf 8121032807) (lf 8121032807)) (lf 3359083)))) (node (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 90673421238059478307651596) (lf 9150485866255372320796) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966972615) (lf 8634040106774604464200) (lf 14966972615) (lf 14966972615)) (node (lf 136355080093896) (lf 111061009776666) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695879) (lf 12886040640) (lf 1695879) (lf 1695879)) (node (lf 135252682399894) (lf 9150449846254446313516) (lf 135252682399894) (lf 135252682399894)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023651) (lf 111063425695806) (lf 2023651) (lf 2023651))) (node (node (lf 102814874558611) (lf 1035913683047514136) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 7896107283534492270646) (lf 13624729795) (lf 13624729795)) (node (lf 6241820701) (lf 999876091345354764) (lf 6241820701) (lf 6241820701)) (lf 3326217)) (node (node (lf 864779649745649808) (lf 1026943867054456856) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564270279) (lf 117660227125306) (lf 14564270279) (lf 14564270279)) (node (lf 13134604257418583777348) (lf 7453160222693544607756) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3211591))) (node (node (node (lf 1122313) (lf 117656804573208) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 8412679153700431380508) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 128656283091016) (lf 1728595) (lf 1728595)) (node (lf 1071986469458493610) (lf 8191246169420499304480) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715081) (lf 1053958870366240852) (lf 10805715081) (lf 10805715081)) (node (lf 4094124077) (lf 7896161321232462676012) (lf 4094124077) (lf 4094124077)) (node (lf 53332287348809) (lf 8412724221582542372950) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130743) (lf 122060286967896) (lf 16712130743) (lf 16712130743))) (node (node (lf 10478164998020038606860) (lf 864791188308672536) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 125907571876035) (lf 954863184077553718) (lf 125907571876035) (lf 125907571876035)) (node (lf 1576312102153994270) (lf 14496473176) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3277079)) (node (node (lf 1876131) (lf 917528) (lf 1876131) (lf 1876131)) (node (lf 1663051) (lf 7896107289032050409536) (lf 1663051) (lf 1663051)) (node (lf 128108608643271) (lf 7305676342096147333132) (lf 128108608643271) (lf 128108608643271)) (lf 3391829))) (node (node (node (lf 1400971) (lf 837764098019508268) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 128653330300956) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726248130400632900) (lf 117661435084876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 15906726061) (lf 127554489745446) (lf 15906726061) (lf 15906726061))) (node (node (lf 1745043) (lf 15033171979) (lf 1745043) (lf 1745043)) (node (lf 106115691372703) (lf 1008900882047959084) (lf 106115691372703) (lf 106115691372703)) (node (lf 103971162662587912732344344) (lf 9150612004428334268512) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140754200477912) (lf 8781695132953935151192) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 4228112411) (lf 1008911876090232856) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 1026920778115612726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321433) (lf 7010456377123196321800) (lf 15101321433) (lf 15101321433)) (lf 3309863)) (node (node (lf 7046832167) (lf 6863008536317934354460) (lf 7046832167) (lf 7046832167)) (node (lf 51132458639373) (lf 116561118134336) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076843046387410583718) (lf 7969876222341210996748) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 139275) (lf 1116992772475125814) (lf 139275) (lf 139275)) (node (lf 864788446912544912) (lf 7822257251347178405932) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 1053954470507790412) (lf 52232775720983) (lf 52232775720983)) (node (lf 131407076245678) (lf 7969876238833885413418) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7896026205551422750854) (lf 15704342539) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 141300197744817) (lf 136350985551916) (lf 141300197744817) (lf 141300197744817)) (node (lf 1117015867454570696) (lf 15301738596) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 17181802716)) (node (node (lf 35736342749209) (lf 963882476215304216) (lf 35736342749209) (lf 35736342749209)) (node (lf 1646665) (lf 8265042167208377647162) (lf 1646665) (lf 1646665)) (node (lf 6778806307) (lf 107761266884616) (lf 6778806307) (lf 6778806307)) (lf 3391803)) (node (node (lf 129205167038635) (lf 7527136358968959959068) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886822541) (lf 1116998268758130752) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584161893) (lf 118757322850326) (lf 7584161893) (lf 7584161893)) (lf 3506539))))) (node (node (node (node (node (lf 548875) (lf 3441009) (lf 548875) (lf 548875)) (node (lf 8633859947400709554314) (lf 8486367050803601473564) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8633995070778330677320) (lf 7449731147) (lf 7449731147)) (node (lf 8121098345) (lf 7969876227838769135638) (lf 8121098345) (lf 8121098345))) (node (node (lf 81605370723245044590002182) (lf 1116994971498381370) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 30239992635415) (lf 9150422824656682041388) (lf 30239992635415) (lf 30239992635415)) (node (lf 103367511405016791359471638) (lf 136353133035596) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1657386792527921200) (lf 122057602613296) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1261056276323049494) (lf 1138800) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 140750441922720) (lf 8486340043499488362550) (lf 140750441922720) (lf 140750441922720)) (node (lf 14161633435) (lf 15435956326) (lf 14161633435) (lf 14161633435)) (lf 3195139)) (node (node (lf 53330676293657) (lf 1035944469373550616) (lf 53330676293657) (lf 53330676293657)) (node (lf 48933166964745) (lf 8265060181606887161914) (lf 48933166964745) (lf 48933166964745)) (node (lf 15369789603) (lf 127552476479496) (lf 15369789603) (lf 15369789603)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 15906218155) (lf 8486421093999130017820) (lf 15906218155) (lf 15906218155)) (node (lf 15101190345) (lf 123158724870216) (lf 15101190345) (lf 15101190345)) (node (lf 109412288176133265261609002) (lf 96767761055776) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1187857) (lf 13422911560) (lf 1187857) (lf 1187857)) (node (lf 34638576115739) (lf 8412616112101741101100) (lf 34638576115739) (lf 34638576115739)) (node (lf 9076798002144061571270) (lf 9150611997831264501844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 958565) (lf 108864805060676) (lf 958565) (lf 958565))) (node (node (lf 12550627475) (lf 864785690750451736) (lf 12550627475) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 7822338321638029361206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1810589) (lf 792724802137096230) (lf 1810589) (lf 1810589)) (lf 3293453)) (node (node (lf 1008911880453062800) (lf 15033171992) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 128106595147913) (lf 9150593969139103825978) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 7305604284502109274124) (lf 15638241477) (lf 15638241477)) (lf 3408201))) (node (node (node (lf 109960827576454) (lf 1105944) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449468967) (lf 8486511165991677591580) (lf 7449468967) (lf 7449468967)) (node (lf 1745107) (lf 8265096220299510841420) (lf 1745107) (lf 1745107)) (node (lf 7315742821) (lf 93469628776486) (lf 7315742821) (lf 7315742821))) (node (node (lf 1450129) (lf 1026938369496236043) (lf 1450129) (lf 1450129)) (node (lf 1564735) (lf 954857686519414828) (lf 1564735) (lf 1564735)) (node (lf 66526426882073) (lf 1026938370301657174) (lf 66526426882073) (lf 66526426882073)) (node (lf 2039929) (lf 130857453863016) (lf 2039929) (lf 2039929))) (node (node (lf 10805813389) (lf 1116992771199516696) (lf 10805813389) (lf 10805813389)) (node (lf 125907840344261) (lf 8634040096878999814198) (lf 125907840344261) (lf 125907840344261)) (node (lf 14967038159) (lf 6493884492663606050824) (lf 14967038159) (lf 14967038159)) (lf 3195163)) (node (node (lf 6912663591) (lf 7379472334386467536924) (lf 6912663591) (lf 6912663591)) (node (lf 13893214411) (lf 9150485886046581620800) (lf 13893214411) (lf 13893214411)) (node (lf 135805324288199) (lf 7305703363693911605260) (lf 135805324288199) (lf 135805324288199)) (lf 3359063))) (node (node (node (lf 80999653353768227677749252) (lf 963864887317676076) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362477613) (lf 7084369473998944649260) (lf 4362477613) (lf 4362477613)) (node (lf 121510599237843) (lf 9150593979034708475980) (lf 121510599237843) (lf 121510599237843)) (node (lf 1957999) (lf 8191327237512327004198) (lf 1957999) (lf 1957999))) (node (node (lf 47830836387863) (lf 15301640199) (lf 47830836387863) (lf 47830836387863)) (node (lf 864796144299262110) (lf 1026915280557473836) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123709622509769) (lf 128657893703776) (lf 123709622509769) (lf 123709622509769)) (lf 1007725)) (node (node (lf 10805829787) (lf 1116998268757737496) (lf 10805829787) (lf 10805829787)) (node (lf 118210990497987) (lf 128655075131446) (lf 118210990497987) (lf 118210990497987)) (node (lf 141302345490593) (lf 7010510420318724866056) (lf 141302345490593) (lf 141302345490593)) (lf 3195179)) (node (node (lf 1400875) (lf 8412535038512355262492) (lf 1400875) (lf 1400875)) (node (lf 13758980293) (lf 117660629778496) (lf 13758980293) (lf 13758980293)) (node (lf 66527500755045) (lf 6272586621870053474326) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)))) (node (node (node (node (lf 1138823) (lf 3391859) (lf 1138823) (lf 1138823)) (node (lf 1417261) (lf 105563585773596) (lf 1417261) (lf 1417261)) (node (lf 1695947) (lf 8265096218100487585864) (lf 1695947) (lf 1695947)) (node (lf 128108608659657) (lf 7231889373497756303386) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1433745) (lf 900825483422728203) (lf 1433745) (lf 1433745)) (node (lf 11437512780695877238806) (lf 7822284272944942678060) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135804653084887) (lf 963886876006727764) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007715) (lf 7969876242132420296752) (lf 1007715) (lf 1007715))) (node (node (lf 32437673631771) (lf 774704900767711256) (lf 32437673631771) (lf 32437673631771)) (node (lf 4765294659) (lf 7379562420672666271798) (lf 4765294659) (lf 4765294659)) (node (lf 120960373571738) (lf 136355146301546) (lf 120960373571738) (lf 120960373571738)) (lf 3514795)) (node (node (lf 106113677910173) (lf 14227767320) (lf 106113677910173) (lf 106113677910173)) (node (lf 57729259970569) (lf 8412670162993851039802) (lf 57729259970569) (lf 57729259970569)) (node (lf 15772442819) (lf 7969876220142187741192) (lf 15772442819) (lf 15772442819)) (lf 3506497))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 8265096193911231774748) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101141137) (lf 9150611991234194735176) (lf 15101141137) (lf 15101141137)) (node (lf 130307900137643) (lf 108862389141536) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 13691314252) (lf 2214731785) (lf 2214731785)) (node (lf 94905178115550791936065562) (lf 7822338316140471222316) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9076798002144061472918) (lf 9150621005030519259220) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121147479) (lf 130855037943876) (lf 8121147479) (lf 8121147479))) (node (node (lf 51129505521691) (lf 963864884028997656) (lf 51129505521691) (lf 51129505521691)) (node (lf 55531042054213) (lf 8486421108292781178934) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 11409465386) (lf 14832804045) (lf 14832804045)) (lf 3244303)) (node (node (lf 1400995) (lf 1117018059967332376) (lf 1400995) (lf 1400995)) (node (lf 128107668906181) (lf 125356808634426) (lf 128107668906181) (lf 128107668906181)) (node (lf 61029942616135) (lf 8560009903114404757516) (lf 61029942616135) (lf 61029942616135)) (lf 3342667))) (node (node (node (lf 1138699) (lf 963856091224653852) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 954875278705459276) (lf 14430134467) (lf 14430134467)) (node (lf 7584194637) (lf 8781442903887011250214) (lf 7584194637) (lf 7584194637))) (node (node (lf 1269907) (lf 117656804786262) (lf 1269907) (lf 1269907)) (node (lf 35738356211743) (lf 8412679162496524402732) (lf 35738356211743) (lf 35738356211743)) (node (lf 66526426865737) (lf 1053959968065929302) (lf 66526426865737) (lf 66526426865737)) (node (lf 1693419988130267224) (lf 7969903274725300846660) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 990879889489084556) (lf 1008908577555300376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1026932878649893058) (lf 8412724203990356328502) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 53332690018337) (lf 7453115184498247565320) (lf 53332690018337) (lf 53332690018337)) (lf 3440925)) (node (node (lf 127005875364007) (lf 8264916049926136627228) (lf 127005875364007) (lf 127005875364007)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 135805726941383) (lf 107761535320076) (lf 135805726941383) (lf 135805726941383)) (lf 3244383))) (node (node (node (lf 112710479126669) (lf 1116987274916986924) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703057) (lf 8412535047308448284716) (lf 7583703057) (lf 7583703057)) (node (lf 121510599237829) (lf 1026932872743518284) (lf 121510599237829) (lf 121510599237829)) (node (lf 13503516619794991923246) (lf 7010555475006696325162) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 100615985488019) (lf 126453166243942) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356162593) (lf 1035922479812231212) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904298930389) (lf 1035953266137808996) (lf 136904298930389) (lf 136904298930389)) (lf 893021)) (node (node (lf 10671579287) (lf 963880277192015896) (lf 10671579287) (lf 10671579287)) (node (lf 127008023044291) (lf 7527136375461634375738) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248821465) (lf 7010528434717234380808) (lf 17248821465) (lf 17248821465)) (lf 3440941)) (node (node (lf 90067113590792198824411146) (lf 7379535384781250838556) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871749) (lf 1008911877164236864) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129454243913) (lf 91269531746326) (lf 62129454243913) (lf 62129454243913)) (lf 3408231)))) (node (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 11068316686594672508940) (lf 8265042150715703230492) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13893198023) (lf 9150539933640156676168) (lf 13893198023) (lf 13893198023)) (node (lf 136355080093924) (lf 8781415875692177211418) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1695883) (lf 1116998270033264704) (lf 1695883) (lf 1695883)) (node (lf 135801968320663) (lf 8486367059599694495788) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804250415255) (lf 8486511196778003169364) (lf 135804250415255) (lf 135804250415255)) (node (lf 811059) (lf 8781695110963702595632) (lf 811059) (lf 811059))) (node (node (lf 10404224882845061103626) (lf 918820090991050776) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 13624713411) (lf 8265006136212335362102) (lf 13624713411) (lf 13624713411)) (node (lf 6510321741) (lf 882782501033508876) (lf 6510321741) (lf 6510321741)) (lf 3211529)) (node (node (lf 123705863938193) (lf 117655261069336) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490512069) (lf 9150539925943575281722) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280644) (lf 5682272791614206427148) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3195205))) (node (node (node (lf 1237127) (lf 94560952975371) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 954848890426392604) (lf 3288719403) (lf 3288719403)) (node (lf 123159128408208) (lf 126457259802696) (lf 123159128408208) (lf 123159128408208)) (node (lf 129207851638955) (lf 130852622024736) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 10805715085) (lf 1026937272333533268) (lf 10805715085) (lf 10805715085)) (node (lf 104466155389082) (lf 918828889500385324) (lf 104466155389082) (lf 104466155389082)) (node (lf 48934106603593) (lf 1117009263874408532) (lf 48934106603593) (lf 48934106603593)) (node (lf 7986667575) (lf 127556637229126) (lf 7986667575) (lf 7986667575))) (node (node (lf 10478020867438799962124) (lf 94565516541976) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681115941660810297348) (lf 8412670160794827784246) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690001999) (lf 1044931878828441648) (lf 53332690001999) (lf 53332690001999)) (lf 3162391)) (node (node (lf 15235113123) (lf 128650377510936) (lf 15235113123) (lf 15235113123)) (node (lf 15638012041) (lf 12483166266) (lf 15638012041) (lf 15638012041)) (node (lf 108203214782563847118798918) (lf 8560036924712169029644) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3490125))) (node (node (node (lf 614411) (lf 10470088732) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 1035913683719208988) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8412679180088710447180) (lf 1744981) (lf 1744981)) (node (lf 7315497005) (lf 111061815083046) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161240211) (lf 14362435670) (lf 14161240211) (lf 14161240211)) (node (lf 106115691405487) (lf 8412724198492798189612) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332287234073) (lf 8486529217773582450784) (lf 53332287234073) (lf 53332287234073)) (node (lf 141303956185305) (lf 8560262136579375169606) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228128799) (lf 918839882200645656) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 123157516910646) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 7305586267904576503816) (lf 123710025212121) (lf 123710025212121)) (lf 3244321)) (node (node (lf 1035927981531652230) (lf 774704905331245084) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8634004080183119200394) (lf 112163071557696) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9076870068535266394310) (lf 127552744914956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408225))) (node (node (node (lf 918820095555379338) (lf 954863185621057590) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 864788446912544912) (lf 7084387488397454164012) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217476) (lf 1035940071998275660) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 131407344877742) (lf 118758665027626) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963857191810515078) (lf 15436177510) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047604256) (lf 128654404042796) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008925627905638600) (lf 9150639028225121796196) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 2105581)) (node (node (lf 14966579351) (lf 1117002666804314136) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 864793390553235514) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859683) (lf 7010555456314998652936) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 129204361732267) (lf 9150422815860589019164) (lf 129204361732267) (lf 129204361732267)) (node (lf 13758931085) (lf 125357211287616) (lf 13758931085) (lf 13758931085)) (node (lf 7047274569) (lf 104463671476246) (lf 7047274569) (lf 7047274569)) (lf 3391851)))) (node (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 11068532865973856059404) (lf 109961632350236) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16040714439) (lf 963880278936961096) (lf 16040714439) (lf 16040714439)) (node (lf 136355080077512) (lf 118757591285786) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1433759) (lf 918844280247222283) (lf 1433759) (lf 1433759)) (node (lf 135252212498582) (lf 105564659515436) (lf 135252212498582) (lf 135252212498582)) (node (lf 135804653068487) (lf 123159530176596) (lf 135804653068487) (lf 135804653068487)) (node (lf 2023635) (lf 118760007204926) (lf 2023635) (lf 2023635))) (node (node (lf 10537361555) (lf 1053928081825431576) (lf 10537361555) (lf 10537361555)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 6241755165) (lf 1044912087619141644) (lf 6241755165) (lf 6241755165)) (lf 3178765)) (node (node (lf 1008894837821505680) (lf 1035951066443415576) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15638012103) (lf 8412724206189379584058) (lf 15638012103) (lf 15638012103)) (node (lf 15638241507) (lf 6125012663782550487052) (lf 15638241507) (lf 15638241507)) (lf 3227975))) (node (node (node (lf 1677860873) (lf 125353386082328) (lf 1677860873) (lf 1677860873)) (node (lf 3154468903) (lf 963856089681149980) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 1117002666804641864) (lf 5839167571) (lf 5839167571)) (node (lf 1062978719843958954) (lf 8560181050895361425440) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1117009265149542484) (lf 11879456905) (lf 11879456905)) (node (lf 4094124061) (lf 8265096202707324796972) (lf 4094124061) (lf 4094124061)) (node (lf 66526963769431) (lf 8634085150467459645526) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577781975) (lf 127557845188696) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805813403) (lf 918834384642424856) (lf 10805813403) (lf 10805813403)) (node (lf 117111747289283) (lf 9150539923744552026166) (lf 117111747289283) (lf 117111747289283)) (node (lf 15101321431) (lf 14496522328) (lf 15101321431) (lf 15101321431)) (lf 3326231)) (node (node (lf 1876141) (lf 16643981336) (lf 1876141) (lf 1876141)) (node (lf 12175202411205714526218) (lf 8265042170506912530496) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 128108608643239) (lf 7453250294686092181516) (lf 128108608643239) (lf 128108608643239)) (lf 3424597))) (node (node (node (lf 1663115) (lf 864785695783780396) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 1116978477548830748) (lf 1450033) (lf 1450033)) (node (lf 12544308438262711230546) (lf 8412724216084984234060) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 15906676941) (lf 130853024677926) (lf 15906676941) (lf 15906676941))) (node (node (lf 1745053) (lf 1035953267949748324) (lf 1745053) (lf 1745053)) (node (lf 105015911309487) (lf 9150593961442522431532) (lf 105015911309487) (lf 105015911309487)) (node (lf 103972048137830297584074776) (lf 125359358771296) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 136905708339416) (lf 8781695136252470034526) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6375596059) (lf 1026926274868150296) (lf 6375596059) (lf 6375596059)) (node (lf 98531217821732469624815622) (lf 125356540198966) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 141302345490649) (lf 7305604282303086018568) (lf 141302345490649) (lf 141302345490649)) (lf 3408169)) (node (node (lf 7046750217) (lf 7527091322972686172188) (lf 7046750217) (lf 7046750217)) (node (lf 12249124504285601153092) (lf 8265105220901695832128) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 9076870068535266164902) (lf 7453376395475658784780) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3539297))) (node (node (node (lf 647185) (lf 12214919222) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 8412553061706957799468) (lf 105564995960976) (lf 105564995960976)) (node (lf 48934106488855) (lf 9150639015030982262860) (lf 48934106488855) (lf 48934106488855)) (node (lf 1076488969238724782) (lf 104465416306736) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143619768329) (lf 15704612970) (lf 18143619768329) (lf 18143619768329)) (node (lf 141300197744801) (lf 7084387493895012302902) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117015867454554312) (lf 136354743648356) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 17249018081)) (node (node (lf 35736342732825) (lf 13690830872) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964805) (lf 8412616119798322495546) (lf 48933166964805) (lf 48933166964805)) (node (lf 7181492323) (lf 108860778528776) (lf 7181492323) (lf 7181492323)) (lf 3440955)) (node (node (lf 102816082649251) (lf 7822284264148849655836) (lf 102816082649251) (lf 102816082649251)) (node (lf 8707854107422429315212) (lf 12885819456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738633) (lf 122055857782806) (lf 66527500738633) (lf 66527500738633)) (lf 3285391))))) (node (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 8633913991695816810634) (lf 8633941003393546321948) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 9150503904843137646664) (lf 6375989319) (lf 6375989319)) (node (lf 7584161865) (lf 8191246163922941165590) (lf 7584161865) (lf 7584161865))) (node (node (lf 1187979) (lf 12483354682) (lf 1187979) (lf 1187979)) (node (lf 34638307581975) (lf 102266124582956) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 8265105231896812109908) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007735) (lf 127555160834096) (lf 1007735) (lf 1007735))) (node (node (lf 1261056275853262856) (lf 16644104312) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 1153027620231053472) (lf 8633913996089433210934) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122060556353738) (lf 136354877866086) (lf 122060556353738) (lf 122060556353738)) (lf 3318163)) (node (node (lf 87045020344130017658339344) (lf 1053958868151468056) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259986953) (lf 918836586081779770) (lf 57729259986953) (lf 57729259986953)) (node (lf 15772475619) (lf 130851011411976) (lf 15772475619) (lf 15772475619)) (lf 3408193))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 8633995046589074866204) (lf 130303739125901) (lf 130303739125901)) (node (lf 15101173961) (lf 8486529204579442917448) (lf 15101173961) (lf 15101173961)) (node (lf 109412288167125515646877738) (lf 8560081971703559094304) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1140957193) (lf 963882476215304203) (lf 1140957193) (lf 1140957193)) (node (lf 34638576050203) (lf 8633977040986658373676) (lf 34638576050203) (lf 34638576050203)) (node (lf 8191327264458147414166) (lf 125358553464916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958549) (lf 118760409858116) (lf 958549) (lf 958549))) (node (node (lf 6862900449933387776138) (lf 900814488306286616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1613893) (lf 7896125297933001785398) (lf 1613893) (lf 1613893)) (node (lf 15101305045) (lf 11141029926) (lf 15101305045) (lf 15101305045)) (lf 3326221)) (node (node (lf 1335331) (lf 1035953265466703896) (lf 1335331) (lf 1335331)) (node (lf 14564270277) (lf 123157785346106) (lf 14564270277) (lf 14564270277)) (node (lf 15906676933) (lf 7453178237092054122508) (lf 15906676933) (lf 15906676933)) (lf 3162443))) (node (node (node (lf 109960827576454) (lf 196619) (lf 109960827576454) (lf 109960827576454)) (node (lf 7449600047) (lf 8634085118581622439964) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 8412670172889455689804) (lf 14295916739) (lf 14295916739)) (node (lf 7315742797) (lf 96768163708966) (lf 7315742797) (lf 7315742797))) (node (node (lf 1204243) (lf 1035945571099918422) (lf 1204243) (lf 1204243)) (node (lf 35738356244535) (lf 9150539918246993887276) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332425) (lf 9150611998930776129622) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466164312) (lf 7969885260326791331908) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14832378013) (lf 12214255640) (lf 14832378013) (lf 14832378013)) (node (lf 125908377215173) (lf 963870383332311094) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 76974940848136) (lf 14967038111) (lf 14967038111)) (lf 3244315)) (node (node (lf 88859811120685952352403462) (lf 7527046286976412385308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 129206509478091) (lf 109964048269376) (lf 129206509478091) (lf 129206509478091)) (node (lf 131407143526599) (lf 7453277316283856453644) (lf 131407143526599) (lf 131407143526599)) (lf 3178841))) (node (node (node (lf 81000833945388945089052676) (lf 1053936877918584843) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7583703085) (lf 7379517379178834346028) (lf 7583703085) (lf 7583703085)) (node (lf 119311307530437) (lf 123158993305676) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856929895) (lf 8560289140584953397286) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 47832447000599) (lf 15301640203) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144030826654) (lf 9150611975841031946284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136904298930391) (lf 15033303136) (lf 136904298930391) (lf 136904298930391)) (lf 1007709)) (node (node (lf 10805829783) (lf 12885426200) (lf 10805829783) (lf 10805829783)) (node (lf 127007083520195) (lf 12214730806) (lf 127007083520195) (lf 127007083520195)) (node (lf 15101305049) (lf 7305658325498614562824) (lf 15101305049) (lf 15101305049)) (lf 3309867)) (node (node (lf 58827831877675) (lf 819740901605031964) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738507) (lf 8412724209487914467392) (lf 14832738507) (lf 14832738507)) (node (lf 57731273498697) (lf 84672461881366) (lf 57731273498697) (lf 57731273498697)) (lf 3506533)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 7527172387765978988572) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695943) (lf 8412670170690432434248) (lf 1695943) (lf 1695943)) (node (lf 136904835915977) (lf 7305676349792728727578) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695889) (lf 900825487919087680) (lf 1695889) (lf 1695889)) (node (lf 105015642742935) (lf 7896071249239915102252) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 9150548947436481200212) (lf 122610110881943) (lf 122610110881943)) (node (lf 1007699) (lf 7969885249331675054128) (lf 1007699) (lf 1007699))) (node (node (lf 32437539397651) (lf 819740897712504856) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033730115) (lf 7527136373262611120182) (lf 5033730115) (lf 5033730115)) (node (lf 122059885199514) (lf 16643981424) (lf 122059885199514) (lf 122059885199514)) (lf 3547567)) (node (node (lf 123705863954589) (lf 1008923970718318616) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 8486457139288823463994) (lf 57730333745161) (lf 57730333745161)) (node (lf 15772442787) (lf 7969885227341442498568) (lf 15772442787) (lf 15772442787)) (lf 3522881))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (node (lf 15906218125) (lf 8412670146501176623132) (lf 15906218125) (lf 15906218125)) (node (lf 123159128408264) (lf 125357748158536) (lf 123159128408264) (lf 123159128408264)) (node (lf 131407411962059) (lf 118757993938976) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 13690830859) (lf 3288473609) (lf 3288473609)) (node (lf 105015911211163) (lf 8265060173910305767468) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798001593970114710) (lf 126458065109076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 111063962566726) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069837) (lf 1008900880973791256) (lf 51129237069837) (lf 51129237069837)) (node (lf 55531042086981) (lf 112162400469046) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 11812118576) (lf 14832803997) (lf 14832803997)) (lf 3260687)) (node (node (lf 1859747) (lf 15301640216) (lf 1859747) (lf 1859747)) (node (lf 119310502109321) (lf 1035930176393625658) (lf 119310502109321) (lf 119310502109321)) (node (lf 61029942616103) (lf 6494001588452941152268) (lf 61029942616103) (lf 61029942616103)) (lf 3375437))) (node (node (node (lf 106507) (lf 1026906486276390940) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8634103132980131954716) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 9150539935839179931724) (lf 14430134419) (lf 14430134419)) (node (lf 7584194605) (lf 104464745218086) (lf 7584194605) (lf 7584194605))) (node (node (lf 1728659) (lf 1117010364392734806) (lf 1728659) (lf 1728659)) (node (lf 34638576148527) (lf 963864885774172204) (lf 34638576148527) (lf 34638576148527)) (node (lf 48933972287513) (lf 128657222615126) (lf 48933972287513) (lf 48933972287513)) (node (lf 141303956300009) (lf 8191327254005001420868) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1302559) (lf 1035930175722176536) (lf 1302559) (lf 1302559)) (node (lf 1026937276696404162) (lf 8486511180285328752694) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1585320401457348696) (lf 8559919828922833928200) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3490077)) (node (node (lf 819750800901554310) (lf 8412490002516081475612) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13893198019) (lf 8412634137495366893632) (lf 13893198019) (lf 13893198019)) (node (lf 135805726941351) (lf 108861046964236) (lf 135805726941351) (lf 135805726941351)) (lf 3277151))) (node (node (node (lf 112711552868493) (lf 11543085067) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446929) (lf 8486322023603420708908) (lf 62126769446929) (lf 62126769446929)) (node (lf 14832836821) (lf 9150611993433217990732) (lf 14832836821) (lf 14832836821)) (node (lf 131407411994831) (lf 7305703380186586021930) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 118209782145171) (lf 1117019160754192486) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221944865) (lf 126455380754476) (lf 35738221944865) (lf 35738221944865)) (node (lf 136903762026697) (lf 9150621013826612281444) (lf 136903762026697) (lf 136903762026697)) (lf 892989)) (node (node (lf 12819095707) (lf 1008916274136809496) (lf 12819095707) (lf 12819095707)) (node (lf 127008023109831) (lf 7822284280641524072506) (lf 127008023109831) (lf 127008023109831)) (node (lf 15101272225) (lf 7305676339897124077576) (lf 15101272225) (lf 15101272225)) (lf 3457325)) (node (node (lf 90068884478223274941366282) (lf 8412553052910864777244) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871693) (lf 123158187999296) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584161895) (lf 8560036930209727168534) (lf 7584161895) (lf 7584161895)) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 11068532865974057410602) (lf 8412616103305648078876) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14966972619) (lf 116561655005256) (lf 14966972619) (lf 14966972619)) (node (lf 128108541542600) (lf 96767358402586) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (node (lf 104465886920854) (lf 8633941012189639344172) (lf 104465886920854) (lf 104465886920854)) (node (lf 122609976631495) (lf 8634085149367948017748) (lf 122609976631495) (lf 122609976631495)) (node (lf 679987) (lf 107764890763326) (lf 679987) (lf 679987))) (node (node (lf 102815008792731) (lf 963856087935844376) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 864791191529979958) (lf 14161584323) (lf 14161584323)) (node (lf 6510321693) (lf 891789700288266252) (lf 6510321693) (lf 6510321693)) (lf 3227913)) (node (node (lf 123708011454621) (lf 1117010363385823256) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502125765) (lf 116560715481146) (lf 119310502125765) (lf 119310502125765)) (node (lf 13134604257418583777378) (lf 6272568601973985820684) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3342661))) (node (node (node (lf 1368199) (lf 105557411430411) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 116558702215196) (lf 3288719399) (lf 3288719399)) (node (lf 123159128375440) (lf 1053952271484534856) (lf 123159128375440) (lf 123159128375440)) (node (lf 1071986469458690250) (lf 7969876233336327274528) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 11879456909) (lf 1026937272601968724) (lf 11879456909) (lf 11879456909)) (node (lf 12550750362) (lf 9150503889449974857772) (lf 12550750362) (lf 12550750362)) (node (lf 66526426882133) (lf 14227996756) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712130791) (lf 130855172161606) (lf 16712130791) (lf 16712130791))) (node (node (lf 10478164998020239958042) (lf 1116987273641295896) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 112713432342723) (lf 8486457137089800208438) (lf 112713432342723) (lf 112713432342723)) (node (lf 53332690001951) (lf 12751642686) (lf 53332690001951) (lf 53332690001951)) (lf 3211543)) (node (node (lf 1417379) (lf 15704342552) (lf 1417379) (lf 1417379)) (node (lf 128107668906121) (lf 136351925076026) (lf 128107668906121) (lf 128107668906121)) (node (lf 108203214782563847118798886) (lf 6494019602851450667020) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3539277))) (node (node (node (lf 1155211) (lf 10469212171) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 126454307012636) (lf 12819226791) (lf 12819226791)) (node (lf 48933972369477) (lf 8486466156383682871372) (lf 48933972369477) (lf 48933972369477)) (node (lf 15906726117) (lf 118758396592166) (lf 15906726117) (lf 15906726117))) (node (node (lf 1286291) (lf 1117015862219309152) (lf 1286291) (lf 1286291)) (node (lf 106115691405471) (lf 8486511174787770613804) (lf 106115691405471) (lf 106115691405471)) (node (lf 66526963769369) (lf 8634103170363527299168) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315186392) (lf 8560289158177139441734) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6375612447) (lf 954868679756480536) (lf 6375612447) (lf 6375612447)) (node (lf 56630687899719) (lf 8486529194683838267446) (lf 56630687899719) (lf 56630687899719)) (node (lf 15101321437) (lf 6125012661583527231496) (lf 15101321437) (lf 15101321437)) (lf 3277089)) (node (node (lf 8486322024707295297670) (lf 9150359765465805717532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1679437) (lf 8265096213702441074752) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266394278) (lf 130851279847436) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440993))) (node (node (node (lf 918828891648401546) (lf 963870384875814966) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105564995961004) (lf 7379535393577343860780) (lf 105564995961004) (lf 105564995961004)) (node (lf 1761367) (lf 9150621000632472748108) (lf 1761367) (lf 1761367)) (node (lf 1076488969238724782) (lf 127554758180906) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 963870385950048390) (lf 128652189499498) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187618913386528) (lf 1116987273641852972) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1117015867454570708) (lf 128658162139236) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 2105565)) (node (node (lf 14966841503) (lf 13422362648) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 9150449853951027707962) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 6913040483) (lf 8560081958509419560968) (lf 6913040483) (lf 6913040483)) (lf 3522871)) (node (node (lf 102815948431523) (lf 102265050841116) (lf 102815948431523) (lf 102815948431523)) (node (lf 14832738445) (lf 126456722931776) (lf 14832738445) (lf 14832738445)) (node (lf 66528037642341) (lf 107762206408726) (lf 66528037642341) (lf 66528037642341)) (lf 3441003)))) (node (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 11068532865974057410572) (lf 7822338307344378200092) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 16040845519) (lf 9150548940839411433544) (lf 16040845519) (lf 16040845519)) (node (lf 1925227) (lf 127553684439066) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 954873077803057163) (lf 1695903) (lf 1695903)) (node (lf 1107989974220062870) (lf 7822320301741961707564) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 122609976533143) (lf 8486529211176512684116) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859795) (lf 122058542137406) (lf 1859795) (lf 1859795))) (node (node (lf 12550643867) (lf 85769423388696) (lf 12550643867) (lf 12550643867)) (node (lf 15235342531) (lf 8412616117599299239990) (lf 15235342531) (lf 15235342531)) (node (lf 1843421) (lf 1044917585177280534) (lf 1843421) (lf 1843421)) (lf 3195149)) (node (node (lf 1008911880453079196) (lf 1053965465221333016) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13490512009) (lf 8486511182484352008250) (lf 13490512009) (lf 13490512009)) (node (lf 15369789637) (lf 6272586616372495335436) (lf 15369789637) (lf 15369789637)) (lf 3260743))) (node (node (node (lf 4899151881) (lf 128652189450264) (lf 4899151881) (lf 4899151881)) (node (lf 4228243499) (lf 9150548916650155622428) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 13422690376) (lf 5704933443) (lf 5704933443)) (node (lf 1071985919098699946) (lf 8560262115688654241824) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (node (lf 4362575917) (lf 8412670155297269645356) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348761) (lf 9150593984532266614870) (lf 53332287348761) (lf 53332287348761)) (node (lf 16577781943) (lf 130856380121176) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 954863182198259736) (lf 88521223397517) (lf 88521223397517)) (node (lf 125907840311491) (lf 116560447045686) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321423) (lf 5682227753418909384712) (lf 15101321423) (lf 15101321423)) (lf 3490073)) (node (node (lf 15302230178) (lf 6715389547731715719196) (lf 15302230178) (lf 15302230178)) (node (lf 99740291179273090748661770) (lf 8412616123096857378880) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 135805726957799) (lf 8191120057635816423436) (lf 135805726957799) (lf 135805726957799)) (lf 3473749))) (node (node (node (lf 1155085) (lf 900814488306286603) (lf 1155085) (lf 1155085)) (node (lf 3288719405) (lf 10469900316) (lf 3288719405) (lf 3288719405)) (node (lf 12544308436063486623812) (lf 8486511192379956658252) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 15906676909) (lf 7305793449980110340134) (lf 15906676909) (lf 15906676909))) (node (node (lf 14228357266) (lf 1053967666459263076) (lf 14228357266) (lf 14228357266)) (node (lf 105015911309471) (lf 123156845821996) (lf 105015911309471) (lf 105015911309471)) (node (lf 123709622509781) (lf 8634112177562782056544) (lf 123709622509781) (lf 123709622509781)) (lf 140754200363224)) (node (node (lf 4228112407) (lf 1035933474257109016) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768226848774) (lf 1035927977370370102) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025179297) (lf 87970057289736) (lf 123710025179297) (lf 123710025179297)) (lf 3424553)) (node (node (lf 7046832137) (lf 7822239228152575868956) (lf 7046832137) (lf 7046832137)) (node (lf 12249124504285601153036) (lf 8412679173491640680512) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 9076870067985174806694) (lf 7969903243938975268876) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 253963) (lf 12214255627) (lf 253963) (lf 253963)) (node (lf 105564995944592) (lf 8486340038001930223660) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232641470535) (lf 128656551526476) (lf 52232641470535) (lf 52232641470535)) (node (lf 1657386792662171752) (lf 107763951239216) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 48930482233367) (lf 136348770959472) (lf 48930482233367) (lf 48930482233367)) (node (lf 141300197630113) (lf 7822257256844736544822) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967005387) (lf 1053968764158951526) (lf 14967005387) (lf 14967005387)) (lf 17249018049)) (node (node (lf 53328528777241) (lf 963886874261880856) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259987013) (lf 9150485882748046737466) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504023779) (lf 111059801817096) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 129205167055019) (lf 7896071240443822080028) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 8121032805) (lf 127553416003606) (lf 8121032805) (lf 8121032805)) (lf 3309935))))))
set_option maxRecDepth 524288 in
private def p34277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xdc0e743d580ba0f520ebc03703ad074e01b81d283a300dc0e841d5806e0752105c05b0415080e02d8202840b016c102420780b6081a783c05b1e0d082602d820886e700e41b940f3806a03ca07cc03501f103ee01a80fa80eb015c03a407380ae01ca07bc03501ed03d601a80f4824f0164093437580720dd21bbc03906ed0dc601c83709e730c6c79c4ee3806e3b8a81ac25b1f9140ce32e86faa063040c0c4502f8b1a00823b7c8090edd40b605a805700ea01cc0ce9027033540ae3808efaa05313a435c86d69fab032c01a8fd501e5409e3808efca04b05ac2af819c86f300e41bc50238a924086225850ca03f196c11847818fa21e023d6c7830f591d0e4108742a03b01640b89014a037059c051501984b23f3280bc1ab037d3e761b584aa9e5700cc05f8f2a808f00cc023480d816a3e72397c09f1019021639780849f7f00cc7df5015818a404e20880a29f673ecc034404b8072012a445c2a71115010e01a8042a023106433c500f8abe12aa7d3c7990e251cae04287a90e5520463cd87a990461ea23cec05b0492028a396c0c103391ca60428fa701d1000e04287290e5a208440887130f3a01040018358a01b008c034500b8cce295a804c08f04f9401e7d98064a00b096c33c47338e660212801c02b01fa03a2800c08b013a09e27ffc26517f93ff63948084901b027433c475b904e203434c47258e4a1d6a7fdc2c712a13e660158025071a01023a3c08b013a09f2382c7390e8d002e00580851f321c127c8c03502ce3e423b3c7d10ecd3fe60658ff49fef028421b4ff5806a05d424780f48f471e0c3d14fb39f6602127f9c72b01093e6e15380851f3604427f8cfdb05ed3fbe060827c9fdb00ac053806500823fae38b872083db0a9c0f64807806e201a7f4c24d05c93f9e02981ec9fcb07843b0881a9fc70afc13282f68ef7209c3bd4fe184ae0b92392c7d10e493f7e05b822904e93f7602b80b7045201ca7edc7bb0f113f663648fd78de6205441388248ec320243b04fd58116025c021470d8e1a1f02403c24b100d3f4e1ce84329fa309ac1784817830a154a3ddc819102d1cc639880848ef3209c3dd471185e21c443bc4fcf8bca3c127d2c0b51f493f3620986789f97104c33e4fc98826028a7e3c08b012201ca025c39f00953f1601980bf00853f0e3aa871790221c5a7e0c0351f213efe05980429f7b00b40428fa701d53eee41887789f73027c174471f90461c7a7c6c5970d323e343ef4fb78eb21d9641187649f6b065c1844fb38e52208438e47098f46021438487329f631cb40424faf810a0d6c3968fad90221e725d7c1e7175d3eae02e8fa9881a028a39cc8110e713e9e39c88110e593e9602b814500e51cd641087349f1302147c487128e931ff43a44fa3872a0d327d0c7990ea13e7e12b829c9f3b05140cd474590461d123ccc8210f313e6e3a28f9990461caa7cbc75103113e560588187010a3e243a84f93811609d27c8c0cb01e53e3e39a88210e253e36418880a9f17016c7c547078e0e1d6a3fac8270fe93e2e1298206875f0ebc0244f8990421ca27c3c08d05d13e1601b8257100f06ac0e7404980660122385c03704ae06ac0e842e38e16201a170c2e3013a0b827c1c09f05c91dde1a1852d08e91c3e38787769f03138c36d41b383661a827bfc60f0dad1c36386881c9efb145c0bf85509ec73d8c3bc4f7b82ee3dbc1724f798d761b6a7bbc6bb0dfe1b6a3c2cf3b00411c4638887849eeb06b40df4f7385e60a2c7b8c7850ee720c43b94f6f814215227b6c17705cd1b2e35186ca9ed7148c37d4f6981ce0a2a7b3c74d0f7b20643de4f6581860c2239fc70d0e7d3d8e41888128f8b20c43e24f61803600742c84f5f836a0954102426f84a6080a0c1c26f03060bda7aec25104093d6e2a78439902e20643eb442f885e023c21c4f598b521be423a4f578d4e12d421e845a9eab00741a54f53835a0ada7a8c2b3056e016c0d6825304093d3e01980bd00853d3601983b7009131de7a685e30bee31da7a6cc810bca31d27a5c6fd0dbd3d26047809f03393d1e01c83730d7a0dc2022c0330176011239dc7fd0e753d1601c84151e870dcc2e2c5bb0b8a1a827a0c0950136008279fc6a50b363cf637987e3103220a279dc1af0d41129e35e84a7007210541b94f39807210541b84f37883e028a79ac69b0d3e12a2799c6ff0dbd3cc635b86dc9e5f02ec796c0330085069606580de833f0694045819e9e570ed40234f2989e21b7a793c6610df53c962b18f23882210da790c61d0c2e1adc3504f1f849e19ea256c4ad0d3a129a78ec5710ad61bea78dc5610aae1bea2acc16b0336067438085590df53c6625484a70d7a3c5e2078039072a0c4c1b94f15806602fc1d580449e27103c1cf83709e2311342278f0c9e1f1bcc1788825104e1e1a786c1bb00413c2e35784d70d953c2629886fa9e0f06c41014f058d461b242cb8f03902a1f8641387e09e03085c77fc6f30ede20244154efd8cc23bee29486fa9df31a740b6816f05353bde212842d01453bd635186ad098a1b2a779c69f0d3a176c2ea8259039d3bc635186af0d953bbe5ec82bf15893bb616082c315313bae50482bf13a93ba6223844900413b9e32782690d093b963718281058e0ae41544ee3836209440eb4ee184d2193c10b4edf838a0782363c6a30d8d) (ReplayFast.packedGroup 6 0x10d28b8c05508061e9a8b7c1df1cb545b60b7916b855e049a8b4c1690145459e060916582d6028a8b1c41d06ed45862078432a2bf0924110915d835a080a8adc01d226e3ba406f4c318bfa17dc61851598c9644828abc5eb0be2179461551558bee166c8a9cf030d91454615f82f2a29f0d940105145806a451286ec44b21b9453689e80a300b20ada8a5c6a31de20afc7eb5149857e09a478751478d023a3e171881a8f973a3c1ac44dd89ba1f2c38d5145807212b28a1c20f215504460ac80c9022145061268274a27f1f64415513d80b6094c051513b8cb218e289cc3f921f91ca60168728a26f162489ac6bf0d4144ce047808d0cf144c6139866100de08c2897c4090b5a0d6a07dc16d01a203ea896c41b06ed441620a9104a2570b1413fc1e5056109de13f808d04ed44a618281470df5449e16982b0a24b09341745123a02a0c22890c5770b2d447e21e84b308b93e362bb8f8ca23b1bfc37d511b8a4e42d288cc52708e9445e2258508a22b0334093511388ea444634f85a8a21f11143bb510d84a60b9a885c44508e9442620f867aa20f02e421a510586360dca881c7e30fed440641490ff85c61a1287ec0b900ed43ee18a834aa1f31f0441550f78dfa1bea87ac3cd213142f632290bca1e7047c15b50f18ef21f842ca869308b50f8628c832f07c143be36084aea1db1b0414d50eb90521fe431350e98d3e16a418b834aa1cf07ec15b50e58b0218da871c701032e0c12870c523079a141a86fc52521bb047c28450db868e3d6286cc7bd08b9435e12982e4a1ab1f543eb87790f76117434586ca87bf19341ef50d38b0a160c01050bb8a2e42ea868c4c908b9433e22285069fb73f6c17950cd832a063c05150cb8f763bc2864c2690435431e0fd8638a18b3f5c36350c383f60ac2860c1ad040942fe02a804f07bd42f602a8053216d42ee028804f0582060409c50b98f761b2a85bc5790c4d42d638086faa167015c05a80a2a163148c28650af86260e5c1b846998fe21a62809c16b0186404a3c0c5870c6d0b4611c82ed0e621e0416850ad81560f640138068a15702ac1ec8027104942a6012838106b63a3e7d380409d173a34747838b1d153a361c083851d193f2e1278fcaa14f15142258506a14b05b40688126a14719841fe50a1837e007c06e8350a13f161c33c509d849a09e2827c065209e062284dc16d01e54266225851f0a7a141a84bc0cd02ca04f409350438626127c82150478cae411a06ac12701aa141a84ac2792127028421950918ada1bea847c3b3008d42360bb8548a117031413c502f8b1e40ba844c5c70b9a1a82843c5910d41421621380469f4b0c7c18e86a0845b3e940a2822d21093e6e029823f1f3542161fb8f1d033e420e17f86faa103103c1b9507f87360dda83ec41b06f141ee0958186a0f300d40b980a2a0ef010483acfeb00cd41ce2b181a2a0e305d4079506f8cb218f27b8cf7105e141b62c085a8a0d7093c13a5069849e09e280dc0352035419e04e819aa0cb031413e505d85f2030482e5063814210c2830c52d0df5417e15b82e4a0bb093413e505b85ae028a80ac24d02ee405279bc1771e6d416633d867920af161c31e505589c2110c3bb5053861a0d6281ac173006a40d2828c0f5003a0dc2827c71f0ea5413618c834ea09714643795049883e1d42149c2930d413cde12d8f36a08f160431e50458b0e176a821c41b06e141062078370a07f103c218503d811a022c172503b845e1bea1fbc0b902960fdc03a503986260d2a81bc01f069940b679d81be9f2f1e9c7cb475184b619ea382c0e90e0a044a0c5c751031540361898378a007126c4114ffd883a3fb618983729f6705cc7e04f458f1e1bca7a1c6590df53bb605c83f500ed3bae189834e9dc3030c0ce431986320c5c350483184b60b9a417c0f5105b1b0414c4827828a40b2412c04f1f65208e01c8f42894f129c254482186363d120f6c05303d920660278fec9017054c8014809809e4032020c02b0081189e37086268c4b1b8431246238dc2188a2ccc6a50b310446028811080d3013c03441ef80a607ba089c05102250456028811486bb00c41ae435b80620d6a032c04f00c90efe02a83be86b300c41ac436180620d821afc03106bd071e01781c681d700b407540e9805a03a21dec05507790f0602a83c080cf013c033445f8d4e117a231c6a708c51186353846088bb1a9c22e41f180a607c2364c6a30d910aa637182a8855b1b8c15642ab8dc60aaa366c6a30d99116e353845a8fff3bb477547fd857e3b822cdc6a50b35165635285948b2f1a942cb47ef90321fba3afc8190ebd1f8e40c87e28fb7209c41247b1904e1ec23b5c8270ed51d2e413874a8f4f20847fe479190421e9a3c7c7910f1d1dc63c887708ec71e443b147418f221d023ecc7db0fb11f063ed87c08f6b1f6c3da474f8fb61d3a3fcc8090ff11fc640487f08f6720243d947e590121f923f9c83110151fae41887f28fa720c43f547838f061f4a3e5c7830f951e5e3c187968fa31f443ff47cf8ffa1f3a3e4c7fd0f911d5e3fe87568f2b208c3ca46f3905e1bca415c82d0de5209641286f2905320ac379480f90521bca34cc80f0d31202e40586989f031ae47c04f5f80b63d7a7aec05b1eb909be02d826e9e2700e47894f2581863c9203cc05700f101de02b8076839f)) (q (ReplayFast.packedGroup 6 0x1b2a702c52701bd376e0ec8e82912308dc299914506f6026c0448039006a00cc4488d7d1aa236041be8d7b086e399478e92611abd2246299914506f6026c0448039006a10dc6ed8eb11bf211ec4484ddb8a6645141bd803507020e146fd8ea70906399478e9255107520f641e8ec7071e3b2a41ec38b071a3b522abc381070e0e14768423786f6177441e8e671cbe0e041c28557046e0dec1c083850aae398c04d809901123b242194557a4d2155c76742379cce397c2ee883d1cc60e141c0837b013602640448037006a00a400886fb1cca3b3c7028e611d1a158c70380af046e38dc2198ecd02a60f5c330865907f210041028ddb1d5239ea072c0e51049397e41e80391cbe3ac2732c09b011240ca72fce670716177441e8e650aae398c1bd809b0132022401c84331d22397c7458ec99e4e09e272fc039006e076472f4ea980463aa2748c08906f6026c21985dd107a399c73285571cc63a161f986fa9ccb398c1bd809b011200e4769838b1d92499c9324e63813200e43808e631cca15847424e658e0202641c285611d21398e01b8e63070a07642b08e649cc700e401b81d90ac2398a934c01308e614a41a54e678bba20f493485631cce2112934c0331b05499e00983f108e60d2a932c6fb20670fcc219483d8bba00cc41e855b1b053aa610788249c77047c159483d8bba0dec754883d0a4e11a42ad856d0a0e1bec703c09b01120fa4219483d87020dec04d8089007200d42ad856f0ace15b47038e3b01fa20e437d832d0866197441e4ea98bba156c1bd85670ada40cc2388ea8a0673aa4009834f20660d2a931c56d1e11498607f847d1075497e2bc86450b2d497634f869b0955496e78480de8bbb0dec91945d98bba1a6c2ec5259870a3ad292bcdf701fa38aa92acdfb01fa38ba929c3cd0c6d494623b8548a49f0c441de524d8a421bea925c0e7249307146f65247804a010419987950e29490e329859aa3a303740ce50a981ce354276ec6bb23c93b6632f86fa9daf10f422d4ebb84d60bda749c30d21513a468328e929d0b41947484891820220ea43cc8791dae00d401c84ad006e3aec7598dfd1cb211f444886b70d76231e46381c510ed224675d80391d6600d46fe847d095a026436d86ff119a2244832826b1d093b5e04d8097007200d42a486b9089612aa733ce67006a00cc734cd8101fe3542733c0331abd38c607e8e3090f348cc4228097013613a42a483b1006a399c920924310f247444634e678136026401c80370b5619ec76b8e671cc616b47344ed79dba3b5c2d78ed89dbb16c42d98edca48b3acc2d98ec2a487026c04c8039006e1adc84fc5db213e1772920c037006a1aec14e523f8a4a1bea91ec039006a00cc6fc8d7d01fa38b291dc037006a0a7291cc57f0bb548de01c80331afa48d60ec8e80a467026c0448436a4630edc023522f861a0df41ac522d9e820dca915c41d06e548a604f808f0345489e33785870ba9489611d80ab1f61488e0d981ce81d7056406480eaa443113490fc3230d41487611e81c6a14f050488a43c58a460f14853521b8166011a90cc185242f3f6c366521589ca451477b5213806a03d400a80a2a42320543f08594a41f1aac363520d8886482e36086a0a41313bc3bb5207865a48162bc8594a40705a489e47b385861eca900c077029947fe1e683fca3b715fc8ed50fba1f616a23d9c65500c620a43d983e2a3fb1b0425251fb8cc201c411851f9867600828fbc653057e099410f505780ba016c82b51f59d5a361c1c08eb6a3e7185c8f251f19ac639441c08e52a3df391472a86211cb947b63f18804a3d7071472d48ef8bde23ba8f4c5fb037a238a8f3c6b723cb1bfc36c51e39be6391c1438e7ca3c339dc6ea820f1d0d477e28d919ea3bb14a43808f42a3b718342d451d98d4e43628ebc05d00b618ec04a809300ba016c82c51d589d2462a8e9c05d00b2149428551d181ce37f28e7c093239b005c0e751cb812a021c21b51c984f20c228e3c0950122017402c869d0a92143a8e2c5330a9d470e273918aa37f46848df919ca36f017402d904700ae006432c91b6a37f14948df51c18f82116a8dfd1a3235146f63ec8552a377144c2a951b98cf618fa45bd1a1116d46de1fe8427069d46d62758474a3671abc78251a380ae01648d14f9d8d7a3e728d8c0871e5946be2ff88e8a35b42e440751ab84ce43fe8d290ff103546a604a809100ba01647f585490a153f5e3518fd6a34f15e42cb4fd79fae469630286c8a34714ac0cb814ca343017402c852123353da635a8f68a33f10f425c845ca33b005406f519b888a14328ccc6f9029916e62dc86a08ff320a4171867e8eff1fe43bf519790521f942ca489b913622028cac2312327024c043827ca323416431d468390520b8c3414869a32223dc3278868a323190c324886a91bf237c325864511ed237e46f864311c11c3e357870e91370b1c44d518f845609e2387c28b0d961c3c40f4feb80ba01648104809804601047f588089ee70ae43578281058e3dca8c6c70d08b9462e35c86daa313005404880f2a30f024c0438278a30b0b8c41450d9a1b2203a87cd0f908b5460e35186c7102a46063f087db0d1a165a8bfc251036207428bec0c1049609e28bdc24b22ed06d60da86a0a2f31a840da82b6a2ef06ac0e851758a92022c21a5173818a) (q (ReplayFast.packedGroup 6 0xfc08453258d3e1a749925327856e0acc1298204a64b072c2ef50c58d464312991c32726194c8678186c6a63f14842228475263b0c541a6531b8d5e381a98cc6bd0d414c0e3229302a62f0b741585315a62a145428b8a22a62b317428e8a42a6274c4c633851d14954c4e28a851714554c4666e851518e14c3e35d86a0a61b19148a99204a617194c3ed5309a40a47068e087e6980b0cbc1968c048f131f8c3c4530783ca0ada982c32f21e148863609220a607192454953018d721a82976d2ed0fcd4bfe28c8828a5fb1f4c4094fcf8aee1aac7e752fb8d7e0a7297cc44b23f94bde28286a0a1f31a9c87c52f59d920a62979c6bd06d61292974c6ab25d1487e190921e988b12dc2648cba945b19145164bc985a60aca571cae30ca619445594ae395c619546354a2d8c92191c5584a218876117250fca211792287c28a8a2c9793145c28e8c4494431464289851b144127f65e4851d13f94bc6323864518b94bbe323864518dd4bb63e084628b230c8c2c852eb88a6049428452e98bca1b2266dc6511cc5331e66d84b3198d4b9e35e85d4a5cb0c6c20a83d4a5c719143ed52e182ca05a415a52df8dc215e43228f3d9e7a165a937d26f09594b762068436a5b71adc2ef52d9830205f44cd52d78d7a177a4aec95d14054b5604f82e6923b060448e52d38aa210e436352d18052228295ac64b25694b3e085814ca59b10a405152cb889a00827f8cff10d9542de32290b6a1a320543bc90d0a5931af425252b78dc215f4355875b256d4b1e27386b909494b1623092c38f821f9a960c5eb241d4afe1a291daa57b030c21b52bb896e46b295cc5f70d014ade40a86c8a56b17dc959c7db2563205436652ab8c1615fc95552af8fea200c33f52ad8d7213a425252ab8d6e1752942c4cb25094aa625e84d318154a9e01092a5889e1a82951d0f110294a8604e81a2a53f154c21c86cca53b199c657529b86ae16d294cc5df0bae183c1b852979fb63bc294ac165014543ae37090eaa527192c37952918c8633e2880c26b22014a3e124827c9ecf2054363495d82fe257209bcf67026d49fe352927ea51b17e4903528b836209441055289873a177c30a5287898e13242598c1ea50b131c259896ca50712f44bf527f8dc2191493f5281850e397293fc57921d54896684864b19e91ece28e87b2a433135c90c504f8152413a7cdc15b1f35398e2f28e62a3d7013c91251758be647aa818c0ad206120f62089174890b1ab424245578aae20f2903c645240d47fe29191fe9863179461850bf8c9a42fa0f6c23f03d920660118818a36b149c8da527b8a4a49ea8dbc529236d471e35c91c6a4fb059c07a51598bc6456288fc513223d437629290dca137034484d4f298dfa3ca2785c6a31e15439632b90e4a3871bf48e14f5f8c623d7a783c2511e0d49ee08f850aa4f302340478205003e0f52857c41b091642ba93bc1ab039d49ce37c86f524e549d627686daa4e711d4938c69d0db549be8fe8f90a4db138423a526b89d6111488c47cb8bd2194c890400584960752001c003000200143e552698356074a933c64b0b293a3e3428e8f0d99499620c82550c6619da90ec1a9243949863bc845c8c433ae476286211ced495692a92610c9a192c6355261a4aa33cc3288c7aa4ab190c323864518d948ce561864f1961121625b843d090948c636086bf06e931ce32591590b2e15e463952118bf217b43018ceea2af30d43338c3aa27f1afc2bf85d4a1230adc1108f50a067181c3028c2c9867178c2fc85f71865309e6169157184d3d768f686809dab11142844ed382e24452768c58b00413b3e18990409d9b0adc1744ecb8b8248aa764c1b11eb93b1e2d281bf0c3a089436a88250df60fc421740bb817648c2754c16710193a4632c858d079618da33ac17305cd19ce33980a10ce93a3602880c902b2002a745c4b9097e131464d40bd817a48c273dc6510b29398e355857724221b22703c6511e093566325867e912344fc2a948418ab61522394c15301621ca241cc65d1e111e8e0b0848301d1177613482bf05ed110638f806486c315bc0ce423787b2019a014c37b0136022421b802908822244019856f1abd00a62ee84411cc6224411b837b007200cc0ab8d7d1af6101c186856706c200a441c8d4680531c9c04d8089006600a4007804f0152009c3998243047a10cc6bc8d6b07ae019c094812b22da35621b0c033007235f401a8d510906101c04d80990f460d842d585b30cf6361a41cc56d0df6026c04483f908651e0e01c80370d7a176a2eec441006e00cc6b14441807200dc2208e5311221e0c2ee88258ada159c37d47838f0600942208891046e0dec04d8099011200e401a8029002237e4703883902c210cc7578e2d07ae198432c83f9080602b41028dcf1ce608f4412820f04f23a0241cc56f24651e0e731844100723a9239ec81b0d9911067318891006a0e0422085dd1cf637da220c23706f622447318381070e3a2c24184070136022421b883b02c212c42a584e709be210441c86cd102a1de422f844101d214e43c1873c9d1700d46fb4e7b81fa15bc7154e6783ce3b92732c039006a1a7c34d84ae9cc70dec73188910136022421b8e652121398e1bd8013112211b41f8834a9cc339846be838b1d4939861c2837d1af5397e1c08ea69c0b14ac7024e378d5a) (ReplayFast.packedGroup 6 0x520e13281e29f2702747c9548185722a1a8a0d03d2281418e0469062a8ff0c54010547d929a252e264894aa8f7094c1055479853a0a640b980f4a74b482ca2293a4a5530afc954547784ae0742a3ad2870a1951ce20d8372a8bb517457d5471976e0b1c5b452b38d464aca417c82f052d51be27e84ac9b1f0dfc6c7546d8a4a114c08e946928d74dc428654698a4a50cc28483d5023a3d02a33c1190a11519615d82bf16f1518e06b8f0ca8c30b1c5d9545f8caa087a9a6c7eb0c494d2e9a6934a81a70a7406986a0a8bb34340f38bb6a8b7035c010542f806e0264a175459892a122435052b78d464adaa2bc44b286551562088430a8a709640e854518a1a0464a27c4110a915136345845aa89714542a954498a2614546285447858e0ae494b54458d824a92a21cd8526cb3a1c0ec8e5aa6c7510c9b29362a887310465c84c719d14a1674e8e8305da38ba4b5d28512d5000e01880028293052437d5441967e2e5c7728bdaa87f149408c850ca87b0ae4156543b8a5643daa1cc0cf0d4150de0b58548a84b509472381dd1ae550d629890a2a86714942835431920e17cc478542f806a025c1728296a85b01ac0a6542b88a61422a14c6c9284f1ab43558ccaa84b076c0ef8d62a84719347eb505b85aa416aa10c1170569507e32d941d8a5642d2a0dc06b04e608c2a0cd0df24f611441ea5417898a2622a0ad415099a13444935415953e136449554139592134449c497f92fe133455dc4d112ed25fe60b84d9131925b655d896d099a13644bf496d9576305c268896c957712dc2608c16925b2aec25b84d112592aee55d84c51255503e1f486faa81b1af42eb4c1ba81e504ca0644cfa82a26dc26784b918355056645898709863042a08d411282625dc25a8998a827133c25c8c20a823305c64884c31319503e647898b09863052a06c975096a265aa05c4ab20e21292a04c6af16cd501e30e8ebca80b047c2865403811a022c17354018c3a17522f3c5e71a054ffe0738dfaa7fb1afc2eb53fb8dc232ca95ac6a52569398e1938e62a537199c94d50dd8a7a43729ded3bd043d4fe63f088031dcd3dfe35b86fd09e23dfa211c42b0846028a9fbc99b098a32ea9fac4bd27e94f8e9f18ef4a7eb135c4c853f3897a32229f8c6bd0d423b462c48ed0a7df4cac01053ed898a26929f5c4d113494fa635793dca7cf0d349f2c01f037d4f8e40a8779233d4f762bc864527b91cf639e8596a7bf047c9ef90dca7c3039c6f453df8a8e44329dfc445277d469e32291a6a7bb17fc78253db889a162498c53d9889a44da9ebc7910e391cf63f2873ca7ab13242899394a36715e48d94f039e061b328d3c6c71e073c0c8d3498f89a212dc4c7518da31a1b1a99ed33d01453b7e3f487631dbd4f4e04287cf0a714f463078f30a61319142fc832d099e4c227aec6450bf609ac7ae91a6a6f34de467353cf8fc61f5a9e6c309060a4f2e126908aa7930cb462853c789d21b729e2c269057e4daa996d32d0c8619243228ae4a2f345e499353c3a21a4f06045809f086d4efe292811f21be14349999286a77b1dc43f453aba7561a123eec7410fb94eee1348ee727734eac17853b7a3da1a129dac26b15e14ece2be86b30cce4ec60e285b6a59b108496652c388c24b0c90253af81ce1dcc14553ad8a5e047c8cd4ae386320d32516ca2d15c52cd659a898301ce322296fc6a525bd4e16961859a98170cbc984496ba70a302c25f896aa70f047c7a84c19a70e306425c896ea7570b8c3c553a9813e10c213fc27f042d4e9e06280a104f54e962268f0ca74718141358e8ea743034c07b539f8186068c9cec09f08694e6e1358a88a733201433f5397889a0d941925395a31a1b329c9c2bf0fb54e461338680a71f1134350538d8c0a4e2e1338e8ea713042c1595387896a133c4c75385897613544bf53838db21b7c35c84f4a21b0adc88682b2a70309ac340537f84d21a029bec69d0a1920063e98800a6f7146463153798cce33829bbc6731d114dd637a8308a6e71b846865371882e0f5299ac44b26694b9e2bf92e6a6db1af49b6536f84b2073a102c1ad04094b9e1b592e6a5771ab495d536d86d6176a9b5c18505ed3d6e7ad86caa6d315fc89a5367a6ce191c3248aaea6cf318432a8ad8a6cb132426684d112dd48ce91986430c922b129b1cc9d09a6305a9b0cc9d09ae26329afc267042d4d6e7c88f18a55309941785287882e1522611cc23250e4aa49ad4c23a6c24d7c6115361990e326c2608c0ca6bf12dc2668c18a6bb0dc42ec4c23984612d465f4ddb9cae376c6c0535b991e12ec60a53598d5e1aac5b053578afa199c31251ad8d4646b29aac6f50b510f0e1e18436a6a70a5c36140b7816e09e29a8c3b10b514d3e02c805b05694d3626b84bd09a625b29a5d34b098a136460c534b92de13044c75349834605329a3c0a1011e09e29a2c3fd017210da102c24904093d7e1588f5f0d414d0e18a83d4a5eb4bd4324864315f12ace55986470c92190c55a53418c161b7299fc6490c8629c299ec193060d4cee2c2857f24594ce6321864915b54cde22184e308e94cd62ed85d7083a0dc2999c17705654afe32e92bea5eb342c3278af498f7449c16992f495672acc63d865515e14cc628b8515144d2ace326864f15654cbe07984aea65b2bd43298cf6a6571afc2c586a0a653)))) (q (q (ReplayFast.packedGroup 6 0x222e2d8888a9acb017402c869d238e358628f850c85cb31941724d579b122372445c093002e075c048805b00b235846ab8ecd1aca0ad444551b9812a024c02e805b2371427e09581889b13242c2f08d89213d473e238834ea13f1adc04a8093239e427a6c8c6fd0ab61b5a6c4c6b70126021c02b805b002e178476e86d90dea09f411881be9acf1bd411848f79ace238a441c86b11ee079c4414d678bf623fa470c2a71b11237646e85e90bde2382476cd910b5e359a46ec8dd0bf623b2ad0c095012619e2acfc65d0b51567637086470a3a1f6aacdc01d08a242c4a8fd51f0a0d4c869909204ab3356540fb82b0ab2f111419e856d2231565601081250565564e0fd9591824a0adaac7c05b00ba411aac6c6e10c8646b2ac5c2c30a2e1f6a95cc64b257156267a78308ab0f10643a8558583e60ac28aac64b22a9560e3cc87c6ab03047c5e4533da9724cf2abfc665218d3e9e7d394e6aafb0fac05c840d086555ee28a8978aaf3065c2b9557783f6449aabac3b92ae702e41fa80749fb71abc7ed55718bd626aa4c2cc9509ae2612ab7c4c909a22672ab6c4c909a22682656cca5196a178c6564c9f8bd617dc64f556b99461794655499189a22642a06d40d25ae0dac30e55698b0e18e2ab3c1fb040206faab2c52d0d314ec635993b09ebf396c6ff82871d4114062808f5eaac7199c33f5561858e557e37182b91e1d3b4e8588ed30a0d525e15d9496aabb43c47b3555b83ee0adaaacc6650cfd555e0de8276aaab14b41a48474aaa751140105167883e459aaa8d3b70b35553e1e6927aa66705c499954cb838a532a94dc5ed25353556015802d00623552aa6c02b015e08d4042554b888a541297bd2f7056d552635791a4a8570334a15526d888649b2aa3c3c90649551612a820aa97f1acc0e294beaa87103c1bb55419dca0b1c388553f818615caa9ec6a70a361f6a822c679208a19ea677ccef0be617fc3028cec99df340c67c85ef19dd340e2f485fb1a0554ee3008cf8a39b47340514db583b236d2734ce69020603f46fd553980320d32a9bc02300c954d606480e8aa67032408940d582de0abc06a553182a603f4a64552f8d8a1872a96c2430f4d54ae23e84daaa530e547675527862210041ad552580460102a91c08b013e10ca9a1c40d26850aae14082aaaa431e74158551f82e2049aa8ec17501f1546e02980511b3d546600e834caa2f394c1438e98a11f02fc84755158cbe16a2522c65b2875246e522891b030a281290dc0bf076a10dc90d842f081a0ff20d8c1b104a2073aa89c08d1e595216068948499ab335464f84c919dd544620a831b06f1543ea8781850302245aa87c95902fe27faa86d50d17de259c0bf8a0caa1b5434525817d134954360c281811241542e12790091e3d542618a9370aa0f102c2a754e18cae5382336c40b0cd954161e690b0aa07032c07b550182e603e2a7fc53f081a141aa7ed05b05621e7418154fb89a2146c8d654b58e0245ca9e3c25d0d09460e37e94b495bb1ae49e34ac78bee192c35291830d121a1c79e4abd8d3e1424286832326e124ae55e892f099224aa49bcac715ba132c49b4abd89ae134455e46998cb244722dac6990b6953e616d8300a9ef0b140e08298a9eb0f4c28354f38ba20ee2957c2bd0fb5188e9578622a20f0fac88354f1857a22429b2c03b284a4d92809c035056603440104cf58b6616bc75a4c7d99ea194463e44a5a026103c25254ef83fe07cc9c34fa982ca01640618fa8a9db0c44200803100aa056439987ad077953ae3308276a9d3101c91754e788020c441ac54e5872a410a83bc38b07b241daa71c54d02ae40c217ec2fd0df553862c086389dab148476a47a58ef21e92a6fce57050e3a72a6ec3470cbe476aa6dc587218d1c1e38381c6a9b33ac42418dfaa9af37d42418e989c6314543ed4d839bfa38c46c154d58d822342a69cea30b663a62a68c3bb0c6d533e31983d4a99b14542a754cb85020a22a64c0ad030e3f0c02054c78d360a72a62c51b2189530e6b185b31af9530621e918ca97f0a0416382889daf20543bc8ed6a97b1afc91d50c78cb6431aa5dc34723b552d635c94b4a86b01c4a1a54058a4a5012902c645240947fe32c91fea17f145485f54958a3e5252a46c5252919442e290910aa4fb032c93e515b803e456a763c3a91d8d0b460aa82d0a6171a9498551818d4a4602a5cc27304e2028aa5bcf5501bd52d627386d6a967030c7e44fdb9fb61b228b3c24f22cd52c631c8f070bbd4d26a4482789b27016402b93489b1f015c02e83fc9b1b016402e850c8aaf155c6c68d8f1b2552be2559473095152b6077829ca957100c92754a980b2016c048809320be4d3aa53c0b300ed52962c183410b51528e34d829aa93b1494a4e45cf8b9e1a82a50c6bf0bb5527e86b816902de0532950c08d254152767f5946d004151c6a388bfea937008408d82b2a71f1b049c75499856605a4886549783ce085aa4ac53d222d4a9637186e11765326e35e92a498cb016402d82b6989f319464d8515189d3196289851918c94d26043809126915126a248c9d0a32319aa3fc05d28fd4086810944f0a15524e043809304e9524606081a2a66b1a7499a548f8bb2503479c548d823a50aaa45c44b24154d76a06935ca91309241278638a90f092410153a981164ea2a42c16d01e9) (ReplayFast.packedGroup 6 0x48442f355d7803e080c10482551d21575626490c4aba7163c9a647099aa6102438455d1803606fa9ded3bd0b2d573e37182bd2359573636d84b108c5572e163817d1fb5572630291a504d63f92a60c4b72981571e1978e7aab8b1a3478255c3a1da03bc010521782fa485aae0c6cd020a1cfc40e55bf8bfe194c13285970e7a1fa43c787631fc6040c0f155bd9d4239dc1538e1eab770dac91c556f807e36129dcd3b90d0145f6181830522fa0a6286cc51b21b13a2e27284ac931f3a2c4c784d109ae321a4c2d56f1309459602e841722c94a0e37a8302931f3a2c65f8e8b0996323a4c5c98f1346262c2598996931f4a0c4c78980a507132494155b99e921522adbc69d053556d6a298638ab67079c1ab8e72ab6302740e855af8b0e160430955ad8cc210caad5c64b0bc615dc33f91ed0b2948b601b922cab53122c20d908c9cd303147914d659cd23592ad3c4432aa94d5e3219356ab4b1994a7055a38c3a523a382c0c90e09568621e832f0a32116a943d333250d55ee15f930aaa83196c0fd863ca9db47fc19e946780424ebe2c7820126994d9678683410cba0f241fe534d879a41ba8b4c0b900e5379e34d829883d3193c333857d03d130ce12d91689863379c0958d98984f309c6188c3318794d0e339867b083218f2992c3c7255719643c0522d835639328f4c3d7077d471e21991c7086e198485a4f6387ca10ca124c2491ec506ce0d981d0a39b09542ec439986260e628e3c4330a5210da897c387225d45c60ab91709f9303147e451b187aa148c28445d38566082a2e7c5cb0ba61a822e4c5c90b9d46be1ce9040a3074c949955149881216cc1ad4fc9849e3f22814c0ad02060102807c66110493fee15c95409ec7088413c484182ee2102789c41d06f13a3618783be9ce3055411c87a69cdf014c11f8fb09083104c4204e6d9f4a3c4a726c319004139260ba80f49c870234047867a9b930f949a14db584523bb26d7d00f095d16e62df85b887330e647654d918ca6194455c4d8b89a2135c6494d8997ee2ec41638b609aeb2d745fa82c7175935be24884870d4135b654e8a73058e2a1a6b3c9471ff6259a6b2ce2f1abe04046f44d5d9de22d7249bc92b126d356e36084a89aaf1494a334d53861a44ba404c0a71011353e09182b29a9300241ac4d41856e05bc1584d2d9a5a35246a281db1a8135260ee81df1b5d34b66e48db51a9d2e6ea129442938b46a405148ff8a2655ea47bcb3f172e0b1c5ed48ef97362d2c1638be491db195410e48e3978e0b0415c89ec91bb1b8c5c048d7826647da45ec2bf0582271244dd0fb06a5225628d851d1891222e2219318910b0e542d448838ede086a438c43d096e1172419c65d106521b67788f631dc920ce29683491b1d1da61a3926c8017005c3b481bf0ed23194ac780871e5a024c13c800b00b618144418d6b03be39aa3b4c00b037a46ba1f1c05700b6407a005c90b0016025400c8015002e17843b4922d06f213a481486f707c6110c23a834711b90f8e00a85e107c6002c04a80190ed20de400b922d2052467437f88508ed30f8c2f086b70ed220cc36c88518dee364a419d1a123391da62f091e68d07226c43843e38016025400c85e11216460c1b88f7f06f10b2e28f86fa84eb196c82b41eb8cc23c220f4d49703ce4d343b441138c9e4522087c06307c5043671480fd1be9018635a93ae801701842f0800b237e043c08686bb0126021c02b805b04fa359c36c410d821e1aec8df80950126021c02e805b002e178413a86d9021a06fc37a81d120b244fa087c10f0bc2468402e801500b2044c286852501bd044e6b280950122112c6c88548821f077c0ee800d012202540438093239a46fc02e801700b21784287869f1de646e433e88f5232639342d68e48821b17849b2400b80b6016400582b71109002e00591e911fd002e00b80930226074403081dd021a23e416581e90016468c46b81df00b61784436864903ce0aec80b8d2d01ba44fc45e8513021d044e03081dd021a23e40f485e1022623fc35f85fb2472238a0f4c02b012a024c048800d010e017402b805b00b247348c48e551b6238247298e451bda029c0118401062207ac0f48e8c8597225408688f900c2077c0ee802b0126021c02e8057009a016c00b805905ca0ad4442868304ea21b40f38e431ce239bc6db8e6d03a20e1c2008311014e0b2c16485ab1f5d1a0e049808704fa1a0a172c09301220b92341c05700b608c432f88f6801723b408688f900c2077404980170bc2002c0e881cf11ee568489f410f8cca1b8c34188fe821b563c47b400b90a20184015805d00ae013402d80591caa36c47048e531c8a029c011810d021e100418881e903d6002a030c83300c2355c2f081130d76222c470c6fd0db1222e2f086bb111621ec37b86d890f7197443d488b812a021c21a487ba3960d146c7483380c2355c2f0913f2b1e5682030c061230e06f46ab411391de23fa030c0610126024402d80591d9901866ab958f00ba015c026805b00b246fc8d8888b106621ec47c8895269e462444288e1058e356c6b68d491b1635d46a981e903d602ac200831102b20324a76808500161d24030811291db3194442488b9aae46c46ae88f50126355cac780950cfa005c0eb888b11d93576ac78095012619e495548e180b601646b788e11ab9)) (q (ReplayFast.packedGroup 6 0x1ab43578876ad6b0aec15e89d6ad673c7c31c56b181420ba2889c3452b3d1b5e308834709de1b5c37a86f7222520069d988010d015abe34d869d09de436ab56c51b10e15aaea1c846b0f094a5602c9294aa77308c75e50338ee2525a615d53b0bfe40cc3048c2aaa775aaca9d8c3cad5717ec81956a9a0da559a6d3c04f00aa369ab4fc6372d3d5a9e02c969cabff1814aff56a59ffe2be2855c1532155497692e898ead4709941358af6acaf1ab4b2b555380a6013c02a8dbca81f0c347d7498fa71e554a4c5c98f13153ebe01884091f5d0f9e1f3940ead4311e46fc569fa51608c2b4ec6a12d37114c228802086430c8489b444188821e6a711ce411c7a16cc7115699a0ca028492756978b025a56b398c188833550420c90c6ad271b8c5db41ef835208f40f756918cb6163c0fc8638ad1f07ec80f56698c222b72783cf071f160a62a0bc4b7282d318eb348a290a2e318a7ecc6a31fb1533e20c94ceacbf11eca9a5473acbe27da8e2d1c521c12d26a398f34967b00b40178dee9423147428c8a108c27179c3098ebc96633b1467a8e5a928b16341e9863e92832cc459e8945096e250259ec4b909a22d22598c93f1662131459e5617888a585ab46ccb9099633a2b45c70106055a2602982351f61493e06284369b77014c0278dba9023493c40894e69eaf07eca704ae7857e194c13293bc956f146419792ed2b8d12d625a8c6f0caa2b9a25ac6530ca22ada1c8c4b51eae1e941c85687879a4aaab42d5e70bbd5a0e352864b255d5a061638f71297d59fea449064a4373c5490d567d8d5617cc364567b9496132451b56798afa4ec2b3bc64d0c9631c2a39d47324b959d65fe9549163159ce3388780910b0e74442566facde1d52b38c05108064f4ab37c7392a69597eb2f8a0c9f3f1b047cf90ec9f7b10147de566d88864462a9fd53f033615cab35c517255d59a628a851d1491599e687826b17fd59960548068acc70b1c1555661946e145c64e565f858e27a2771c44b1dc5597665b851319cd3b8e7718506acb72d6c3228b6297d72fac4d5864513692fae32586431351090e121823f1c89247648e8beb148e05f44cf49a19342258c0c0891eacb327e40c28a149dc7112c88b90a5094d075e77181d704b25382b0fd4ff2c3d547ea8f850cacaf1abc5a556558d6a2da284fc151213d4dfe327937eac571484b1553058ca24c12619c0c318655926afd9648abbf0094aef559b8792566aa4bc649292d5536029954ca0e705ac83954ff8a3e53faa36c01b28d94cd634f9334a2df07648b7524f8802493aabcc7012af1594e3308f6aaca3088c7ba506b818a41aaa92c0a72a49441e2069106a9d311e4a7450cf8a42433a908c145242141b632b906caa37013ca8d515b8032456a944d2890c393b1e0d68ec6a5771a9c95d53bb857e4eea605c64518154e3632a938ca5331adc94c42d181620b4299ac4512669306e327938c92db25b460d43df8a2a0f7a99dc5832675593e1ca903ea13f02a484f553582b254d2a9bc20f2a6d3d8e2068f62ac9b00d402c816d1ded55760b7913c85f70bec37d4fa384aa18cc8604d5386fe354a503c69d0539095e12b81d492c30c4c7d1491d923a05fc0c28a06923b24744b0529f8a2a0cbc264955c85df0bbc94f52a3a5461b32b25c6b909c61b5ab24c1eb270d591e07395c0a9971acca65564587423b2aaa2c1ad2a89590e297926cac8348e4b1fc25924ed58f635684c92c77144c7ad56398c1e479ab1bc4ef221d58d679196338822022c2a455b982d656e2b18c64d0cfd58be06580f4a2471c0489190e2a28f451c364562d864e118a982c5192609436635390d8aaf314acabc53c78dde4f1c184562ba216372486756298586193c4074c33882630cab13c4c527fd5896160880ea6b74d6c88c53e38a364f8ab11c0e71b315886222902ca6bf193c9af561faa7e10cab0ecd071a1e199c686410d821a35e2b0dce351c0203f46c35619905e03ca6abc5471aad3bfe16180630a3a3bfc10f4c0f8d4a1a9c6074ed3879a3b4cb0bc45301bd585664884d11331306631e8637181b095433d496b92d6306460689810986321ab09cdc921314d6e9ad8572ac23187430d857f2631583e25580cb28155836073828ca76717bc9d9560b85360a7412b81b2ac13093413c808b2249581e7108ded01fa358ab02c1b105620adc12b816f05cd580e1708e7c8b43168430b560189da3d2aaffc26b1d0d57f622384491e1957ee32c8f088eb71b8c140875aabf3112c87055f78dfe4752afad34d0d3e5412384c0310e1138de25e8e36abe7310461284bd184157c60628308abdf17e42fb8c40abdb0ec421755eb82a606228fec445079a3b4a8a7c581269a47fc11191689ab71bfc18249eb9ab647f4077914e938327ac4e182b9138127ae15f82bb13d557a616182c115212a1616182bd1509579e7d28370abcb006c06f5067811a419aaf1c0d71da14abe37192aeab07101c2a6847906b2560c26d55e1858e2f1aaefc38b29c63f0c81455dd88060ef29abc1e726ad576e407868d0b294b0e19792c2a597033c965477f881e12b2312c6250efe0aa2aecc65b22394fbe89b93eea42302d403a51bda37a2072613c45308a23c322f8d50d033e38ba13dc65b04f5179e61392110bce17f42f88cec8bcf48442f38cf8a4a7196492945e78b26) (q (ReplayFast.packedGroup 6 0xf349a680d50a1521e628182b290e30804422c00d2d3653d4010483ba1c2587a2aad27b247e18b4879427b801a0d34a82812528cd066e04c86a0813706044b74099801a40ba04bc26b277102260f295a4806f19647b54035897a3d6a019c00d21e6437c0fb969a8053059409e819a80270034a2d400f83964ff2006c029114200349208845001a003c43884f104f6003437f91d50136025c2a4827b001a1bfc8ea96391076026404b8089006e00d401988c72c0e067429286fb027a142c00982790aa921c613d800d0dfe4754b1c8037118e395a422d2d110f221c44224879801a490443e487181ce003413d963911e200dc01a924882c70af486c400f801e12c400688790a66451446c8097011200d401988451aca132c25f819d01ba22ca007c4b104f6003437f800f1e961b6c34e869b02c6065c06f91190b4a0ea479048658afa4a6a0b1c27b001a1bfc0b186f90a4e545a42ac517158d212618683308f9b1314b2347838d0e1a3c8c6470f8d1e49822a8c65d20550b3e7588e570b663afa008c7011f6900369688907059e0044288800d11b2211443e84d71e1620743ec852510aa05fc2a942cfa476535448394bd0022003446c84bd11e250c490788150ef2447c45f846f007311cc8854011807200442a88011007200341d680970112474442440118072003404d8089059e00dc13d8033173600e4008870f037e08ac17d82210562003404d8097001e49b406e8549024e3b52387c039068e06f404c8089006e00cc13c8b9b0aa30ec488542cf868610d20b1c27b0132022445a4039801e00e406f40138136004c32d866107a900e642288bf001a241c167816311b2144c26b817910fa00e486a8550807314cc4388039006a13dca6c88d082c7003446c8513120e135c1678179237a3bc2071c0e302c61c3a167c00d0f9a212427b84b111b200e401b8845059e3994483887d117e1e0c432866525ae23c40e283b1007200dc01a80331ad237bc07e8e228f0717843c1943090cb3bc440d87f1102a144c3bc8039006a21949d888f10d7a288425748658d261172167c00d11b21f3442484b10a66241c43e86af2c7622fa0e1c28103860b3c1444849806a00cc42447cd801a00d4019923b0d821f34424cd6510890036006827b0e0200dc019884911721bec32f822b10ca2e6a45cc00f1c09212613d87010132022413c855510921bea432d4bd0c290036006887c909309ec380856b0611155601b803300222e6c2d181be887f14747ec400d806e00d4019800d09ca21142aa843f119e039c6f68d5103ba212221fc4eb09ca12c41bd8037006a00cc778843f10ca039c6f681dd1aa1155613d8701013202242af8555116b0c248c786fa90cb12c477884eb09ca0dec01a843f01ce21261d88dfe887f207439f88150ef2152c01c80351166212445a843f1bf20a1c43248b581c637f40ab8104887f152c13d80350066003c21f88b51b05219613d923d1c060be491b4849807200dc01a8ded1ca63964071843f880e10fa006c845120e09ec3808039006a00cc0078d651092065c06f85270df6003446686052a92205440d87e105c621941a385a3077121964668641007200dc01988c310ca0c9c8da83b90d3a1a7caac928890cb481492188c90cb62192006c099012e00342b19214909300d40198d6501ce158c42448b5832e037a3a6c7e30e9922b62998f7c90ef199c9bf47cd81ba13da22fc5eb10ed10fe29c87cd1f5a414c1ac843f08bd225e0bd940e910f196c37d48778d56190c333914690eb197ca1d48739f1e54d2431c651253d213615c9662909300e401a8df91bf611e46fe427b84f62112179d4df1bf509ee42488bf05e600cc01a827b1b06003c42480df247a00dcb0388970132025c426810d05ce52f447885b32092586a426c037006a0b1414b82c510fa0b1c71d888684f700d401982f31aca2124480886309ee14cc426800f01be12c49688427104a21ccb5b86cb102a1de413d843b08ba1464456427b81324b441d88089006e00cc009801128d209ec5cd48738a66003c42480df006a00dc50390df285d21c601c8037006a281c877486380660bcc44b92d1006a359427288d9030a144c258884d21aa154a426c901120d0bce480890710c60bcc14180970112066c09e8179112e026417382b3109a039c4684863812e02240d1886325a10bce04b808903464b44179886389ca41cc8a242f3812e02240cd813d034614ac0bc884925a2240444b8037006a21cc14b8a07247652f416286a9285e0bcc26884c511650bce00986cb102a207c3bc878f05e6454437786f110c621c4432850d0a12109c873937090c722e44318fcf037a22d2439d6b710ee21d44a086cb102a1de44388519084e21ca426cf73110d212604b8089109203740cd4849a5a2240444b809b012e00d40198d65247a138427580dd11b206146f48849119e120c2a48d82909300d446c81851bd200cc6b284b1247a00dcb03809b252e212414b923b058a1aa4365908d103e360c3c7848305e60b044264849ad6e1b2c40e87d910ee21242418f7ca52f039c143884d05824a5a480d2411201380e01c8037006a380ab5fc6b70db5545e007943b01bd240604c808904fa225c04b8037006a0b9c480887d04d6478a701d5171c05558e3219562ad7b064ca1656bbad365ae610082b6ad6f) (ReplayFast.packedGroup 6 0x34a4d4e05801a51fa701c00d28c537f600693a49bdf003482d4423801a108a6f4c00d259935a600691f89a470034901479d801a1e7268dc00d22b53466006913c9a2f00348a64d15801a42ca613c00d21992b1e0068f36954f003480a4a21801a4072507c00d1e19281e0068f1081470034051496f801a3bda010c00d004125160068ee8920f003477947ed8fea1fb2480c1811d7523c613588dd858205f417b48d9a90a0a6a468c099218d22f645e89f905862a22467cf272bf64e1a466c51b0a32283a464c659079a148c9a248c78af24c8422c875a918717dc378832f11661a2434591c124cd22fe87c868b235922e6330911c90c7146419788630d121a2c8e08e7a91674c147b3455589a2155243cc6530c8a2a9a438c58729611a6629886988c5718ac92f474d8d5e3f62315d0330fd1155698292b08a030aec15c8a8884f723743708c3b04f615543a688a50c5621e400684450a421604861904721ca143410081ff0a02107c09280210cf617341a0832490770804158474d8aaa11143708c3b114a2374617883b079a4384a8293ad0216049450e887100be1d3404c88b290e30034a76483b885e003460485550a42111413d86e11876229446e862b0a8214f46108e3b218628745558063107613b4b17931f08ea143481b8079024a3464688802108fa0c4c68b483b981223743708c3b04f638ec50e90c31556018c61793890e9b30fcaf785550a42111437386e50d1a1ba441d84b108ea0c9c09d874d0b2920eeaf78c410dce1a1c37486c7102a1d2c09d462b8aaa148413d86e11876229446e92eb10e20ac22aac00d04f61b8461d88a511ba18ac2c08555079a41bc71d8201229e0cfcb4d8021024a54122aac555085d18ae46e86e1187615542178c3f182e3094617862b107609ec71d90c3155628742918699178e06041348f251cd2348a459c3cd20de494c0ff86a1083e1adc33d483b982e31049b188b28c571b8461d83cd0a46229446e90e12a9e142c34f844b143a048c83792532a8230840ff8aab10761a645e3818104d20034a59906b1a45155600686e1187622942aa85410a7e18ac32b88b9079a5a5c21148b98dc230ec31586570a3e22e487b8c40917318ac45288b50aaa14f46108c17096e30243708c3b0c56195c28f88dd216a2f1c29f827b1c76430c50e8aab00c621e461f82690dc230ec2c086570dca1ba48238c1903ca4da410d8b2321961db2315c5550a7a308428f8c17187e1b8461d8c2f0c56196487b883b988212dc459462b985e305c13d88dd18120d4c1978e3b18121b8461d88dd218628743158aaa8aab003461f86e11876229446e883b0b0215541e690e120de1a74100969c8aab30fc41d851f0aaa229445a8c410dc230ec2c08657182e1b9c28390fb0bc21e0c25b9611184120ee006851f0dc230ec45288dd185e20ec1e690e10a161a7c091906f03fe108a41dcc170aaa3024343868d188257bc8a995c68faf18bc15795048873107c811427b887205dc13d86e1187623742178523079a18bc15790208c5f19641e6934d0c76161c824443984f61b8461d88dd085e0356870954f0d3e035213dc4390dc230ec45288dd0a3e18bc3eb844509da11d441d827b062a14341578319128a1adc824483b8cae43da3ebc62f0a7a10e461f9411182e14f4610851f0dfa1b8461d868d21ee00dc32b8c09185e56843df87e50bf6571a317c51f08721bf43708c3b0c5e1114276883a8c5f10e42aacc1711ba1bf43708c3b0aaa287428f90f7006e195c32d8c09185e0d4c555832f0c57018c03c8d148873310421c862f0c5610e4620853d184213144bb462b88723104315862f984a135c4bb462b801a10e425886e11876229446e851f25d618ac60b8445219e43841e98f0d263d18ae21c8abb188110e63158c25188230fc3708c3b11ba18bc29987d7182e037450e88b9185e195c926870305a62c8c4bb8ef108723df245cc0dd143a310437386872bde4b4c0bf89768faf05dc29988dd184a31043708c3b0d0e42e445987d7185e53342c08c090a460f34929934d083e0abc811462f8c561b8461d862f182e1114870842e91431af427d462f91ba22943708c3b10fa18ac6208c3f116630bc2c080d5085d18ae3158c3f0dc230ec46e862f182e111406e8a1d114222e461786570b023d5c9269253155601e42ae8c0900c6346245ccc410dce1ba456348a1943a05dc28f8c3f0dc230ec824825b0b0e172484485b929420b9c38090b5006e195c32d8c09185e2aac03c95ef00c63472317c62b0a7a308428f8c41187e1b8461d8687217222cc3b68c2f0cae42d437d8bc70aca18bc50e93e312ed18be46e86e50dd2047c0de814d056e2aac02f81e5219118ae46e851f25d630fc3708c3b114a21f450e862b0c5e305c2228ed5219e438415783d107a6211404c8c0929c24bdcb48931f1e8e2aac03c84df00c652146108d1b1a2e120c688462f91ba22943708c3b188222cc61794e1055e22d4284462b801a237428f92eb0dc230ec452825b1142305c2228ed5219e048c15783d10c5618bc42280a3268642d499594029143237445286e1187621f46208c3f08aa228437a88b3185e160406a88b50a0e1a841e890fb0b7e1d4245ac00d184d22ce37395ef0f05228637386e118761ba437d8657158e30ba43ec00d023e5aec86f40d58a46))))) (q (q (q (ReplayFast.packedGroup 6 0x2652a31c57f26b545ce0e686789ecb45cc7b28434a8b750e450754318bc2529400585a90d3e1a6c3c2542fa2fe56d29fec58503a2379a9f9c6e3172d4fc635f9438933b246c0be818113394fbe03a8230a7db036c507511186924444aaa523b941e160c6fe4b498b062d220d0c08f013e0682644cf612871264691d899119114fa615f82c1139d4f8e28c91ac944b146451252b19f8a0ee2624ca9305762dc25b9c5130a2a31224cdca9505762dca2a9c5170aa5260e4cd84c9130538c63288e3094eb41cc28749c193824ac415e82c314e9311e28e8c4697632bbc15d8bb097531b8c5d453cf9daa105c9d64c938a32324a9dcd27d052d48060c68525023248026abc44b1aad4ec680b8298a75b111429093a5aa3e03342865389a082155a909d62f053903b635f8299053607340769212a6cb111435052d38b164b4a9adc94522694d16160959ca67b4fcc649532182e658ba98cc2dd05be028a97cc299053a0b7483c52d38b124902968c549259b05c428652cb8d3e16241a6911891b3236415952b185822702953c69f0b9612ba09bc2c102fa04da94fc34d2cd94a6e26c8c20a52f585425b84c513194a5694a8cc109ae266294ac4bd27d9499e0bb80a2a2a317fc8a84abb8dc62aea92ec5872915432e06f95e501de432a924c53d25f13bfe32a8efea483036c010523d8a3e15cc2a0896ea477131425b8982853f0acca42829ea46f072ca5052278a2a144c6235215835a41ca907d0731f55480e3708cf697531b845d451f981960a728e0c0d328f1454e16d80a2a2a3181467d4c01858254f2508d0152631234606680de919b23345088c00919f0f4caa048c982fe512a461cdef05611a5e268918c81c3232450e8c2f187e192c59186af22a6470413d80e11fb2144428b851d184a302485a865927d230ea070d15322a220543f088c9143a0aa461782c315561a5c1548c2f164630fc8a99151119228741618aab01c2230c61a897710261dcc32586af1e0a15d434a888b1ed23082461c81b0fe222942bb80db27664ec461d88ad8cca2342070c8c9143a0b0c555915322a220543f082a9185e038434bc2c5056207ec92f8c3a81c3232450e8c3f22a6454440e87d910261dcc40a87790fc22c8c61791c1119e25dc60b82c315561bc435784d12d5a230c22e8c21181210ec34b86bd0a461984350828b216a038461284fd115a3cd2467cc3f185e456461a48c9855230bc61f864b16461abc8a991c104f623247ec88cf22cb037460b48cf8a22144c28c8c2518121c0446748c9a2a60aa48e080dd0de230fc4bb9151103a1f6440a8c2f0c960bac60b84d121e2230c1938c090a62233c3808c2522ca23241069386a3830aa463291c1164609ec6178c3f143a454c5e3864b058245443a6881f0a2e147428d878f184a302460b897702fa3f6c2ee82c515563d9cacb9652a3a3439c08d88d0a3830aa4a54811f1c7646f4886817710fa4e1a8dec11f1c7600cc8c7c1772219459e0b48f87033943de221852721ed456e193911789be59b287bc4df26b542de28f90b495770aec985497187a618da253c44b222e515c27e909b095a129c1b69104918f01c4298814c8553310461582a8855743d4b0942a996461abc4638b8115760aa413d82ab185e30fc50e864b1fb2454428885170a3a20546128c090fea1c042229653006e2aac61d81e7216e036c1dd951e85572c8c4638b8115762dac4b882ab102a4542155c77b055630fc50e8bc72d0604b47ed4c0f8e063c2255dd15b118f0374154cc4118560aa48b38abb04f630bc5918c3f182e2874357864b29890aa661582a9231e0aa45c091671646305c5e39363096e45446108815292a1dec87b42a99702459c60782a9185e30fc325827b1646305c35788b30d8e431460488150a2630943808037118e30ea154cb8122ce2dac6178c3f1646305c5e386af05023bc44598815103e30243bd878f05520bc40f2825d04d247ec5555167a2ce31028c7d363096255e429e896ca2cf30ac5c08abb05760ae48b2c6f10dde30bc5918c3f182e2f1c55588c30d5e30243639653102a207438087e121e21f64612925f064e30ec464c6f1238a232434f841324a5456e5c082bd143940ce0cb91a3206655e255dcabb182d454e61795ef187d454636486af164519c6337867101452dae8a78b0d229e57845b544158cde489c20a8780a29f2e041638b22a29b3e944114edf9dbe1f2a8a2c0632c4530b628b8fd8977f11a458fc0db163d2df60be85dc963f3b443504a1784ee38924b8c8e316fa30b45df8a1712e2572c58f5093811a424a89ec16701f1448e9e7944aa1ef042cb3150ef83ce3fea86fc61d14ef30ac75e45018a022dac15f8a76a1b309dc74350d58d3e5a12869c0232991003600696aaa19b003494a50cb801a497285cc00d2d4d42ce006969ca0e70034b4d498f801a263a3c2c00d0f09416e00695fc986700346195037801a5572819c00d224540be0069164a03b0034ae15015801a4b2a768c00d1da13f2600693f09f6b0034af149eb801a27aa7d5c00d27dd3ea600693649f1f00347d54e4d801a39327bec00d1f913dce006933c9ecf0034acc4f57801a565279bc00d21a5271600689c49e2300349534f0d801a548277bc00d29713bce0068fa8894b00342524ee9801a53f273dc00d22cd3996006949c9c47) (ReplayFast.packedGroup 6 0x146c529533182fa51ca599cce50a2632ca56acca70a26337255fcad50a262afa588c74d169924fe599893f16224f145345019946e2df45644c8b9916039c4c34a35868a0c9c1a18a3513ba4c54357930d1de34cc4af7851d18c132ae19c92409687595c7ec4a358d46203c7ec87e30d121ab43578595168527ce1b586bd2cc50d168a881bd296227cc3028345270e2ed415d8af893e71814a5c860922a20d142f0955d13e632ac80c8a3528ce3bc440a877927ea2754b568acea7eb0d141618a5e93e70d1430291510c1227cca5c93f50016178436294312bca3c2c99384f7024a35a40108367256150c695f857f00160d1ca5d86f5037625149208367064a0f3c7b253f79e5e56229fad151037a0d149fa86050e194fd630287fe975717fc5d553e389d62bc6a81962694fb29641618af0946b28d41618ac493df4f8c4f782c314f94f8e15d82bd139d4aee55f82c3145d2dc695d89ef05822dc29b7d13d2c4d1c369c3870c93e74dbc4f982bb13a94dbe15e82c315054bce52182c117cd4aee15c82bd140548069fa93f6a22316241b3833708a2551a86dc4e522210d163028344a1a3022c9004f0bab764dbc9734cff99662e5c5ed8e67159132ae005834720b646d2387c447141d0d1638780dd0689324e4b1962717c5323600e80f6935714f499743458e1e002c36283452d9a33bcb6189ab191a5b242898f0b21a210ec21e96d30d7a3ed43504c8d9356134430484272d8a1b84b6186af24aa4f8cb6a4345a97250243048345257e15fc005949b29aa06ec5088c8d235a2d1e6418519196d0d166558cff0dc25aec97986af09a21c3c304800b0bc2526c8d68519168e0d14649959e98c74f2c8714b478be631d2387d6d10e1e18241a381bb001625148da8c632972178486d84e1168e12c4a4d92bb235a1b8467f4c6398c61974a1850dba1b6160c9204cff8be633fa95dc609068e002c0dd8945236a526c2f0857f257e436c63184b12d951c3eb68949b0c1252e4a04870f123e28d452c96a709a21b8495f8a2923591c3ea5c94092da2526c95d96d71956146c26894fb0e1e1b2ab6bd6d129361824a5c85e1257e5b64b6b8c8cadb328a4a5c94092d954aeeb68949b0c1252e42f089b513124bcc370851b25762654b6bd5bb25ce0964af281cea9371824b6b81bd29355b5e95f81bd15651c3e3878814adab17fc63656d38bfe3312b68c5ff19f558ae29e962aad9f1af41b5960eaa0303e4a808167060926ae2ff89aaad9b17fc65149e793ce29644ea8a091cce27cab65d4d523595b262ff8cd8ad8b17fc67956a78c0a5b12a0bcc830a3a297a979c5f31361245628c8914a223112c29e92f2991b505c64684d11329289632e9110912b5a9c44a8a24a67b4cf45198519144d4cf628d851d189528a6514933ca0334b9c80c95baad8f2cac28e89e4ad8b17cc52a56bba9725aeab61d4b90bfe2d6a4a1cb43098a250ab60c6ad0d5e2d0a5a3c6ad0d5e2d1ab5dc5f316bd5616ac280a2aa3f37d40808d78a67b313428e8a34906305bc4185227856235041734c4985660ac408b94ef0145048e09193330a1529fe999910c9337266c15f82b914fd311ea8f8c489447288c6234c45988a4cf2649c5831c0531769138c9318b937269728dc907715ade65384d1135d5aae65784d11365311e6238a2ead4f225451853e989ae26ba5bad3e916ea280a4e8d6a713a20afc50256a785820b0c54a569d969e132459b4d8b824a4c9a4c1cd8b13055a6e1618a86ad0b007406f566d8d7a0dac27096638886583ab23cb2f0a322cfab1dcbd5058e2e22b11cc710a32329aa40d48116521464599561f96a2144c59c54818a2a144c592546597de144c5ed532f9aae112ca46932e95fb2d542648b3e94cb5194a408a9c94c7299415f82b914c5299657e82bb14c927764ee85170a3a2ca24fec9fd146e146451549fd8a36147462849fb93fa146c28c89fa9447146c28c8a22ac2b02340ce561185825842618cc310209584615f89d8abfb192467b55fbaba2037a4eec9dd0a2a278aaf7d331148d578e1978bd4abc31b8452d49dfabc22c9428e89deabc3146c28c89dcab771af4add55c3979e147450155b583023f8aa18c0db2861569629e90f6ab4315fc4455599943a14746044aa584f6309450e958b155521e643c8aa50c9230a2acbc66120c156562bf94deaadb3ac41c38d80a53f4a7c1b6960e96eb0b0c549470d8e1a0ae415f8a828e1b2a6415d8b7488b71abc365870d08b5557653882c313cd22fe9c38ce317da2d4c56d886d1745116e22d88be9453146c28c8a2888b71a3c22d55218a36144c52550b1a0e60484858551f85720afc53e486d83ce21b2a8bc0cb1c9153f606594a2a9eb0cfcacf54eda872037a655c5f31955526e2f98aeb95d6526aa6fc3492b3d39964a284748b0b522c2c28e64a9b341cc283537b83ce39e2924c65f2169325684c92e524912bae321864f15d5317e4da864912692dce5b98c5f0a32325264cd37b19321454626537b8a264deaa6ac6e11a155326ab68c9909ae2622a62c42d1e5952e6a5c94b0a97b22d49b454b9a2a206ec2bf86bf001642ca304c6050c1230faa59d09929fe0f52a33c4b709a2519a9fed59f0d361a7cb0580cb01ea02740b993fca96318142f98d04a93b092c845549b99fe1924576547f811a028421a54678c0a)) (q (ReplayFast.packedGroup 6 0x3a0c26f89d9057e4aa4162933116a6540c8f1403d8d8a09dc32186af0d8e207c3c7881b05c61fc413593b32bfe2374340817b1d0619ac01e857f0c1a222c51c4285875a190c16691a7068a1abc36388150ef61c3414289c1264e28343c18cfe850b1abc363881d0e7e206c3f886c50ffe0a149d98b6d18361402435c2c30266087a280ca892b4200fc2808a8e850b149c35786c710361fc427583470ed23af4a81911927c618346fd843b050a2f823ffc2770c861abc363881b0fe2205437086a3033e4ecc3ff886b2606562c5f7486b9836270a3ffc7ff10d618347438e3304ce224e0bf8a9090d72fa4ac58a948fff270c50282670c1a3a1a1d6c2cd068a1abc363881f0f1e20543bd870d075a21ac993834513ce05f4ae287fe90d721ac1d682cd0e1a09dc8d383450d5e1b1c40f878f10361d8444988bf2d4a237245fca1913aa00fca4148938a4e13ac3b48e8327c63232435c3ad0e1a0b348d383450d5e1b1c40f878f06da511c3ff932706da1b140cf8e331c5e0ec427d95a10c351ffe7f18a82875b0b3438687ff234e0d1435786c7103a1cfc3708a09117e24fc5f69431075a2f0c01f921717c614060738106875b149c27587692a06324a1b6c17d12b90b361b69655059a259a1b6c9bb059b0db4b2a8500807b186c479837b076e0e841d68d731d0239fc01e940e82f70b340bd82f48a030db428091a70e1a224c435857f120a281c64d8fc890d709dc1a286c51356186c743826510d62bb47019175003e074a4d5c4e52d4a3a0a449c34501ba0db43868277234e1b144d588930c1a13e47418af1191b099456749abaa063a1c6ff826501ce2b3a449c36d0e1a09dc8d389ab04ca224c66849ab90d62b3c5768e0301ce071400f801d03a603dc6f6489381ce21b6a818df286db140406e91a7068a1abc363881b0fe21b14386827717fa4ecc436889316da0db41338bc710bb00fc0248d7286db1af442e8e0306da26aa5b6c2770c362a5444bc2671d0d224e27296c31d06099c54a486d8d8a21b444984f92cb5224e30695031d0e37fc13380e7151d21b65f08893152a039c7018267191a37ca386c1bd234d140606e91a7068a1abc363881f0f1e206c17187f10d8a2db40de82770e1a190c13593b32bfe1a0474186650cd613f427b83a125ce0dec1d685011d0223cc73f81838306225c17b470d8e1a21b25b6c0dd234e0d1435786c710361fc436281bd04ee2db49d996af0a0256342888d931c06281c00e8bf70d7a5b0c4cdc36d09fa502a280d38713365b0c27e8c4b0a015b0e30681bb1e155abe36284f72cb72bc4741950f84ce2a3a5b6cbd90e1a2db20c5ce710315469ea879655234e33eaab7c61d009255bab2ac6432745469e1a291a6aa7b037427e550f868a2fd48d3c6af234d27064e09327abca23449934c4b807e312a981ca91151205fc01f8e331c5e3d346af521789be312e0248d809473067c36284fb15e228e47174be78582485a5a9cf8503620ac259dc1d91cf924fe28b92b290ef1b3440d881f05c61e3c49f851314d62d4c43b8b4e927f24fc59d4b7d868a1abc363881f0f1e342c57a8a5b16fa26da54ccc4b0a2a325a3c1c51b0f0654f2513ca27149d22fe3248643153121b69c386e10d5e0d1445f886d269e192462f8be715052db63708345153222fc324934e94f30ae415f8a7895172a2c15d8b6ca5b3199cb18529f8d7a110c26f929ea56f0124953c3811b09486667583571851245603580a28b6f146c48a42858d5e15f433392b7050a16da5f3c2c724312f2e324958a94934c0c3708a8f13fe5b0cac5959d17ba2f2c275910e9473543c51c495d94120614524491992324b644ae8be6894b02842525077814e41da5a4c57f1691038636280e0a3a331948e851d38d364a9a43ed1d310f900ce8e9803290c7132443155db8d5a5952a9bc0a72a6d47f634391fca5cf183497355bb8c1a56ea007c58b001d575630896aeab37148cacd546d803a51b2a7ac58329e9369e0288da69e1b37bc78655cb8d4a576a7d4d1a11f513b4e2918ed285df1bc417752c38ca24b0a9dec6532779571615c95caa69f144caea46238c86188a252c09509493ba66328ee8a0ef009c83b51fd8dca5712809c52323f939c60588e709eaf4d3c7ab4c0ba69e404a5b7c51918152196ac7905a8d631ac44324b59acb6192c3218b589233280c48c818514852a06a818dfe93e30b0c56149d393a60b0c15d89f093a72a0415e89d294f729ec54682bb16dd29ee15f82b914f5272e4e596c3098a5b1648882c3124957a6af48a00ad872a3c16189fe8f9b05fc3e65261887a4982b5dc2bf05722a024acc4d912b1272e15f82c1121a13144e55611ac2228341618a9cad5b0ae45cb56a78d3a43528c7c2c1057227c2513c345144e22cc5194f6794a60b045fa4b2581be0074066942b231e3d9a2edc3250d3a176a4bcc32d06562c944bc80e718854f3e1a289b714b62d945fc95cb17650f569d683d5013e44549e755ef93163af2ac4c31906a1557665591b4a7bf4f7c4fe495989822562aa3c44301b63f22a7dcb2f0a3a27a2998c2f726620bc2a4dca0d0a3a2f52998d3311acd11663518579261a11643f9546796a6144c59d543192c62f64a7d8a0890db2f6459d8cb1158a21b45c94989899a13644c44feb9fd6112c7e453f5992e145c51953c5994e) (q (ReplayFast.packedGroup 6 0x445c19386a320aa59b49ac86c9261a20544f29345165504b63708b4d13c62c74096864505821444340cfd90d5627cc5a7443f89b2131425889e1163610fc28e910f164d10fe16089430c8a1b845a1417b807a134406e80ff167d04b65a68b41163a1914b36926d1cc62d3a07fc6e1068a1abc096817b01fe1a0421f873f127219247ec898d0a362482340c0ff02f604b4357803d068a10fc364881f0f1e1c34340893921ba359c95446818d5e0d1436488150ef61b1449b93871cce51f221fc96701ff05ec096803d09a203fc21f83450d5e1b2440f878f203232da07fc03d09a213640bd8c17068a10fc01e812d02f6134435784d701fe1a043868ac90c921b8415f8fd9084e4f7c5cb470d82f61c32340d387171510fe01e84d117b605ee09686e1007a12c41a2817b0d02037421f873f0ffe110cad388590e9a144423a961326252166324864712511ffe35783450d92205439f84b10d4621743ff959d10b221ae419905b2aa910fe06e868102f604b435786e1007a0d1449289112d8a1924258886b2b4e10fc4aa486b8962256429789528e7f0b0415f890c8d0305ec39f4501a4be26ba0bdc12d007a0d1426c84d70a0205ec07f868110d621b6b09911690d700f409684c509b205ec1a286af0d92207c3c7886b15420374509817d0bba3072435c03d0a022176258852e8d031abc1a286c9102a1b8425886a30d02569c9b3885d15462dec60182bf270e567450a485d868e1da4b2185110e9a0b0415f89cc8d0312c4297934a82f7140401e84d709b2131409686af096205ec29386810ed22f1a340cbbb0a5f0d1c885417b8dc20d14548817b0c92144429795e91fb1140601e84b110ba58ac01e80dd0d5e0d1434086c9103e1e3c262812d0a022b3451d817d0bba331242ec03d01ba1abc1a286810d92205426b84d9098a04b4351885d10d621e4552486b8dc20d1482a8a2d10d62dd498a8b1090d71abc36488150dc24c34193926d0a2255ec3a682c113992176370803d09622b2c9a589cb0c9228d48854681807a135c26c84c5025a1abc1a286a30d9220543f0868101ba217488b8327240a2fd242eca4917751a065de8bdd20aa03745e695e92b3a2802145c98912e5060e4ab84c912b504b60de873f037a04b401e84d109b2305c1a2803d03061abc096885d09a21a0414586af0d92205435182c12b3a109c628428b868a0b345174183825a060c01e412d837a00f426c80e10d5e0d1409686c9102a1f8442e86a305160b04ace886b222e4154193920518e121ae01e84c50a023322145c6af007a21742628681096258ac1a282cd147504b60de803d09b203841a286af0d0200f4262885d025a1b2440a87e10d4621acace828b222e41541939205179d0a2e01e84c50d5e2f7c322828a90d70d1436488150fc21bbc1459117064e48147b3428b868a0a2c5ef412d93fe04b4501485d807a217426884d71939217601e84d709b213143408345037a309435786e110ba21ac82a92f10e9a144498a932324d921ae1668cba90bb1bbc14592f290b325ec26089688fff245c26089128d0306f4340873f868a2fac8d989ae8d0306f4340470da52e00f2340c03d09a203746538501868a1abc166c645051715e4782418389a22f6a07fc6af0d92204c3b982b905020b1c14580ff1fb505ee5ee8769177904b68ad930c807b00f45b2803d136e00f40bd818316fa04b213fcf750561060e0bd812d030600f48c793ce830704b40bd86af007a0d1463281bd04fe037c06682b3058a2f9c0c18a2684ff00f40bd812d036e06f45a98c65068a251413f955d0d8a55bc070427f868a1abc363881f0f1e207439f891d033e57040848e2103b20a1c17a41838a462c920bdc3450d5e1b1c40f878f007a04b40bd827f2d76060a13fc17b270d060ea3092a9276a0bc20bdc1bd007a04b413f80dd030632cc0bd82cd076f192c67b42cd807a342a0bdccf7068a1abc0bd86c7102a1f84166859b084e0cb407042cda746338a0c1c3450d5e1b1c40f878f24aa0b346358ca119e61464135874d03060bc2166c3450d5e1b1c40a8cb3260a31fa13fc03d0dde0374096827f274633ca13fc6f10dde0d1435786c7102a1f8413f85970d26463213fc03d0dde04b49d18cb083070b1471d8ba882f74d3c34793d4825b2fe401ec03d128e00f41a2812d02f60b34366881f0f1e060c13288dd13d1060e4df88f114e105ee096803d0dc20d1416686cd102a207c3b5878f267e09dc0c180dd0a020afc1328fe325524acc7438e83058a05ec13f83b710ba2daa1dbc3b709ca35cc07e886c82f71b140bd88768a0329c413595ff08be29bc306885d14cd0eb601f8d7283070d14366881f0f1e03740c192a9050a0b1471d8d74830709dc1a286cd103e1e3c40d82e3102a1f84362885914e229b4534826b2bfe4e1c902928d2572117c741861d0742298c33581831d010b3601e8b18850b1924781412d837a0d1401e8b591e062d7201ec6e1068a1a8c35786c7103e1eec3c782cd007a1c3413b8967050a190c49082c12c4a09ac17882f7058a04b40998e171b82426c7e391e316a64452142c3450d5e1b1c40f878f102a1dac48f893518be09947f1886b229500f616691a7068a1abc363881f0f1e0eb4142870d007a09ac4e09327266105ee30684fc807b09dc35786c7103e1e3c01e826b11ba) (ReplayFast.packedGroup 6 0x74c35b860b0db60ca42f0950302c633244ee8a4082c7012432187010dc210f42be8efd132a039c4ef93091606058c4f2457d8e020e4e2b789728653178438095fb1dfa16dc4e589ae83a7073c38087ed0bc22564a8186730c2e57940de81d3264e25cc10481990322011c88a8551065215f44a78393148115f62be80e70d62276c4df900b26f515f64ab900b1c010ca63708329133216dc2be894886531a9c487893d0652248a2bec43d0d4e1b8435a8281136615f433385b48fdb2564a8187010fda182c024898d12f23bf4afd497986a6265459a8979007e35ea3f6c61713c206f4993898d0fda32424f1cdff1bee0dfc6fc47ed81ce1fb24f0c673253a38024abd1df0f861d0403c8c30929f27844a78b26872700fc1c98d63038a315a358d1df0f7e1fc43588b2d129f00fc1c949499292255c4a749dd8a36272a4cac03f1aa11fb659b8aff14d21ac43f69356839f30fc3808cb7039e28f44ca851b007e27746628601139527764ac87012bca06f49938acf041225cc5cc819903ce011c6b549cb865a4bb490341cf94be256465b89bb2a06477c3df87c30ec21d0499481791ab60c2412695e50092073cb0389cb0bc2479c339961b0b5e00fc8548b5e93970c2412e89bb007e078a05ec9cb017a25ac27a855f1c5e26f44e9cce902fe298205ec96b09ea1bfc36d8f330d6e19cc05e91571d7d272e687896b09ea1bfc36d8f330d6e02f461f49c9a49e4af418449a9900e177a4adc0a11f7123c60bb96b1211916d61ab85b4876f2fe41db89a88f67030c21a45cb8b960a721dbcd0d2c721bfc8ea83b709623ccc36d869d1eee49a4a8187b3136e333c25f895b075244623d9d5030f6626dc25c8cce876f1bfc8ea83b71eee540c6fd89b716ca039c66743b79a16296cb1c86ff23aa13c42778959076e18440de91e5264e25cc34e8f492b72425c06f801d2362143a3baceb71cba16c476243b799661bfc1db87751ab60c0c060819d02ca0acc667843d13822eca3baccb311e225641628d010eea1bfc16b80df019a424477083088eeb272467b8775176527265a28b07087a27023bad6830eea532a3d9cb390f66322c6f649c18a361b8c15e91d88f672ce40e28ca886530ca43d949b59b020e0475849abad6210da4d4cbf91352343425886ff1e66462c36d84cf0d6e0e4430b86db0d3a25ea4d4cbf9017634321c9c51b0725267e61c86071a1104260de861c8177342c05d86ff02123ccc8c586db0d3a1adc3398ebf22ae02f44c9c61712f7555421741098dfe042405d846f12f63c9c217497b81761bfc084846f0df625ec7c089878cc60fa4b1a90ce92f7197421749698abe25ca4adc99f16a2337c9258cbc8fbb039c6f645a198ca2efa2afcf492579042605d86ff270625643698109130e28cc64b8c1102fe00fc9e0908f1dc2357a084c0bb0dfe04240de86a711e24c9c4e9897302f2157c3208f6b1565157e952889119c9042661d80bb0dfe4e0c2f0855f19ae26a4527817f007e46ec3ee81088abf23c4325832d270a573205dc6ff238602ec79986db0d6e0e4405e8c3a87231bfc36d86b70d3a3ccc29391190b421bea05ec0df003a0dd475880490c2e36042d28e5e8177470c276895901762d8c4da8cb114b2333461b851b087a039c22e87c30e8200fc08340bba38613b44ac95030176261c59c8c11191600fc8478d508177470c05d895b09da4cf44b4839112b21bfc05e81bd0db24c9c34d80df1eaa16a437c89730abe50aa4b9c3092c120c1205ec0bb0ce6470c4ad84ed267a25a41c889592a061bfc05e85690bdb168c37d40bd861202f466789b72c36455c01f8d5101ce2d921c8cceb18d6330c61492190bda0ca41c849698b26301430b83530bf63aaa4adc4ed0a52256c32e90b492b7409cafd40bba38613b44ac95030dfe479c4ad898716723044645803f1aa202f405d830892b7479c30585e109da256c99e925512d226a46358c29007e0e4a4b4d1e70c1613b44ad8353267a470c4ac95030dfe15bc2f08c0521e2200c69c8309017a35ec92b8993087a4f1c87c495b8a5213b48f3860b0dfe3c9cafd49598d76037c76e95e5019e032c14d829d0d4216f4a3b47a58bc615dc55b439386520e4c3d2846292af0ca41ab839089cb139464a4955939214745564943999213144d74929941a146c5ed40ff888a03fc18a850c8307060c26b84d117ad1c3629e909908961c3248fc6ad2981247659f851b13d1245e16089e8922329a42898a6a920b071469248f1a7ea144c28d8a46917f13cc72b4879953214642898c6090ef1b2440a87bb0fc2572a42ed1fd1fb1216602d8057232916563f087790b2a1a4c23047ff8c9a58c4a2594cd0d0a541c11d81571f2912de25b88b285570aac88b473f8c1a3c2a386d2e525911a0629087688c8f0b1c7e8452f8a2a2e0a26cc1b71c9905ee3708bca825b53d450740ff888a51ac76a403d81fe26dc07f803d09a232cc096803d09ae136407f8ce51876445c193852720aa59b43b48c7f1a02336c67b412d807a131466780ff81fe251c07f803d09a22cfc0bd803d09ae136426280ff09620d14096870d0a5e191c29387691645191ead386e113c62c744ee8b290582191c340452f89b21314258852f16351c365898b0d162a10fe2938768825b05ec01e84d709b2131407f84b1068a2c6421f812d1646)))) (q (q (ReplayFast.packedGroup 6 0x2ec88d89b5036e278a4f3c6ff2d7d279605d84fb0dfe277435b830313263d240b48d1504621684a3d49e38176157c21789dd0a5a363c27d8e64936b06dc05d822b223626d44f0c42f067b0cf48e59240936b02ec7ee8995085d0e469a58390932b14b41fe489b91a20ada2dfc69d064916c672b81011bd90e4e730839284df09bc2d785b11d6d09be72985ad1cb902ee02480bb04de16fc44d896d09f226545a980df019a0adc6ed89a3818a092244dc6ff2706037c8ee80cd296e5aa415b4807a68618e231fcf390b8243922dfc26f0b7e26545a9896d09f225246ed45bf84de16fc2d1859d037a02ec305863f03fe037c06682b305ae26d484589dc8c7f0ac4a7082d5268516fe05d861d0c2e161c35b94ec84df16fc13780bb0c7e06f40dd85810cae268c403889a934703049a4425584aa080a44dd06d0cae160444d426f8b7e02ec31f81bd0376160432b906d13460c04137889ba08e0f9444d49a38176195c2c09489211518fe4d185bf0c7e25b453b49bf8fda3c7c9a1858d1e81268e2df863f09f11fb631c863b00ba026231fc0bb1e6647948f38edd0d3618fc27a80df23ba15a47aa95d920da574231fc6ff1ab627744b9895b22be196cb5945bf93461fb430e85a3037a06ec05d95af0c3618fc2df8639100f080c137968b132516fe2df94ec8fdb268c31f80bb0dfe0c0c0b487ed1eee1b6c34e869b0d6e256c1748f210ea2094c2d186388fdb1bfc4d1863f0606201c2d187ec900f02ec27a85692bb257ea31fc0bb0182457c17f88070c3a185c35b81a50c7e1b6a403c1bd137d18fe17f82f9018213d4369856905361becaec88070cae41a430b858725b63ce431f49bfa0d253824d1c0bb137e277430d95af1345277e0468ff693bb1bfc18449bf92921bfc4df8f770db61a7434d8973037a3c824dfc1a50dfe02ec27a86d313ba26fc4b949dd8cb620924e5d685069d26d678e8ee0933f3cec35087850b0606fa4b4c5a51369133e11e82451ae102f67408e7f070235ca05dc0bd099e02ec4cf8969139618742d190b693b70b0c52d49cb92d21c0405d8f790db61a7434d8f21037a168c9938f1d12e525a605e84cf017625a44cfcf331d7a0d144cf496992d218740de93270c3618742ce85b50abe25244e0c997060125a605d86ff1ef21b6c34e869b1e4206f49938968817702f425880bb09f126fe14e829b2bca06fc3059476936b4f941a749a9900e3e14181499591a22f2205ec995135202f22abcedb0aae0dda4d4c6c512da13e41a28ebc932b02f4a9785a3132a3c742af8994932702344c94995932a02f4a9781bd264e1b1430d857f134716d418483010e02265e4ad93c11f0e10da4cac0bd0d8a25224c9c09d03392636126952305d1261e21791cb025925ee63290b292f30284127935c92eb16242ec901106490816110820492b306fc13c801f035e023c899935c92af1afc14c82db0d7e484a4a7cfa51e82579a4a4c61d037a422c26a80a10aa2493a49ec4d511e315bc18447ed89ea15a417e457da4b2361226ac0c521290e461c884d50976265a1c8c9a3098632fa1abc349085d0ca61f9906082c71bfc0b184b10db63ccc34e86b70722264a0e7c0a106ad058e37f832902c6073c36d86b70ce63afc1bbd157187d073e19481cf06ee1adc2d091e70dfe44cc397819d1ab60c2449e912486ef0ca437f87ed039e1adc8f385a10dfe24f48b3895b061215f4403809121aa2c7a0e7c673187e455c61086ff039e356c1818f492b7203041bb8ec3033a3adc0b384831c01073e37f81cf2a0623c470082d705aa11bc88e89491e920d5c1158308929315244a448f1aa0638044788d5b1e9256e44a448f191e2256c4a4cec306ee243e2418eb686af023c7a491c8865313b41c841638dfe058c36d8f330d3a1a6c4bd8f2082c71bfc0b1835706521adc8f385a1121e24f616d962f053a11a4491c5bd0d410ca637f832906af356c1818f49249d0ca633986ff039e540c024846908de11c488e8357037a08ac30b830906523d241bb4357809219cc4c385a306ae0ca2487c6ff12b627220b1c90f02c63342487c6ff0fdb356c18195b9018206742dbc1651da9058e0b186b70b421adc8f3860b2c4216dc68d86b1836e468492045b78d6e1bfc4ad90050afa02440b492d30612579c4d4457da24a0ba4b0a830882c7073c0b181bd0c2e3e14024846f223a08ac5cd4163839e058c63280db08de44744c385a3025a10ba1abcf39225a141a0e7c6bb05b20b6c8bb921282c73e2ca81895b06ee26ec0e780e71be237e41ab8162839f2c245af95b314e1058e5d78aec817b504405e8163039e30f43218c151436307c21e84f90afa037c06689c117922dfa2bec975183e540c9ff8b208413471c13c41cf839e02f40b184f90afa57940de93270412517473a45b5a7e2037a2bec607280d0e4e4da8ea6839f02f40b184f9189626e20b1c959039e058c1c991e70ce6455c762804924d2361c0ee8e5c8727058c610870102c617841c9860b182e10f4afd8efd18122dbc617439382c6073c4ac87010ce6455c75f8617037a4c9c1c94163839e2564a81816323ce3ccc339804901be00741ba8329069615448e74329a3ea278c3338ccb1366074e0738b6082c71c040e986b70c161b6c0b195fb01be033415b9091044a0c242b490b482c725640e787010fda) (ReplayFast.packedGroup 6 0xc0c03680bb0d820f0c14e81ab0a8651dc2bf888b29d9150e05d806d0d820cf41e184afa02e0a721e1c06d0d8206942219117241a3cec2cf81be833301b405d86c1067a1c040cc82f903220f0c8be91171dfa06f4571419981760cf4380806d060a0b6c0cc83c38d82037ca7681a5002a0a748bd857f23a657ec2a18ef68333149c88b8e85078502ee19e870100da470c05d81bd135218745cd833d01761c0477e82210456446c78e833d0e020c1406f80cd056e263205dc33d095e1c041848f91033201b44a48551127a02ea4a4d5a52bf512be9e59347067a1c04036830501820644774909729290f0e26f852712910cf619e83c300da46fc50386b923ca167435043c3867a01b41e186b923e50f0e036833d0d72479437f8f812bca472c2578e690abe277219ec3c313c606dc03686c1067a472c80a8997034a582a4cbc6c10b96265a4cad05708450cf61e189e3037a18740db842f0cc201b4360852d241a036c19e8d8f13c24b4c2c8855f132a26d47ee94771735278e03683c3085e1b044f195fb034a27cca7649e38886036c79d899f106606fa4f0d1cb01312726b5a8a8513e90f0e4f1842f078644142078f17139210dc37a86f701720ff21e1d1cb00da27841e189e58c3a27924ffc5a50c3127ce27e8b4893c746fc4f192690c3627cc0de8957173527ce4f091bf13c6186c4f2cc2b09fa4d8c75e49e380da2784af286bd202a13f4b0749e1885e278493480db0c3601b422193c101e6278c2388f191cd22e6a4f1c61b0a5a2e6c7ee924f268e103485149e180da222c8e592d28b9753b40d285ca936b0a648bd8300932f13f486549799f2251ba4acc6bd1da2177a4abd347249d25262b980c5082210ca432c06327791dfe161806328bd12be35e80df202a53b406585bb095d108e2c38a10878706ec2bf8a10876f251c0e289b2867f441491590e48553161c44540bb9e4a1dfc21940b7803a0d3a036c049017601b406e84f521c6004412682a9045202da154c0bb00da0aa406e84f5002214c4871824d2346065c0a6816f08450aa605d82a900da10bc008852b0dfe1bec115893c855302ec1db806d817601b479982a90b46149488e42a980da279c30b8f3280db02ec03682a90a6240cc1e1833f10f6380a1e1c06d017603741a78315062e40cc9e0944f28650aa603680bb0786169ca0e842e80db0aa403680bb2066035c4c3446d803a261a036c0bb206602ec2178531055221ec03680d70c3622d47d5406d817610bc29882a90cba1bec05d842f0cba14c443d93c1037a380c4a4861b00da4e1c4cb846d060216860a283fc855302ec06e82a90e021874615953a80db1bdc37a83cb1d220ff403686708afb103c21b446d879210ba154c0bb2066187405d846d2c9203744b68f090cb214c47938c2b27ca4e2415489b509ab405c4ab446d817610bc0cb9579082257c421943c381ba0d4a1dbc0dd09f102ee02480ba872315f475e41cf97920b4c084d485052d02ee08480bb039e0e448df897913c90e4605d81cf12b204220e7c1cf01760edc084906d08da30ac1c889e323ba1c044d484d517350e4632d911b07860e4475e446d839e042405d960113c1073e1db8109017616842d2861d0c2e279c0e7846d2bb1168605d8109237e168430e95af0c36219432b81bb0c7e490419283cb223610ba2d0c3b713e602ec0849565039e185c32b911d0a4e10ba0e7c6ff1352161c35b89e70c16168427693e5039e4a644b991670606030483449f38176042432d81bd223618744f0d565085d0ede08480bb076e27844f2958f12f127969f381bf1eea574a4f0c0bb12b3196c0db911b13c10ede05d8109076e25644f191dd0e0224f488549e389f6442a4acc1090176196c88d83c322150ede7bb86bb08de11a43508f3b2bb216040df4163850e3da2084c3b70176058c29381090b4e42d2084c0bb0212058c1db852727ce0fcc85a43b781760edc88546798e1645ec18143b78212058c380856f2799058e1db80bb02c619e430d8959144a10ba4acc3910c2519e605d83b713ce0e4433c835713ce437a1c8c3912be519e64ac83b7021202ec06d89e5037615fc4f186791eb1278e1db810912b227940dd85a313c527964f389758c3a405c5cd4959876e279c08480bb230e4b4c4ba895912f306ec1a0924092b318740df9017003e25e44ac4975876e442c05d43b789f6058e36280bb05d6058c1db494f93260c02478c8b90c39042605d88f1021206f430b911b04564a0c3858b9a91e306dc05d88f100ba490418a910b13e60f0a478c1b70176253c4ba88f0936b57cc33983771db525d605d84fb13ba56e4867494f817606dc11583c311e3278488543c389f611bc88e4109817623c479c83c3036e0174920801d062a251488c84ed0e024b4c084911b1f5608ac94189a9291e096c4ba43c391e202ec1e180bb036e01749208315221613ec4f289dd250605a437c89fe878709cc0db805d24820f0c21748f1936a06dc0de80bb11e2253c37a866125060c24a9c9519069a25147d58313135211c44f3861d186617624f9c661085d253e05d911b036e278405d48f1936a06dc0de80bb13e61bd437c866125060c240b489ff01b623c493991192596187433cc69d088e25144a78f41012619e42ea48f18dea23c24ffc1b7033a021c969894508ea1a8435b84fa93e7)) (q (ReplayFast.packedGroup 6 0x1a1c8cb495592aa146428d89c681ff148407f4c3d8cae30f24abc58d12ad1b5eaea86d698b30d249fe4c57889652ca384cc6523791a5e28d869682bb0574b38437f86fe1c22626c52d1f51312e04890b0933b0bac4ce484597c221123ebc7d701a930f60509696987314649614c37888649ba619c579263530c61338efe985333944318cb2983f19443258c82894f129c2998f5a9313262460ec6af167d305699985489827196c0fd90c71a8219c44034c118cb6446a55bd1fd156d22ce28c832f289a22ca602cadf14e6276449c87cd15a5300e56f8ab910c62b225fdc32f0656305a5fcc32f0b352f9e5748c71271a33ea5f0c05900ba142a5efc44522692e8e5d18ab897bb3814a6c4bd79e6e4d925e7c0ef2c1514fe29f83d1219d0f76b1883dd0cca5342260cbcf098a13044bb4bcfa53626625e6c0a11f052f2e222909712912f0e34f960a977f1b040844bbb85a6449c7648108975f0b4ca3d4ba982ea3b520e4c1c9100d2e8e32a864d15f12e761e69253082630625ccc4c927d526264fe8b9718a228dc65b86e3057a508a145c28b131213446094b8783fa230a2c2d48b0b0616125c1cb2714e52dfe5698a412c5233425bec2670d092deeac791bf00792dde59f8555128d2db65b6969b13ed217642e86e3156f2adc7ec485d96161abc42e4b6facda4a7a5b6c2bb057a27625acccaf16b2329a5b1c45d172d2d663e58ac896a3035c0db80131c9a0c84a1a4b4f81164e7256dcadb0a262b1259bc319166d09f6043809304fa0f8a5a6c5c329e52d262fd925e968b53140244b43ab1e283a5a0cfbf1e9e08c20f7cfb703dd17262e4945295375a8c5fd96a315352ce63338f5c878f0f1c051421984ce0862588c64f16212cde79d90869297135c4a54aad955a4aca59ad2ef18f92ab65568fd8929b13444a64b2d98ea19446764a9b84ce2a6a595c17f103a1f64a254b29a34232ac885463f8c1a18fa593d54925fa4eca592c43d09662dba590ccc719492c763288c4c96371a7c31b4b158ca2192c5c34b13836e4902568cad100c63162588c267228d28061dc840d1401282e1358ff0894f1af4292932f06d6129a4fac9f514160af45bb4645a44a19149484b098a6241cc1e4945128652c1e90f83fc96073ad495b8eaa944f289c01049f585820ae44fa4af18042405406584a895cb0f2c19b939695c7522c2c89098821304241594acf89ee57ba513d073144d25c63f6805b013225c40104acb81b6008418c8e64938327049204a99830a2a62548d1a115212ade34489e29563107c60c4a03aa425982426c84d14063b92556c6ab0d5e5a72552c51317392a8e5d1851317252a8628c8b8a953305f44e64a9596f20af45064a0383ca042cafa49d79406275c54d4a9181324d924ebca0313ad2a3e5bc828116312a2e19792c52b8d29fe08f8a7f10f92a161b28e8a94f31b2440a8a791fb12a0e84d910d02e60aca53cd30b14ef192c57c4a71a182489a537cc590a32323a4e5c471139529b66698a6d1379286628f8a1894db039c5b44a6ba8564dc49d246298b1e18a2534ca050ade043231ec5872ce6457431e49d58c96194c4ea4a67a5ba0ff2314c0990c52016c3f64a59a0e614224f2cd5f13ca38aa524c1531f2d291e08f8525147b11441e9850c9473028496a4a25889a4c0249dcd65127516fe517851326f22cca2c4c5890b7e1752500c0bf086925e65008a2519f118c65d38bef058e2d52314c673013218c4314809312f1176e2c485da946b29e45454a2f996e4a746594a2d8aee16624ebc2c113ad289e1e9832486c70c6c1b18c18944b192c3288c80943314f4771474d8e9a2d7250ad56b1969284e2fb886294131bdc36d4a05aa3e3a72501c2c3057e282a4dcc5e313712806326864b18dd27ce4a2955c93cb0e0471648a18d6e228204dc09b12a5278e3528f3c92774a14179893a93c3426c7d982b292bf26744af49c187a64eb24dfc937058659ea4dad59b0a4646a401049ab99be1324654499fa2be26fa101c203100d266e0818e32932f4ee4180498da372263a4bcc58d0fda3d0433d4957879641ba4a4d4750a1124f6b4689bc9117533463842d7822e0b5a2e5c6f705fe05322a8cd851c6603f46ff45438dc62eb2236c46d0c9e19343258ab088db11b4572865518d911b6328865315690b5e16b82b2867b4d64364406d809201b205dcfa5095501b605d833d00d90666244829c80db15442a1819900da1b0405d80dd0aa206f482681b70786263c9ec8fa50b1a185c76e846c8aa302ec0cc80d700da15448e5923a8aa315442abc017037d15460cc806d0d8202ec06e80d7133e405c34f829d28b23ddc9b190de88db19cc9b184fd0c3a179c2ab41998176066419ec011283a08ac6318010833306640de8199017611b437f833c8a87021c04a91c688db02ec06e89e4878706dc009433d83d610ba0ccc19901760cf437f8839085d0cf68df80bb0332380c23691bf01760664701806d140e037430d801d0d7a266a0ccc957237e02ec03680d701ba06649c3809913ca1ae44ee86a1027a3d4c80a4199817603744ab806d067a06644e092bd1e4a103c4bc433d92ae02ec30e86ff13ba0c0c0c681931355066635c91e481770cf4380806d0176066418483c30d823bf40de854301be06942278daf0b96582a2a1cae3222d0f0e19e87010332) (q (ReplayFast.packedGroup 6 0xf1e2c38429078d11663528a8708b21a4c9ea44598a261abc3ad843b23890a161568813102a00dc14280dd006e4e1c362893715fa19b43578281157600dc9c392a5123a11645994285806e03743e682ad102a00dc9c3891d050a252c2538a7292971f8492f8abb1765129e35786c5006e24741428adf24c2129c56942858a262ccc1428ade9253144c55d491d8fc2215692f8cb28f9b0ab440a87e10f9a1fc657c87cb1a091f3615688150fc2215440d87f1006e4e1c9528593265a1f34494891d256924a628985bf166659e4670491d9f9e2ec248bd12124be26aa458ce331b0a15446ff8dd502a6434a1b1c36706c521764a2819a855b1b3436486af05591cbe3978f7c90ab164c5ac43c78ce20f1a21cc3cd28090f1e32c913b0c6e53bc1e341238a620f34929954f023e048c21c483ba83637ba336c94b129a2e2a317c81d0fb2206c17188150f6242fc3ff44bd9076388a166cc2918fd0ab65aa8afd09a612f459190551695018632989e2806f164c8a882cd00c2164c01b82ad007a161cab3934c855b1b141668061055a1c0cb2988550c5d0ab6166803d006e161c0309253269a43d433281e52cae1b2440a881b0ef60b8c45882ad109a21745da42ad8ef619b45fe8a0d16f22a3cb4182ad1252042caa548b196ce2c6442ec64b270118be16686c910360b8c40a877b00c200f401b8587269a079492986650cda18bc80994411162245c42689f70a36217248bcbfd16222a72458cb6716324dfc53940378d8a0184166803d11621c0c01b48b180c20b3401e8659173a1a7c78d90e08f9b2d843e58a72857b443c27582bc87bb07ec91342cd8b26454416640d58b0e196406a83cd2b3659cc9a681f90042312c6f442cd80c201b4166868b0d5e595c82a891d167e109c57e9394859b1b2440a87e124be0f74030806d059a41544588ce514b62d944db87cd199d22c603082bd00d90b36364881507ba0b3403088b114b62ccc685968306562eca458c2cd00c203547694853884e01b2166c3dd10aa0b3442948558d121a1c3578a7316aa27a464586530a2e278a429c3dd00da01844299055252a215448b82bd00c1215615e8a5b19ca2154685485390a6245c03086c507ba214c3788a290dde26fc9518327110201b2429c3dd0c5e47f44294881a3fe10a403948539fb2548451b8c2d193918be37286ed14f10f76036842700c10cae632806d084210a46f78d4f2b090af61e6844520aa433ca828171289d03560fd90c30c5e0352030c5ff0b26018419586ef057a2cbc8d98c7e857b0cac3778fcf0b260f740db8061116228ac63c82bd0b0e2e240fd95410fdb0adc29bc3d3024a0082195c5930656307c29b4535864e28b21eec5ff0b2601841ee859308da0cac29b4061a2a20182130c25b0fd90186362832b00c200f413085350cb61f46381924c8cdb317c54a453f97ee0b0452b4537a6262ada29ac32b00c219449899611156d098619580610ca2287c55b82610d1214fa130c6510d9220543f0859b065e27c2030c32b11020184130866d0d1215e436489b70a6a296a130cb5518663392030c9550ca24c4c55b81b71f9e098415e85372186439c16280610cda15d4aa08521024a140c422466d8ca2381c39e86af09ae251a030c6511f9e2d544d28ce119ce1abc15495491c0e3304409869500c114de5d38b0b176a2544aa4853589ae2caa130c61f1496297c4f4885314ae215c49095490d5e0aa426b90ff1eb6206c520826104da14d429b82e30e6258c43e8866c92ab194429f85750d1215e43648c29102a206c3f082e30b360cbc4c48c7d196d245e4ed8af49103194419591fd00da4c4c55b8c8b0d5e381c3648695102a1f842cd8327065e28a464586af0d92204c3b987bb16da1a8c290926d1eea2dfc1588c05058a0b0c7b489208a7f1944703873d0d5e2bf2195c5ff122e00f429f827d0656196c0db91fd0d8a2f545978a2b1906307c35782c104d63f5cae48fcf1e0a451c4fe81c118f215d433289f32b461e0229fd1fd122e00f4195846d165e320c44086af234a20543f0859b064e4f94362853f088a58848da8f4701c21874581491792aa245c1958b2f0d5e3c142bc8a3318fd255632090b6922f0cac036846d2ba23f3c48b84eb165e31e44be8b6f18b603dcb13491788da0cac8fe8881965e28ac64189fd15721abc1618fd687bb28ac1618ab8865717fc440803d12aa196c13e81b70ca2245c4f980e10656166c3f387e50fc21ed440d88030d921abc9ac940929f6161c1ee49178ca227f455b89f1065e166c3f2881b0d9259d4357891693e328dc1608bda92ab22043289611156e505ca7d949b0d5e09ac6354881a2a22204357806d0ca2381c3648579102a1f842cd8327065e25545bb8ab713e206dc65988fd13e5255632888810d5e1b2440a87e10b360c9c036926b0ca2220435786c9102a1f842cd8955156e0cbc5148a338cb642da518ca31057a2e3a514ca3705862b224aac3270d5e01b438085110df6196c9358a29235625524f8c06d24d627c45194b77a4d64cf2440cc8f00da32440db888113e62dda648c663216d323e32894fb156e322c6088b76991727a41618a7298fb55fcb184c6f84ca2ba2636d6b7256512de35684b688c30cbc2304c6b8ca243fa631c58722693186328832f10ed317e16082b913ed21de35188770d12) (ReplayFast.packedGroup 6 0x1044933455382fe154a692cf372b3d34560e7938689e7308c279861286bf414c1af8ead0b663942503c12b1ba9064e0c980a2839f449c1008c65140e2fec0e79566878f0f1c2834bbf85a62efc21c4a078b0e1afcabb8c6505a64ec43508a0711b1073e2c08dfd039d342eafe8ae89a1301b401e4cff82ee346267cc6b7268133ce327939099db06c4a704c078d6e301a588c60516212fce3af876c952731bc5f98267152533ae36486ab1869336ea5c8c40999b35e472781dd1d4124f622c893c933b316c63c924b165d257618c87849237246c4ce817f17d10db64ae817f06da2fb2663c49301ed081e9c38206998b0a1401e4cc3a9722ada5cec659173912868238c3d22b90f6e35392fe843f1a9432a87e10ed61f6c92183db043d12760f2935e893312642508f3a892f127424b8f3a997f43f41178f1a97b31ae436e4ac58b82458a104c09f0116027483283b1041128960559688839345fc0e4942e92c750e45128a0e8f47127c07d44078e6a1e6424184071a921e8a49ac963124a09ac1328934951b2b14135826715192b16562826517b1258e133826512c532f6133826b15393236115827697c73234a878be2997741842174c9784ee41940628c96996702848044ca5a92202747f74c97814256b264ac6fd1df9324e158824d244d181e30385f50c0233b2648d2292579323e32e8efa991b09ac6464bbdacb205fc0be8bbc9917028c80d81692b6d31f66e78d4707023732018c02b006235f263dc40b08123aca4fec16713f931ae209867a96ff195c5bf4c5f8a4a25224f8c69d13e122de72984071cb1213e427851b116d23e6005805d00b6188447c4bcf83762f3c6fe4c4ba3aa185c36c4c33893612246f49589256130b6a5c8a9a980f182c36c436386c6289a554cc0714362aa41328efe946f1aec0dd8a36985306048dd4c058d76292c06d8a7897871a6c5e14c0389de3dda5fdd17f28ee0ac2396c72d06092f3e34f8583175d06e60dc80209777184476e4baf8d822f3c0104a2981de2ea47cf81d080df53e41808a2905b201ba45cc52311712ea636094ac91c31aec4704a958d762a525ccc65d0b022e725c5c1e51e012dfe2c0880696ef19945ac85be96df4dcc2c0948a96b316049294b2d8c9e46149c84b2b835650ba57eccef0c2a2a6c13b8afc919f16344674afd8ce62bf2491c6bf12452bf6b0e8e9495cb0a5c93e830495631a94718472d8e5a0c0a54ac6fd24e92a1e3718a86951f06dc85949f7839627da525ca4b036e28da037c06f0145292e5338a4a94f351e438591770536027407a4a6781ae405ca3c4a4babca28de51b9477148347e4a3c4a3785360a64ad8962e9467299c217429389120a4a516c01b288a4d6c27a4a2b98f61b045dd4a29846206b45d7413f852e4a0c180928b027e08c22dbd5b90b6d287e6748513197127f6a42894893ef1aec4f8c69f2381276ea428ba913112206440937287fb3ce476783fc937f32141978cb893572fec9e449898a4211144a449558cb243841e683c6929b1a947c6494b95be144c5644923a5f6032ca3c49178ce244ea459c05b00ae08c240cc6bf01be0694067892325f51e0632d83210f011f36385829c8cc70b942de8de68bbf51ec9458298897b028412d83710bbd10e616982988857164c2cc859b0aee0b363258b2c85170a1401e8659006e14c43628593059a0a2c038827d084e10ac30e80471e3a053406680992cfe47ec0d88b9a85170a2c1f1c0dd006d0a2e142827707c60b343628593084e1874a0a85ff112e0a2a1f1c2cd07c6109c36285930c3a17fc75e43e3850a0b3401e865924c600da1e5c11b056d0f1e5588636859b0a1401e8659006e1b14607412388721a7c09142ad8cb214c46c7943507960f0a142c5ff006e0b3414284b120650a1601b8285055a0b342c9941f24aa0374366873d102a15e43bc8cb3116631fa166c03701ba116416683c7050a0ab40db8037183e3f3c39e86890d9a20543bc852523520bfc29983e31166108c63c43e3a8923d6c64e42cd850a1b3440a87e124be0b321e3c2850d9a20543f0925f055a06dc01b82cd107a0bfe292948d10890ab614280370b260ab429582ff216a198c8df93e505ae01b425e82d512dd0bfe0cb870112e50ab601b82ad01ba1162156c03701ba0a142c9846d0d9a20543bc8c03055a22cc9c58c82855b31449c68cb6850b00dc3628531050a01c406e8853055a3d0c17f87cd13160f1a17fc0590b960f8a156c6c5006e0a1442982ad102a1f8406e894b2992262c325881903d60bfc8fd81b700b6245c9ed8012929701b41e3881903d60bfc8fd81b700b6004c494c337123b0f24a1a48b187622e6a40cc0710a6201b41bd82eb0252053402c909b07860cdc1b294350852140c79684ad076222c21e3c85301ba0f1a3f8c3cb066e16349cb47cd80da035c04c8ae5078511665cc9360878f1984298806d06f613dc75e83b5078e420c8fd81b11bb50f1e038820d0252540c6c08dd31aca2062142c06d084e00dc06e8285078e1164362898b0eb7161c35e84a788961a8222cc6c5126e0ab440a87e10f9626121e3c285055a20543f091bf00da00dc22c875b05ae0f1c25387f08eb70ab440a84a7196e339c4948bb4894f194c9c54459850a0ab440e87d9102a46fc01b806d15f22b7c5398ac90c96116416b8fcf15de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54483b953700ca47ac72a8e45041a102427f90c11ca618d43168f750636221441185a88b7f1c5438f871303d239440628e47047602fc6b1802b017236c4011804f0186388405285bf1ce21e9c72781531bda03442ef84d987b213622efc06900ce083c094916d1c8916fe20284d98a06395224bd4390f0907a60628e47047602fc6b1802b017236c4011804f0186388405281e91ca6102424b8e57070a40a438987a702ae05440a98e591c1237b424cc0d1010e41c4a4286c10932393224bc1e91ca610240628e47047602fc6b1802b017236c402780a5074e125c26c8ff30e3e144e011916f0b4a473c9f2820d00d20f5c2388d5a89b3030c71081571cb2156cb19449783d219941d380bf1ac60314723808722de16948e7801d12b2185a0f4c0c51c8e08ec05f80b91b62013c0618e21011e021c1ca83132a523d1c23b81e9215e124c2438e591bda581c2058729018e1e120f4d529072a0314723823b017e358c05c8db1009e030c7108e57020607a48218ded092e101472a83e50a7a10ba24bc4770626021c39480c7092e00820f4c0bf1ac6030c7108e5708ee0314723823b005602e46d8804f014a39642a6840b02ae4f4a0f3cfc12c0d048e7c291370e1501be0f485df00de048c0f385bf04ca3fea091c513024613622efc513140601bc1068123270e2a8a289ca0300de083409193870a2616fc037812303d209a47fd81e7166507a60f4946482475124037820d1406048c289965d0b7e51240f4806f0de25194163c269058e1c4442645bf954251240f4806f041a280c09185bf28ca2ccc2ef85128b7f144450181e9289246a45c286590b7d177e037826514065124106812303d209dc30f81e70bbe1c0c41c965d00de04fc56a45df8d763c1c73545bf85fa303a289cba70a262e5a279c60b13410bf635d89f70336112c53c41e9a89213cc17e81e90d7e14448d48a0300de08347da948b14cd13ce27982fc83d307a414282fd15aa13ce95f806c85fb0bf40f486c519de18543768ad508b20a1439e857529162b3a17ed65d16ee07a4037860519e620143dd86cd2cfa26120f4ca1f05fa01bc288911d09e601b4b1c8b730b7e195c64c887904ce07a22dfc06d2c722dcc6e68a0300de083406b90d101ea1b9c3758c5d180615dc3e5948124d21f7c14086b3038a1fcc2df85df0a3210f462945df8b7e26043ee8c868b7f144c28a88ff0fba310a279c511223a197460182fd0a22280c88e865d0d3201bc036963909e613644a5961f0fde2474297c2671dbd13ce501806d2c7249a4288911d0cba3734a81869900de1bb437881e709e62b5ca338579050219cc2df8e0125021892279c06f027e144488e865d15a90bf6501806f041a14444fe911d0a5e048c34c865d154613cc488806d18061cbcb1c82fd24be1f7c3e993b30bbd14be2888a03223a01bc10690d10a5e34549c3811f1c760b5432b8a21aace3b324fec06f041a280c62781231729252e66b8513194124762fd84d88fdf337c2898ca88e5f17ec55145df971e144c5cf44f3940601bc10693871722144c5d044d99962144c67142fd95fe144c580413f84ce17ec315406f8a2246a45608a03157e2474ac09449129601c433081bd247e01bc34f869b1e76177c8fd82710b96288408e8fab0b2101be2888a03123a252ca24866100e22afc8d4958115821cbc0de87ef00de028404f83c51bd213cc1fe86bf280101be2888a03123a252ca248abf23525604560872f037a1fbc26c8ac300de1b046ab8ef723f64a2ca0692890b7e385a037d1a90cc204fc463806f02323bda09fd581031a0bf484189fd027e317a561c6610896141446382fd24fa56da26cc51123522afc5018ac30d3a114ca24894b14061364a1a4ac38a0e50fca4585489583280c55f9449129601c43308511079a2e148ff91a91582104c561934d183207e49074ac38d36163c7264ac180e247fc5c292532d221a6c7264abf923a252c0de87ef15aa0a1450f4aa58792004a488caa5171922e63398ec48fdf22e46518ac12892247437f8a0310722afc56d869915861fbc4af89108fdf199c2f186ed27661fbc9cc4ca3923a312eb1c806c9173512445c891d923a51225d2c1fb21e5247648e894b140619846074b95972a144c5d2491d923a252a4fbcfab241e3fac4fb4b85823a114ca82412382464e1a48ec1bd15aa24745c28513196d2e16673891d9406512428891a9123a1c2437686f10bf651941358b85189618c49d58fd0989717ec37686f10a2623dc7e887870fc2165c2bc8b32970b01c48ff83272aa1247606b86bb036e393448e83c295432cfc2898b548a5f14bc5508b848a5f144c297498191fe260256bcca30a263362397c72f2a8a47ea560cad70a262b02561cad90a262b0a525d0732269268635d92bf0afe1a8485981ab2669257e35d8c4b14950db61b689a09237246c4af4a218a6228842834e5f8c9e044c8958f009a6734ccaaf4e31a7ee27845cd82f90aa138ae092812c9c2f33bc7624e07a51606b410285df28f61b044cb4df9839e0b4c8938df90d8245fc10289969bf3449c169917f05310f761ee90c304b64742601c6bb00da3734b1c8c0314953736afb806c9b5f0f9498e490f9d86243c7004d71a0ae19c26b5ce9f1d3211e474e4d5b8b4a0d4a2e1c5c304b245da6a4c30f07b257749eb80669a73) (ReplayFast.packedGroup 6 0x3aa2003c069000e02fe7968d62800f05e401d81032c0e395c06580070926331c07a8923013e41fa003c03b02f2040c72b87111cb2581c72988b701a2030c00381a508aa11c472891f1004a05cc7278e0900a2055c06580ad00560acc05f8fdd2002457c6d8820d048604ac80340bf861a00940288157015a00ac01d8d291c8e08e47388fb10f263eb4a128849066a0d641ad865108ee11fc24080f7129a0a0c15282d0800f05cc04e8091116e39640ab80cb015a00ac09480dd017e04c4244849512ba001a098c0f709ee1aec14c40bf8252393c704805102f2152c29590e3029a3f7c72382ed0315001e01d91f11ca2393c70488b71ca6032c01584770912125405f8db1000e066c0da85d28187034401d81790206395c38888b71cb2055cb0380cb015a00ac0f380f50d8211dc2449459026236c402b8f3700ae394c79d9651205a08a47268e451c8e39448f880c32d1104c606580f528b212243608e091cb202b40bc8023025604c402f80dd0266053400c805d001614c472a8e5b1a9216741a88e5082673cec3c28e4d064639446a48e54826300ec0d2847109c247c450e40d1807605e40818e570e2222dc72c81572c0e032c056802b00d201640b6909b290a586423b81311b62013c068812902fe45b472293d3048240d472e413180b2429c0a09319078a01d2068d4850912426c065803b004611dc36080591ca63cec91d8e4d205a39448f8820d0882414a061cfad20a502fe7278023009e00ac03490530f363eb438f8fb100ca08e410682791c8d001e72980511c8a090c7cd8e6f0e6200240038fad0ece07b41ac820d1dda47c205cc3a10922121c8a640a587420c6c1b88487104101a605280c50172030c05f8e471b6238846b1804f004600ac0f48e5d06be01a4020837b026204cc8b78ddb01a2394c8f885130b4a3b1c38f8e451b5e08d472a84011fe503460f48e5d018a391c05f8d63017236c41af806922de008c05280410266376c1bd8087158a170476584910c36185c18f896280d307a472e80bf1ac6030c71080b91b62031472380a5011e023404387130e2a1c5c3c8871f01a20dec09881331cae061c72c806904c639441c68e5b0b823b2c88286770616395430f83d908060efa131cf17062654a42e685c7090e125a034c37b1ac600ac0118e5323e222dc1c38471144a396c7228d5b0b4a0f5c7ba820d00d1061e6b181331cae008c2ad81871ca647c41c38e5b2bda0f5c034820d041e16947ba8e44830f04cc72b837b215e122c7288ac5071a396a099c38b071e0e147288e5b0732394a098c15702a6123c72c8ded1cae0e2c1c281331ca1034638a871f017e358c05c8db10046030c71080c51c8e0294098815702aa05440a98e591c9e38246f680d10a06177c72a83d909323942099d4e51ca504c60c38e570e2a1c7c389879906be07a472e80bf1ac602e46d88023018638840628e47014a16fc1318e530d320f5c09886b307523944a748e5902660194a9b820d0c491ace38a871f0e2e358c0158dc90c663914b449537116e04ce09586ea8263031472380b91b6202fc6b181e91cba0d7c2df8699030e395c38c8757018638846938d2917360f5c2f08c3f085e19342a59031026204cc3fc46999012083410786259f463912131c1e91cba02fc062831b04c602fc06286988b7f02fc0628e550c4a394c2df8699873a2e6a2dfce550c4a16fc7294625830e395c389879903d2397405f8d63005602e46d8804f018638840628e470802539ca938e7108f216ac72790491cb116fe72a87150e3e07a472e80bf1ac602e46d880c51c8e45bc1cc8e510d3230fa0c3c1e91cba030c710848f0b7e189472a81870d65189606280c31c4202fc0f48e5d091e16fc1cd831b04c73b2c5cd4187818638840f48e5d091e02940628e47017236c405f8d6306be16fc1cd87190eae1c4c015808b22e208e411a8e4f1c8a098c0c3812902563824066916a84c703147238263187d123e0ab815502a639647278ded091e21022dfce530e321d5c389873506be07a472e80bf1ac600ac0618e21017236c40628e47014a022c2df8401116e39543128477091e37b4a9a86eb8a063822312c8410a06393c70482ed20f516fe38987990e2e013c7388a251c9e39142df847710823964203962f1bd916fe1ac905329ce0c2c7288e5507ca533a1afc0bf1ac6030c71081031cae581c045962f0912032c0f381e91cba023c043882f1f561d420f4c0bf1ac602e46d88023018602940f486251cae0d7c72c86eb23e216fc02087119ff2581a2dfc6eb1ca610241af8e59018a391c11d80bf1ac600ac05c8db1009e030c71080a50e2616fc3d381511c111bae3128e5706be1ace72c855b091658ca34cc26721590d7e0618e2102ae02e46d8804f017e358c20580c51c8e08ec3128e5703d200ac8f5871703be396c1d8808b0cca3eb41af91f10d66021c34c8ded0dd611dc24384910e523cec0638fa500411bae8d79543063a171234cc08f01161a62359c0bf0186023c04596070d33124c828435f9ac65494b03962f08ee124c1af8e528c4b07a472880c51c8e08ec05f8d63005602e46d88023009e030c71080a5071640a438986251cb2102c0ab87a68c4b029406280bf017236c40618e2103d239446b18023071640a438a871f0e2e040c0158e47011e02342df8e090256)) (q (ReplayFast.packedGroup 6 0x4a483b8db1028a05047108e0910e640a2001c04706f6001c1d383ab072a395c6b18e53000637b423e81311caa040ca738db10f3e55cc39d816d8282030a098cd631ca6395c6f6847d0622081a001c06900060f940f3400380d200a402383a91cb6002c0988e21072a394c1d58d63074e395c1bd80071caa000c0b681a3025205040c58db11cb2040c2089250834705b400395731b62040c23b8479289e3962001c0290196037c0348029008e0ea472d800b026238847048151072a394c72a84010756358c05683a71cae0dec0038129031639642088175014608cc9288002831711e413194e28263032c0b38f9124fa068c360882f24760c643c282d9186500263cc873506b20024074412788ee08d204dc49f0a91011e09380290316026c71084f508ee082c7288069008e358c012857d1ca604c4389879920a63c9445b4131800e04c2093c069008e049a04dc069008e049c00382a500da026c48942a5831601a48478d63015a0a9417687130f223c8c2178437220e39642078e551ca60f5ca5542ed841639440c5908f1ac60094003812700810a961058e510316423c6b180250252001c6d882a500ce1c8438b81272a490a9603483d707b24ea48318f8f1ca9049e1058069024d090e30e8c2b1cb5062e72b802926c6062c0348f2283171b14034824323161bd437b86ff031611dc72c8e57041639440038069004a0e2c1528e2114664f0440642a58a9a137481442439cae00a44b5420b848600a4105896b1cad090e01484f504170a941d7842f054a11dc121820b1ca600a40038d6307ea0f941f98db11caa040c1c38e5b09fa1b5492d42a588ee082c7298e57054a358c18882ec865306946f64311800e0fd41f28db102663952176c20b1ca60e14014800700d20d2c18a8e550266539c6d8879f242201d43ab8e210252538ca2a8e58854b01a402342639f42539a121c20b0052033c065824304c6395c25586b926c5098e1218029016e13f435c859f2871090e01480cb1bda082c729824309ea395a121c06908fa30841c2818a841700a4775831306960f5c1218e0904c6091c00d80c7019637b4105857f193650e435b8c23117d082e0ac8313000e44141ba83731ffa0cfc72a847701420ffca9a87370e8a1ea408a83c10542082c8f74247a33a091c775426380520c4c1a58eeb0a6221ec0148eeb0626380a121c0290485091e1898a0e84873bac02c80cd0626380c06f424188ee11ec1b8841b1cb108d623c847d1cb2545c6f641e983d255c44d641e98bca26e20dac0691e5900a60038069005206d472882351caa0c3c0f4903f28aa090484791f112ed090672c8e5308aa001c72b837d08f2560c6108c371c4107a60da81e9221508e61cf8d6283d308d4234846f09c207a486742358052081e03481e683db392472c41b5805201a40da81e7881a10d20dac1b50756358c1bd802900d2593c72984711cae115472a81e71cb2104421a41e9a59a513a0f3c311000e11e4ac181331c4248446d841b5805210ba0c5c0471ac504ce1c28102818754d47044029818600a4194910a82073e9ca9240c387ae1154003908f08e2358c72880250186040c72991f110921e5c38d8131aa4a01046d880af045a391a081c39b081e4af2061ce51211e358c03480c31c4100a61eb845500d200a471081031cae442c78a834307ca358c72a81310afa394a098c00700d20e1418895831e463962081c45500d2423c2388d631ca2030e05680c30206049e2be91f0820702b40618025000e010438987150e6a1e5442483311ca60c2c004840f06e211dc249880b1bd9030e012800706f60e6c0208e530e2a1e5442440298dea14b41eb8455000e00a41bd834320aa39446c7927d1bda443c1d983b10736358c72d8e53004a21243c98799080e354c72c81df1cba39ec72340298a5a00a41f28f2508d6141a014c6f5257a10342d08f48800f01a40038e210206358c0618e570b62059c93e8f910d8204c401481a31eee4d8c22184a5257900a603480071c42040c6b180c30b62059c0658f91030e00a409e8bbf024d04c60038e210206358c06185b11f22032c0b3806902661094098818b00b204f498c81268317001c71081031ac6030c2d88133030f525493e4133800e38840818d63018616c40b38f91019620bc0038e210206358c06180690b62059c0ce813d028e068c7c882d91f1e4082098c0071c42040c6b180c30b62032c0b396188187030c6d881031ac6029c015804f000e3884034856f02620674812814f02d2059c72c8e4f1bda04cc1bd839b074e394c45b8e5109060c341ac8fad1f6208e412182491c8d04ce0038e210ade157c098c0071c4215bc0618db10206358c01180a700d204a40988c91086e10bc05083ff081e103420983d70a62394c72a8e5d00ce0c44390871d1f5a1e4489783bf1cb6187c8f78207037a23c2098c3a71ca20e6c729830d0762396c1bd80071c4215bc0818d6322de391c098813d1c1104c60058e53018636c40818d63014e013c0038e21194a41740c68e4f1efa056c72e826f048e3eba081c00701a33cbc71040c3800e38840a280071c4201a47df8d6301a206742b785b12422109c06140d19f7e358c01595731ca2001c710814f02ca05ac0b48e091cb2393c028822d2422391c1eb83eb015e08e472a830f08061cacaee40c380da) (q (ReplayFast.packedGroup 6 0x156c1d88e211ca222dc72d80ad1d2616ac0f4826f20da19ca021c1bd04f100a60218e51005236c40a28e21028238240a880030252152c0038069008e358c01280ad03121d5438b804106f60e2c8f88e57081e10cc1fc8824808f01a4025800300d2394c84280431ca2423c72b80291b62051471081411c120544094800300d201dc114854b000e391c05881890eaa3eb4a748cbf1cb1010e0148db1028a38840a08e0902a204a4001806907ea026c0218f151ac5010e2a58007015a06243ab8eed07ea36d41118cbf1c8e391445b954c805301f470480471c42010c6b180291ca2000c0418e5708e20e9c41283f30b4e0d4a041c059014e04a42a5800700d2020c04d8e53070a549438a87190e3e1d5c0c494e302aa39647278411206e2a9c72295371c8d026e1ca91608107008c05383d707e6019c78d87231cb21d5ca71407d808e017c001852b259d011e0948003027a382402381871bd9011e00381590ac615bc72c8e572cbe1cdc3a29532808700a478a8e50805300a405380a901a2358a014c0030052395c0218ded211e009c19381290a96001c0348d630ade388402395ea808700a472b8027064e000c094854b000e01a40658ff51cb2010c6b1856f1c42055c0c480478eaa1d4c38b871f2a4a3e6403391f11cb60f5c2078fd2805301a40148ded008e01f470480030a96001c1c595250e321d5c84f81871c41011e0148ded025201a409e8e21008e394c1be808307b239540218d632bbe140c72c4083804e001c034816d00fb010c6b14047827a38840148ded004e04a4001854b000e011c1eb80670e461d5c0c4815702aa3964727849f2641011e09e8e2100b2009c09480030a96001c034804700ce1c7439187910eae0624041815702aa3964727841b0a0640dc5638e5523de3a32023c3d900fa3952014c0270252000c2a58007005211ec72c8047027a3884af587530e3e136403340478006017c2b18561233248fa014c003096240cc0138129000e011c3cf87230052019c72983d707b2395403e8e0902b21c1203ec40f025201a4281813d1cb23884aef82390865011e09480030a96001c39d87572a6a57ac704813d1c4100a6186837d004e152c00394e906ba0d64a738e590b56020c2048e550ac63974710904f041a41ac723820f24ca3912001c00700d2011c1bd80031ca2026c014812902620f5c1f58db1004e05b46b1908f073e010c72b8e531bda11f403e80670e421c7439c84072a6a1bac72c407d808e001c1bd8029025204c41eb809b07d636c40018e51004e05b46b1839f1ca6423c72b8069008637b423e807d015248bc710879f027a1cec061416daa4a029c83a4131840e026a014c09b00d200a41f58074805301a405f8db1013610340018e51008e01a409885e1073a394c1868435008e0dec00395250e2a1c7c05380031ca2009c014806f1a4e34a41eb880900ce491c10682c30b26194c7ba8e45041e07843af880e826336c409880cd1c12006c023837b000e549438a871f014e000c728802701361034034843502da0f5c723880900ce083c106812b1c8a06fc710906d132643020b6c0cd1c12011c1bd80072a4a1c5438f80a700063944013809b081a01a421a83d71012019c106812b2002067471041318052037a04dc0290262032c06f80031ca201a409880431ac6009472a804706f6001c094809b1b62549405383d920e9026e098809b1cae032c7fa83f70282142a04dc0031ca201a409880431ac60094023837b02da05c46d8809b2052062c0a28e20813705c46d880690262010c6b180031ca2395418787130e321e443ab809b02ea059c72c8e2129c6577409483d700e9026e0148131034a05b403481310086000c25880470772103c0b88db11ac6394409481451c42577c04d8e5882e301a401481310086000c6b18e511caa001c83b8129034905b603481310086358c0018e511caa0c3c023837b000e0e74729840102da36c4a9283d90e261e441de416d9caa011c1ce8e530802000c72880690262010c6b18025005601541bd805702da04a40a281411c42382405690292bbe05443898e590f4e10440ba8233014505b601481a502633954023837b000e01a46f6816d07620e741da8e571ca6358c23e8131020636c403a83d7102105b66f68e5502da068c72b416d808e0dec003908f0736358c72981710206539c6d8879f17361cec0b68fdc82e3011c1cd8e530802423c6b18e5b005a01540018e5106f611dc2418e590822079c0948171286e38820b8c411004a394c005802d000e01a405681532a623e64749871304de1d0c3d388410466393c05182c902e2044470441e78822011c1cd8e530802000c728908f1cb60c3c02a837b00d2062c38987990f22549c2d5826f1082393c8128e211ce2391c7e5861f23d210d20d1cded008e00a40d1847708f611f472c8e5308220e7c0f384b12d0a262c798837883cf358c2588e55000639440148007025241dc6d883f70282262c9be86dc834737b472a80031ca2011c1bd800703460e7c72994e70f361e7c38f873b2a6a38240f38129027a05047108db1004e02a411b41e7800e011c1bd839f1ca6539c3cf873b2a6a382401488d0834737b472a804706f600a40038d630262062c38987352a6a2344704418b9ac6001ca928b9b1fba36c2098c0031ca20094023837b000e) (ReplayFast.packedGroup 6 0x450a0dac69d089229e20d1ce1f140e38ca0c5c51d0caa203a0c4cb3b1af1061e04f808b013a05ac86691b082eb543471f417183fa4c5a0b6c01b1b1505761378b3082b71af435c861882ab2ffc674818114c1054633894da8267138c5ec4131836e27ca055c0a90156389a095c1f305aa0ad2093c1c50005040e9d38f930f3903ae16290c31ae903a6325864f15d219343258c710c96329c07481030dda03ac40a87790c86192c0388cf72c5a47fa081c64b2d6d03a6325810301d2329a081c64b135d03a637684d101d620543bc845d0d1603a2075d1510d9903a626886cb102a1de4376962d0876134436585230c86192c32086ef01d2293c07590b517e205f450540eb8c86192c527881d0fb2154c66b40e9903a1f6440a874b0dda190437790e12a0a47fc8e28f1b0216017c09d8a4281a345242d987070f4103265b38b610cce2d92061d28f192502fe6c381d91d11029613585fb0c9646043ae878703c253dc7e8409ba4d2000a041c221192501f6333826b100101de84d951d2742142203aced71c6d01a699c8ad90c9e338a022c0692b762f3c034800305063f1423b805900b6013402b805d001637546c28e771d72387c053823d008a01dc6ff8ec502b203247de40459f8a01a4add80750006016c0058e77047a361402b8dd5014e016470f805d1d72563c0178add08ee01dc02288f90c42124c24f883f1d7a3b0426b815c80ef563c04a809300d256ec33e407580ba002cac7805b11d62e6c7e5862080d33f1423b837b035601a42d5836b0e7e0a0c018807500b2016c02b805d001637546c28e771d723ad470f80a72a4e10043cf8fad0e7603ac6ff828f1d42056c737407580d215fc0d58dfd0e7d01a6934917701262f3a025d1352445011e37a9375213a0c12022ccf50ee901062658d6680130e1423e804100121c4a015d0291f8640c2014c02b071602b47c48082800f0fc4218852706a5000e03b8e53008a011c0148003081e001c0258527222e11d434e84471cda579c8d7837b0315012e025807d1bd9001e03b8e53081e012c6f680cb000e01a41b88f47093601d472d800b0f0901d60258ded00ee394c801837080d301dc7298045008e00a4001831d22325a12003c7150f2a01dc72980451ca2011c014800300d20dec1cf8427073a358c03a8e5b1e9600946d8800706160c6c1b38e5507b231dc199400780ee394c1cf8d6300d200a4001842700ea36c4053839d1cb6002c01587190eae1c5c389840f009637b4023854b000e026c710909f1c124294b268233017e396405291710a0a395205fc49f0f4641f435f92f8814b012c6f680032c9a08cc28f8029214a01a402380771ca60e7472d800b013638841cf8d63084e01d46d880a7009e00ac72c85730a0e055c3808dc91f6207fc2059317056220c472e409b881e059c93e901b1f22158c2b585712a7e128c16c8298809701dc72980471cae00a4001854b000e01a404d801d019e0334704804b036a02940c587130e321cd43ab95352cbe090472c84270ac601d4710909f1b610296207839d1045012e067801d00ee394c0228e51008e395c1bd83890095026e02280470052442c06f4083804a40a203bc0451ca2011c72b80030a96001c1be807708aa020c6f6847d2a561f1c3cc8735080e539ca9a8e590dd63952041c00300ee149c022804708ea033c88b84551ca20c3472b837d000e49f4710958303d901de03b80471cae0114728837d06aa000c213807d1bda11f4610853d095901de014832900ee3954034802900ea36c40228e51008e395c1be800708fa040c05f407780d200a403a8db106aa011c72b80030a96001c03e8ded08fa01dc45b85631c421bacb37909e80fb00a40d24077808e395c0228e5106fa000c2a5800708fa414c3cf873b0f9e54d470485031cb2058429c4045808e395c0148007008a394cab98db100ee395478a8d63024e04ca03bc0451ca6011c72b8f151ac60e140238f151ac60c541f2805d005255cc6d880451ca6395c00395250e261c6439a87570f9201dc22a8351141e032c0668ded1c1211f4a9a4077808e395c001854b000e54ac26d8ded08ee11e493e8e590a06382484f8e20808b01140238029000654a41ca91c3048e11ac03b9555048501de1ca840f00d210ca022c029008a55cc6d8404586260e540658ded019a38240ac80cf018e011c72b80030a96001c12080e90e721cec3aa8719213e38840228d632a4a0e3c025ce5b081e208a023c0290006011c025807d00ee39442388313048e3bac1a585290cba0ff4840857f193501de03480031e5a358c0258db10046029c027802b008e001c2b7855b081e388472c815700ee3954201830f07b2020c7048059014a1eac3d687170e4e026c39940a5877a395204dcf992cca08cc12f8e5b0146082472340838256352203bc0030ab63964023840f00fa01dc0348f2d1ac60c6c03680831cba102c04d838d014a396a04dc0030ab639642b78e2102ae01f403b80691e5a358c0258db10046029c027802b000e010449389530e2609943d38e47046609e2041d64520d62e6a03ec39b008d01de0348003008e103c1cd95ad1049012e0348003005201cc8078074808f011c728802908e2000c2ad85672856037a023c0691e5a358c0238e53000e0e044bb40479ca601a40018f2d1ac6001c278856f074e)))) (q (q (ReplayFast.packedGroup 6 0x1b48df92690c220eb42379033026211848ac87e70f82083c5a589e9128e477c59f446f93ce3ddc934842b08de049c5aa446f8dfe1b7c036861113ce3ddc934842b08c21bfc36d89e71eee1124215869d231645643f3820f0fb21f04934806d1696447c59f877701ba540c4a3899d13d212fc46443ad8dfe1b6c36f806d0c22112421585e10d36279c7bb8f7508de2d7453991590fc20eb4401866501920bbc89d8b2e88df279c7bb9269024e10aa230c12716b911267bb89e70856083c5b3444186060884158442b93ce110465786ff0dbe01b430886db1eee279c8df8461206611242f0869d223211bc0989209064e01e423c842b16ae29344d38ae1228a31a2215c42b0fd21dc463c8a5715de099c3bf447996be31d452a89b1228a2bb2237c6ff23163ddca81446193ce338437f844913ce462c7bb8b612a0626cc07384bf1bf5112637f89e72316332a220c6ff13ce462c66586ff13ce1b7c2f0806d0c221b6c34e869b0882112222ac32f270a0d7a224cd0519e23384325903314ae146c22487e70f82467c4d944498b36497c1978d0123ba31e2220d11f0f7e1f946828cf10c96166c92f832f1a02255463c425784ae001418140ffa52e1304258910b068e250c258910b088203fc0668327088a46842248345198a48147d587e5103650a2224c9b7098a333a220d2970962443c260443181ba01ba208ca15193e32b2203cd2f1e1d100e61f8267273508168af95670409034612280d08803033409e80de87fb346c58943f59896555a1f9ca3718090fc61608f4511b90fae1b6826707810f1615c8eba87830f044868925030224ba1e0ca991126270a1dfc2bf0ca61dac46b9180877b194428c83b9865e16521dad4b90d910ebe13582ec80fb190c2f7807c875b178c3e591ed19e50e6620f92d0871b01b45dd8c0287132f3c2bf8dfc86eb110c79d8aca86e731944614371839e28aa1afc51908c10d762fb8d58821f147408742a5857e0a921adc28305150d662c5923682b30564a9943558cde4c921a8c01f16110cfe180893a866b14845e5433386f62c0a198c01d14d50ca62688782862b565462c431181262e1a05dc44d01750c3e17f946886172f845ee42ef8c9a2df2176c64d0d09043e32a810e854b193c864426f8a322a2a131c5870c51097e6328c48848f0a0c9b7424389e201b2120c299053606ac1218c0a847306f461742378d763de45338199a02e066481641d1952a238440c895e83471b8497141a18d92205440d876b05c61ff4044937e82470cec8ed4115aab25a1a084c3cd0cb218f42919687116a16e4715850c818f15bc64840af815e047c71d90f301ba091c632806d1ea206dc38483c320e604240918240815f091c024823700da02bc0638a8314e200f48338a9b1c4a35cc6f980fd1379031eb0b8247015e05b4024823718ca3eac30d80c7003e2fec5cd40c7848e02bc0b68c65009208dc5078974815f0834b0b8049046e319415081bd036e18746158d851d0e02bc12f9651044a07cc6ea802303a2490401088d1034a031c70f8dff02b204543a4872300ca06840d141d18c3a012411b8c65003a08e490781d11735097e63282b1056e033401081231735091e6328247036e439c06688cf0041091e024823700da319412f82a504c6160432b88b503760b244bd826f0d5250945cd86c90c3616942e285b9102a091ca70876b187e22f424e42c998ca291c70142a584be012411b8c6504c6160432b88b503761a84354826f284a2e6c364861b0b4a17142dc88150d7a289c1238b590ef2036c06b8c21124e2a7c466919e84df195c2c0826e84c7012411b897484bf01b454d8049046e097c4b283ad1789097e0368a9b009208dc632825f0b02195c45a8263173609be5a993691655098e2c08c65116a1a840dd806d153608dc6978d310cae012430d85a50b8a16e4513824716b2035c554425f8c3a30ac743424787262094450423980da581411b8238848308dc632806d298e4bec4c7861b12da13e474186131d7a06f46164109835a012411b824302124f641204109a6420422121cbfb051e0a549ec88d88483186c5cd42398c3a2e6a11bc06d04ee08840628c92846b53d40dc40c599661d1c06290650f3a4c5a0d0c06d1e3a1c0c95e842f1e120682109d547128a06ac4f8418b8586062a107d269024d082e35d904c84132b4451f4207840e13bc4de4207937613ac4d28207041212c44d992c1102a082c4d7864b0d46083c06e89512cd62482105c209068e195c2c09350840f082410384b104161ab430289af0c96083c4a882bd1086211c363881d0fb2206c171897d0a2a4e8cae787fe841f192c0fe93a312cd082e2708998841313844cc834509621ab4363881b05c608241a289b72ac626ca104c4b1068a1ab4363881d0fb2206c17188150f62082c32685150d0a533429989b704121b8486794dd218a0eec49c821307bd08261eb8345096226dc4d786e115623314177820912cd082e25883450d5a1b1c40a87e1041614044db420ba57e25f2104c4eb134a08244be4207868e081a104c9bb096252e4366881d0fb2206c17182eb0c9a512c342820902f209741698300841352e436688150d4614544218951255e07b2103c60d20d907f60e7828483db145431741e9888a43a20f3cdcf1d5e00c47168eb31ce63a04752840302ae) (ReplayFast.packedGroup 6 0xf4c1e140f580fe046432d8055009e1a7422885051bc218dc60c88d32c5e01540278d9b090611ec6ee8ddf2c8a579c2e883a31bc636cc0ee8d4c810301fc08c865b00aa013c02980810d3e14146de863703ea35c463540818cb60474292804d078606dc422897107a60e6203fc14100e214948838b4f204101ee29280d705f900ae457811f1206002647d8055009e0f7c3d787eb1f76193402880530c4e222444c869528790006028805500a60004a1d8009044e00ac0a08e108057291437e81eb25ca50ec113887500a2014ca36802b09fe140ca8485410a7a03d46f28e0f00a60144706957d1efe13c48da88f30ce6384c70a847d145e16b446288a71196115c61c402b8056063c413402b8a561bf42b984f12af9002637e8a4503d6013c02980092a36554c9728dbb0a0a140c9638dbf290a365c24188d280130894a1d40018446000400480dd28761bf402a804f00a6169c1a9834f07da0fec6de96492bad002606e943b0c82000402480090056050403d808104ee01fa040c04f010203f401f883704ca20d207ec055009e014c6a68d43081a49e421940818cae24d45468a93007e0cb46a5407f80aa013c0298dc31b8e35146db83810c5a4b946e2407b809e014c13d888d10be227c44e82bf04ca220c1ed402b8a560004024943b00a2013c029802b029a367c6d38d3f032a18b476481031b3a07646d0402ba1fa0026000804928761bf4028805529d60024273802b00f60fbc70d407b8a5615bc0a6402b827a0504a4283e700aa013c6d58d4d1b8e366c07e8934801353ac2a5812900aa013c1fc8009027a0fa46ef802b1bb20e2c6a6400980a2013c6d48da31a7e36841c584028003109c37e84f11ef214aca62837b2876152c09490fd000204f42b985030055000603d8001010201fc028804f00a605346cf8da71b5234fc7c8862d1b2a4b9408080091b4900ae000807f00aa013c6ef8dab00563532155c24307590a4e20c865b03f620ea111c9090dfe312c1c6825711e6049c43f4015802a007458995d082e3122c14987cc818b0aac68386bb1bf2319421c8171036e2fec14e829901960084726921f08b6257c37a86f709221bf411182b7028203141184223a86a088c157939f029912461558d07087205c422d86bb036e2fec0d2829c88b7098c602417188720aac68386bb205a585c0df81af02e23dd406e895f0dea201c9c344398556341c35d8c6503760e245fd8a40855710e4155845b103e1e3c2488aef25520b1471d445ba9721b3406e96aa855752e463282ab08b61b246788389284d116e40f878f092210e452b8aef04ca23744d942ab9bf212444e8843929721a8c52b8aef04ca12ac32991fd156e3bfc28d8c79195e0aaca13845b27ba3402248c49114ae37e429f8439136605f4256881f0f1e3aec68244ad936652e477a86cd1996098cb554491837a52e4632811f21e62e9467880d706ea07dc22894050b220f249c78c7901ba332c25b8cae88b719641e68b9d0d3e163c3eb84911bcd10e66fc8bf687730ae4323437186e210e41f183b916aa2cfc5098b66877301bc3288285198a00dc0c185930d5e4544364881508b60ae41dc84ad1591116e2c98cc5050a454401b86af00de19440c1845b1fb22b241ee93f288b701bc328832f10ee17dca64845a895b0f745cb4439806e03741b8828517de2f6c2ff886286e30a2c0c18ab90d8a0a143818cc50cb648fc01b418388720dc414581830956194c10685931f9e295c35f84ad141a4d942ba95bf124112b603680db202e4154a3c43718ca6083421c8037262652e455b961106e22db221cc0dd030710e40c1820d095a0afc532961117ca2f6c5f793872c7a14cc43e44ad898213142564439850a08342c990171eea449c0c18653041a13047e789231761060e0378653041a164c26c94b90d82060c80b843909820aec33686cd0e7a2054349877916c5060e26c84c1057e060ca5c86530e7a15d4a4544c1a972130226cc285095a0a2c26282bf17de0a145ea85f710c62f6a262c5f7098301bc3298ab6895b0a140378653041a17fc1458ab7057e3bbc5f6886317a112ae094803729720b0c329820d0b262adc0378517095601b480b84c1095a3c12260c06f0a2200dc7e794b90d121b2440a87e10b360c9c936892319c112ae1618653006e52e455b806f1f9e12ac36484ad8d525882255c51700de194c40a881f0fc21e3c2cb8575077e2f7c5f443bf877e3f8a252c2d9129d0d0616c91528373125c06e84df222e12941a0886d0372564c50c41b9ab1e06e2252c2ab0947128c24b931d09250d36189834c8947125c84c842e8933067c7198155006e246224bc4e1036e2ca21bad55b0041098e13181bd06ea125c36084431e76138459b8f9d01de4684726449789c2442a24ac0ad016235da1bac0dd092a06f41ba82630d82110c0368b37222e067c2f386192a1a38ca24ad1a12a8d124e88b842e86eb124c27186c123420dd2249c47309c64cdc37b8f78892345fc2e4863a84c7110c905865b01b6098a227c44f0b9e2ea2247c00b00ae016c02c95bd23c2216a245d45921d90f160c283c4890f183402244818aee17a4030447fabb6334a23ccdef056511be89e951d0ae50526117814886bf571c349835e805f00bca9644498b4a4132215c41318190eb621586ff13ce1b7c8c58f770892)) (q (ReplayFast.packedGroup 6 0x5c20aac8e10196261a096c06d04ed02de0aa83c10306246200ace430ce631ac2098f632d29001e03680070d7e4bec14d81cb05ca48b40968015016e11242cf8cf911c228b2096c1cb0d7e012400c922d002a02dc224838912da13e4ab68ebc802b518c00a4007809200640368195053643b414b86bb22fe27fc8bb81ab012602340508259000e405c09694e1003a004c833818f1aca26f4a5c80ff1d7906560ca82050c3506560ca82058d761f320fec3851d790656057870b053a1b04024801900da40f45e6800722822e6a0c7c47109f1001e02481bd2b5a179c00386fb1d6a36141c28ebd0ada13ea096c12d086502d6a5c85f51a0d006605a831f063a007400c801f131e3eacaa14187942215fc0df40b5830e48c48409041016a01b4172844f039600820c3d2312102410405a806d05ca113c97d849b0f0902d687680b50531057e2008f75056d054e2268365255905465fa95e317b5052651c908c81870b84a0180c28273081415841358dfa13b4938911880ab193c0c0958b00a904661338fe52a91003618d805d072a0f9408c834d2676003208cc3e5069504066988406816b126c2e7402f932a248a002c6ff016a0c241398f2d075a090c00091e71dba479435c869b005e02d437f830904e609c4a80800500060eb40ee8249045608a46af8d471aa24d0c26781530152361c080839b074e35f41bf8d7a816b3b748f386ff1e5e095c5cd86ff075a08ac8418569016a040665d9382816b1bfc8f283ad04e608ac84180b50d36479c1388249100e0be434e83ad09de15a437f91292d0a10040ce81870a1d02d691f9024805f0eb408c802f016a040409a816906c104d601786ff023208b41814101805e1bfc0a48118805f000437f91e71dba047412b80030202361408c91e50d7254046ff83ad041a375401180a7173609c417c8ea1237e057c0368f29026a04a40c680651ee61c741ff802e826b3d2433d839b02b9047684783ac82331bfc18482731e5a479c76e86ff0612001400191e50d7254040808551020707144a34101820209cc37f91e71dba095c8f286b92a0226cc2a882f91ebe092422090972b7a2c12080c6ff23ce3b7412b8b9a81fb08947ba40aba346065c380806d05ae10b42128def1e1a0c1a040d1a101b61c3c0408533068e46d406e81bd0a421a0428389db27da0f241e983cf063601e405594bb0dea3d940aa819f1536285a055c6732c3a375c48782088103036c50780db068e46d434089db137a03740de80812c6601cc626883c8103442c29091b51daa141c1e4947f07663bcc6c1407f813a0b6c8bb829680f707ec2c381510526508202ac7870bb9014e353904a80a30aec596404f85861202026c495015636b2000c04f00aa0004028881500a60ed435588f30b0e1ab40268dfd11a5013e03d800100a2205403f8053076a1a24a5c804f15ce239a03dc86f0002014440a8053076a1ab4a5c86cd11a6098c07e40539206000402888152a9221fa028c05100a621ba028c05100f606dc02a804d119e4902028c07b11121d2c03f82b9108e01fc028804f01ba215c0be813480f701ec04088af00fe0bac00086c5009a06dcb2990730e0601542b090e081030154026808100a62184047c1091731014e3b5807f009e014c15f826504290206473876b00fe013c8fb886e80f701ec047876b10de01fc0278053057e23b203dc7b10102230202ac8fb00aa00041a2807a81fb2304268884680ab23ec000807f05d600f41a28055009e03f43fb87fb0f761ed41da86cd11ce1aac25880ff11e60404457890307be1c3446d41018962000495f95a71146133446040fd800201fc175803d00aa013c02989030c86239c3138689076a20543b582a5037a21ba03fc07f01fa000443f9549120503f607e807f000201344738903116a0e248d29369284d03f603f889900020a14a5c807b11f6240c8d292e90d5a23cc92e88d280ff01fc481408180aa013c32883e080ff226403f8001050a0202047c1bd11cd01fe40a876b00fe226440a87e10102192c3fa90bd011e0004a5c804d00a201540db91210b2e23cc2ba86bf01ea42e470d40f58d7e50e41908020811f164c0008051009e014c43381fd1eea36e470590a702823f1a040c8150ed6239c0de886f00ff193c0278053043101ee92f9103217900061118899000201ec437400180020b04028804f00a6099403f808104361bb409c874f0f1a3f8a03fc07f000102063b7878b1fc50006000885680ff05f4423407b80fe01ec46d407f8002215c11188990582242402a80530dfa147c64a8ed9110e22bc47388fb0a3a49fa03dc2231132000442b82c1217606043a7878d1d76240a015c6a52525002637e82ca800324241118001001200ac9c3804d00f629fa015c009009e014c532889910de00ac3c3876b054a240a015c8db04ca4dac423400980fe1494004811f174a0534914804d023e369c0288053009e367c0fb8aa5283214940a694370a4a047c55e86b9094d002606e8009037a01fc02a805300de00ac44c888911ce23ec15c927e8057013402a804f00a60f348ff807b1b7a06c48af8f151b66371c0ec8d4c8013149403f88db0056053448188af1b4e00241e887b28057236c03f8055009e3744281802b0102515c1e9804d0785020602680810b1a0f0a040c0812c66023c02680f52866) (q (ReplayFast.packedGroup 6 0xcf20c7c1ef243905c637e8c06829715fc67685d6825f003c003412d974619540974029a9721b34014929729721b3401480ff076a1aac3568ccb0b0e235435482130d4100a61da86ab005204b40a588f5222e110c354800701b6037406290550672066c1ea414b8052052c82a80068297052c014812d29721b34258909921b64c7a0a5c029025a10fc003412f8c9e320a096c02904c604bc0a5812d01a5052e014826329721b3426b814b1272060c4d7414b825a04bea5c86cd076a1aac0974029829600a20aac19112dd052ea5c83b50d561b34b5590db12fd04be67084d7136504b6243800681a73374068c18315bd00a6a5c84590d990006000802881530004a0740a580020b42042c0010109012e0008ff2808b0b644cb400f8afe0114007800b0d7e012c052836728b502960e6860d20da3f3489f404b8c1a15fc007800b0d7e034c91c8367141d011635f833b001e002c2bf945a801f1834022800f0826012c2bf801880970294022c00f0afe1afc1b385d101a62d0c3068045001e4afc9728eb90ba2183495f857f07360e7c1ca8f312a2a3aac87e8dd507b22e6c45590011ef9003e022860d257e15fc35f85d7227e003c0e6804b25ca0e6c1ca8f312a2a527487e8ec923c21884579404b8afe18342eb958f20e6012a022c04525ce02a2022c0450afe1834a5081cd1f9a0296306857f06b21afcac7906d287235a2022c60d008a0292054c60d227e02961cd83951d7a41b407f4031997a5a92003c0a90062001c0e080a50bc201b40688619037a3104675881b0ec2100c0f040d1800e00c405481ab114a1afc06840a980da02a4360829905ca2ea4052803124761872054c0a50062248c30d40a5806201b435d80a9037a06dc052829d0532032c1728021025a4f6c30b412d8d762904052c0a9014a31940db86bb006203445fd40a5815200c40db81bd0d7601b405286f510b2185c068c5bd2165029605481b70d7600c40688091013a022c04f91770b7a1a844a28c8b1df2029411791991031029600380a901a202440db8031013a45dc2de80f50d7601b43a38c3f0b8606f4617969f0df614440a588e30149034635d806d01a23f8414d40d18d761b6c0548031051e032cb1791c304c6122c24480df0b7a06cc0f59062815304b400380a9185e00c42f0806d050603441508f75037e405c15881a700060b1430b84030b5639ac90e823d0eb21d947f381f124be1fa43c792a9178d0346003806d02aa03441328bc681a302a435d84af0152001c9f295d100da04bc81e8bcd0aae1aec018828f02e641e400190d704b639ac0d4817101a2400caf340d19d120a0c740918301a239341868e7e82e3185c0184155800e2aaa097c0a90d764ec2054c007114a0e24018860b146d017e06b8a788063017c0038cdb0061017e0038c3f006217ec617800b071252f451b4031800e30fc03680310d8a017c05481bd185e02bc3258fcf11c6330c09795ff111e27e45e0851b07fa2ee2097c0a91fba1d1c1108dd5222a3fa470f95bd025e27b2063c06d178d017e003806d178e00c43628007187e01b41358e870152035c05791930e8e06dc7f4882f241e45ea018c05f0062001c6204031800e01b435d86dd11c2037436c80a909ea035c42881b7202a3eac0cd80311171017e063800700be286a063c0070252310402fc8e100bd02d632586a504d60fc2054c27708063a1a052c0a5178d017e003806d12ee067c5de8e328063001c03680310d761b7406e938309ea21441bb80d7013205c2018d53d1d7a03749b140198d7e52848b985d4800f001c00c806d00920e4c01880c713c900c6003801900920e4c0188c7d00ae0fdc02f80a922d2037427a8389033102a6024800700320e4c0188c7d01520fdc02f81bd00e2277c0e840a987ee10bc02fc56d104a40ec89c4031831e07f405a800700920064036839303fa209464b80bd032a017c0bc852b029a01642b6855b0a96035c06e8129015200c407e8155290a13e435d88e1046e3014a3c820d036e3ed407a85c323ea08ec63d81e7040a35ec6a890ab1afd08160008381007e29246fb4155800e006402491c302a907f60ca80dd000e0064024839309ea1b040fe8199085e472ca1a921f07850666360819883fb472c1c44195831e01b40ca950c83a301b40ca80070032012448c86010666419405e806d07d6185c8e583fd103106560ca80b58092001c00c8393104a195c7e680b4832b00640038049072615b40e88154816b01240038019072620942d1833311c244fc05a418f800e00640248393011a02840c789df104a56b42198007003201241c9856d191e57ec54a8154831f0284046843701420234003801900920e4c41295ad0866001c00c8049072615b441c823702ab187461581339d564a9c75a400780da04cc003857f0d7e4da418c81bd08d653b470185a518ca0b94a49848e800f04cc35f800700da0554065904d08d61a843318faa82ab04cc0aa80190d7e0124615819482ab1afc1058f312342119c58f413382aa185c0c7820b026630120c7c1550c2e012430380070032063c14a819586323ad46c291cf03f9063e05781550c2e0124003806d031e05cc7f48b9a831f001c06581550c2e181c02480191d6a3614417838501e2063c3094155809200642d2800702aa02d475a8d85070a3af40c7859f0d82) (ReplayFast.packedGroup 6 0x75c3579657222e2d5205ec02b045a01b40fe860902421b1430d823d037608e40de827704d602f43b1881f2a9229ca11ec1bb047206f413b94090d92206c3b08031017b16940f1803b01790486304822d037a01b40908bfd00da09dc57c82651d0d0486116806d0c1206f413b95ff04ee225c54e408f811e08b40fe86c5047a0484120861a8243195c015906d009240e44128120848308b40fe823d0376195c01585a504723cac4128392847b023c21742398cae265431f408f845a2dec0de808f03f908de132826b156908be63395b5157108b6362802b033617f430e828b045a0d4c75589ab005508b61f1819a8433192c58e41e98d5e2c620ebc4d30c06193c1348e8e836703ac5ae419b8d8a00ac4d78c2b2add04861c8956d07060e3c6be41098d761b62004c01520da04241a3833b00121bdc2c086572b1e07a431c81ad1ad2066c7ab81210e0606cc128822f0a7a50aa0d9c6570b02075c31c41218cae16040f4863920da042419d81ad03363d5c8af8b990dee0c0409081d70cae41b419d958f011a380c2ac41218cae160431c906d067606b47ab958f1ad241cc0d9830f024244520cdc6570b0207a431c82530336075e0de915c833741b408486570b0207a431c81ad0c6e0f44ac78d6900121bdc0cd82d305f6075c10c419b8dee06b40cd90b326660494381910d292a0a44806815d018907a60f486f70cae1604ac3822d078d07a6721906d02120cec37b86572b1e07a411b82391e3e0c0445a8e030ab2142211cc3d1083e142a11bc1e90cae1604595906d02120d1c19d80090e065254117c5812b1e22d470186a1034a4d4a0f4c6570b0241b4084833b0dee563c11683c707a218cc33d82b1013a380c88a41098376195c5cc81e902121bdc2c0906d1c0a0f1a084cb9920da563c00d801d24823d5200ac015037a195cac78109045e52949f64109ab1e0422117c6f70b02195c0f490fb0a0e1a8435e8f1b1079005600785810cae03844428014845b563c45a40e18cae58fc070414b9d06478c4a040158b02195c88985d90cde3f145cd94b52cfd0026836801500121adc798800f072e59040a540098dee160432b958f0012411c90a83c68013563c45a8009037a195c2c08b2b0dfe09dc5cd4009837641b400a833b2cd2195c00485811c0a08b4a8985810cae06f410140158cae002483680151e6210bc35b8657082a41b4ac783cd02122d642798c3d046a58fc8228453215e438200ac6570b0210bc00a8b58845b1bfc37b8f5725d64c3c0a442299bf20b4c35f8240844b166c19382ac84470cb40154213830213bcafd420b837a082c46f81b70426483c0db82130042082c0de8df92b364952109c20b037a300c0db8641019e033406580db179249547039131168240ac3228beb2972084c4c791350443185456742139ec2528ca6382db0b7a06742a8420b8c82475c10585870132032c5e1420b839e190410582d923ae06f460181b7131e084ca1c80db0d7e0a444038cef0c2a457c567870127ee2e6a109c641041606dc1099477039e0b640de8c03100e185410dd15f04333f145cd42138c82475c0db8d1b0041082e0e791d7036e082c109898f03920a5c4cb80cb04e2267a109d4fd013108368af89968417161c52540eb850600dc5fa91510d5e0a0c01b86c9103e1e3c40d82e3007a082c7b382f101d62ba47738cfa84170a0c01b826b19f50826040800683034f4400340e1836255a2063cc45164102e64c18183125501f623687da80ab26f40158007009200fca3882e11af100ae0638a1d00da2f1c07080b9187e0154617802b0dfa01f437d851112ee09ec05a40c7805601f4a1d80e080ab00ac0b880e08057001c0368bc70302015461786a500562c8c1758c3f04d6192c06395610e122e020c0c4310055031e02a8c2f187e09ac352802b05d609ec5558277057e082c06e806f1cbd015601582eb04f603740de8c3f00de305c55584030d4e0afc0898e5f229d00ae61282eb0172038413d8a1d030200ac61781bd07ea30fc555840300aa067c690402b8302031c28b827b187e3aec3c7802a817302e461a40c78582031a05cc5ab000e083c591407d987e083403686f501c2001cb02807d0d6e082430586db042a03f43508213244e0ac405080b88413038403e86b70dea1b6203ec06d178e09ac0038b23041a581461a807d038a082461d865b0cae09dc30b8e4a842b31949698fb501fa226a05cd0052d4e02e496b421381c21adc106806d0df2196c00396052ace50e491382b127ca3fac25e420d987e01b4106826b178d0836106865f00da001c5b58c2f0d4a198432080c718122e04aaf851922ca5662106c06d080609dc105c00716d6580a104c5ef187d01ae03590c32632439c20c811b82360262070c20b041203840368007178e0afc15c8aab07ba2e02105c0e1188201b400388bd006e08e2104cc4103fb01b4003803c81c3001c6208d09188207f400380e0811333cc044935e840b18140d041fd988201b400381bd03fa2a2458686af187e2c44aa48665102a53843b5849c83fb310461f8605037a001c5558b230d5e068202dc05b00ba41ba0f8c6c519aa10442f584c919b101a603484c9246507be18c8b0683cf168c75e41d19bde353a0d9cbe114b106a604880950a91069e2ec841f1829066e975830a832b049453a41918052))))) (q (q (q (ReplayFast.packedGroup 6 0x1f84a5c86370aea16620bac5930c2a063ca1a8427004e067c4c584f702e9063e213870307cd060e2c986150306009ca858f131c863cb40c791fb203e55d421384f6831f07d463541839d2210ac4ab40eb804e409c56740d9804a06dc012866123ae0a2c11d87f101a204cc5d740d1804a0a2c33091d7015b1afc2c38a8e804b00941428029102a1f84a5c925f01b203440128285005220543f094b90506164c3629017037e3dd48ac8003035e063c73b86150d7e07f49d882db015a1994a06962e81b32be4068c183004a0a142c9823b00c206fc16d82d9002e25ba056c02910360b8c1ae40618e020c0c80b95d1052e4004b0c402580c2060c11b80610306152c012406181b208b436286a304762a1c056854b06e200a440a881d103e2ac43ec878f153a2ae4013806f0fb601843208c0f13a902b611d85ff15f200c43258025004e504c74740618a961b141178027159224dc6144025804a018406e802910360b8c40a85ff015a2f6c1de8bd4815b17fc0568c83077a32da056c0ad1dce2ae2056c0d9045a0ef49f98ac90062087a030c5ff01ba08b405688150d9a1b24a0986890d0e034403040ad815a08b4351827701a21f6c0188d3081a303640a89646815b194c53b402581a200dc11d8025004e13ac6c88029102a1f84a5c859b064e442a012c23b006e0a2401289c30346109c4fd40258512164c075822d13b200dc014881f0f1e206c3b088150ed61f84a5c865324864aa43e58fe304ca520c8fb91fd0b2e087c10b81e1004a02b4033857b047e1c940e34289806e00a440f878f102a52e414483bf006e0a9428d8ac8854b0364543823b0052205411685930d461f6c213846c85132f6c28d8a9d034700a440a80d915762de206cc28906e2060c0d182ad00de0abc06c89cd0a3a0a9455740d985120dc40d182ad01b201ba157c06f0a2a145c15780d9a77e03643608a90855f0a944e342ad8512164c0698289030624e41448371005220743ec8183055e2a720d1c28906e200a440e87d9102a060c11686a3055a068c4998a9715b20abe26b8816855b0a249c3806f054a0dc401488150fc252e492f8ef085130a249c394a9023e291cb5c8012852b1a8c3ed86870d1e1b84af093fb0d2e26da144c29505110a96013823a852b111401b8593205a1afc01488150fc252e411d80c50a6a46d2144c5932bf508de213823a845b2994b088237045a1bbc2c981bf03563dd47e78f53018a0504491819904ee00c47418e6b1b820844a094237998a00dc53f815114c508b606e961082a317fc2c982830d5e0d6c14280370d92205440f87e10f1e08b406e846d0b360a2414a832f146a054411b82f0852b29ec54682f117b50a2614188f7065e58ea116c6af0bfe0a0c14280370d9220543f0835b01ba08b447b828f2c7508b62c985ff0d5e0d6c141822d050a00dc66286c9102a1f8440987730cb609f40db8295051207141488c1f0b360c9c06b836300250a5634a8281162a165a148c5930aea161c1668596851f19445fc42738c961abc139826b21fd09ee2aa895084e718145d542718676563c7014235850600f453f8273050600f413d82352c460a0c01e827b0d5e06f41388ee503ca53843328b111572146456442718ef61e1c138423580de1bc43578b85236e213487a82c70efa1eec36486cb0bc224b411a899084f72e5c28c8b8905160f345d681bd094109ce35785f70d92207c3c78283051600f453f82718de209c428c8647171109c63238b9683e301bc8d681f11fb1012e3a2804a80230044295822b21690966141820f1a0d095e01380ae84a33dc47b44155888a1c04036955d09d653fc12881552479094604683108493525429e8c5721362a12113c06d02af24a41e140b1844e0532042c4770c3e0d145ae88e518e21abc9f486c71036207417187d92c620bb4a66944b0cd219ac0ab80b1010a1f3c29d423d847a001a112c1bd19fa343cb33864b0bf64edc2cb8579044a3432121c46b069d09060368401293108ee003808e833b3f145024027ac6e009a039c6b52c1901360ff8372804f009c88784eb057a013495f80dd19fa0d0c0398881265a0674674823b0a2e298211dc6a5101e1f8c0dacd0f169234320ceca6105862bea013c2bd009a4afc039932d221e13ac06e84b1004e0d141b89203036a1bc40ce8a52836b0d14901932d01a624fc529419d8e9a03961618ae8816f44544c440778b6e0cd2039c04d22221ac2026d10f0762443c1d983432342036c69290550a5a443c27580dd004e01dc214804d0b6e0672026ccef0aa2081a013c34320aa0f5c21484270482090c13b81b52342443c2229637211e081c1cd83b101ba036c15e89db1f56067c03980b71aaa33bc57e86731c7a36b40268e271c7237ac720802715262f8c11d8409030603920dad2bf068614b482a8315076206d423a424384821084214834320aa036c12188331a4a0ec44354243837e405c00b8341105e40044cb4241884e037406d823d047206dc11489b4847b06f4277818108b508e6381959683fb405c97d41338d3e263a090c02b0b5204cc2c1857f210102f660e86c8811f08b4304808f024207f403686c50056186c11e80bd047206f454e423983d21b2440d82e3102a1dac0de80dd03af584404440bd805608b403681fd0c12023c09086c50c3608f42d280bd0342) (ReplayFast.packedGroup 6 0x29f2075d3870dd20d140c888150d4605d41a281910f764e1c07540ed80de1a8c076938700de0d14372829482eb297c673817b15f1054657a86a32c52296a075d3590d460394577962914ad03960758b828037006c514406981c61b14014881500de00f400f83450d4608ec0de800f0ce637e49528e0700d203943ed815102ea14948688585235213dc45a8ebf1cea317c5178141123e374c1088ad282eb1b1449b82bb0cd9054603480d7003e038c298887b1c063cdc6fe835081cb06f497a4069807a08ec00f800f1bf24a940dd81bd01c600a440a877900de1a8c5b687db156621a4034923308ba10ecacd8523136a2ebc06680cb00fe252201ec01f068a06f401e85a3191a00c4743403d81ca007c2918511037a00f401488150ed61a8c55981510fb6149437095e100622bd43bf8c7e82a3007c0de8a65270e5842076d2f50fb5039607186c50e061bea071c237003e06f4072801f0476139409780ed0062038c57a8af908be2bba076c51f0e0242d42d193f70cf227c45cd8ae51b1a4004126896e81c7039411d801f0376038c5598029102a1a8c0768bfd29aa2d1c9c940ed806203940148ab310360b8c1a2868481cb007c28f803d216a492411d8047003e147c01e924901ca5a1407640ff94be334465b91df137503b65bd88b5141e035c0b6833081d7199c58840e5803e08ec1a285270ed2446c27580ff03cd038e2758b2880eb06f400f4047832e10b4023401f804a007c52980e300ea039401288e92c42551c360901708c233c2072c23b004a480c1a280ff00ea038c01386a32c421aa436387bb15d2062c63840e380ea007c01280e301ca294a071c345004a038c0759203004a31b2075c01f004a4f12071c075004a342a054cacd23be24c203ac01f068a009452980a9194e01d407f8cc90d5a1b1c40a877923be26ba03ac01f015208ec03a80e321b6579457140e3804a007c03a819b007a1c04b2982488153007c03a802511d20216098823a80eb0d1403a802519ba294c4d7817f09ae1b3440e87d9004a337411d8027289631c203ac345004a33746538a53135e00de26486cd006720743ec8552803f03ac012834501da00444748cf719f6337400f8b5d2a9220743ec8075175a00dc01982270a66222a03ac02516ba55240088cdd11ca23a411d837b05d604a406e8ca700de13241138c7103da13240128b5d0d5e5524409877303860a0440e87d90f8a206c1718b2718e202141769631299a332413680e301ce01d40548484803f009467d8cf711d203b411d83450d8a00a440d81b701ae0f0c171801f18e2483c96c8cf081db00945748cfb04ce4cb41a2802519f60374b5b8e8e81d703ac11d8027004a33dc5fa8cfb2d6e5952075c03d0052206c1718025068a31c45fa83af19f503460128e3b2b020b149548bf4817b00944d74037804a03744c1402f85924e1a012c02f088a00bc1f180370ca200bc2c986c5297200a440a87e1004a08ec06e85972242166c2ba8327236a44d40cf891b0c2a38ca012c0370ca252e401488150fc2497c01285970aea448489a8d00804b00bc01280dd036e02f201bc02f01ba00da05ec22901d900de01b8285004a00bc11480db01a206dc05e80eb01db196c8eb89c081d700940db85f7005220543f0925f18e622a49074037817a192c2fb80d1004a03ac01b8029102a1f842cb925f0aea03b463988a90d7e2a3a076c0d1005e164c01284a3017a316c35680ed005e11148aa8327236a08ea076c0250cb600bc36287d081d7037401740bd81a2320a017c5ff017a0344641802f006e0094662828507ba02f4068802f050a03ac0a88b0e81d702f40178037004a331414280d1165e1abc364881f0f1e0f741dc8b88817b00bc01b8025198a0a141ee802f050a03ac05e85190bfe318415c81e90d920ef440a40bd81d617fc017828517b60ae43718651006e1a8c05e88150fb62cfc11a8cb681d700bc142859301d62f6c57f8273172503ae2ff827a805f00bc01488150ef21f84a5c835f01d6034460f80250cb6475c01488150fc252e40db91210522292c63c40eb81a200bc01488150fc252e492f8029102a1f84a5c828f18fd00be0688c5101d600bc0768029102a1f84a5c885481db2e94012402f81d6034410c8029102a1f84a5c80250b261b14076802f0c2a05d40088acf036e497c2cb9121195215d44c6402f804a08ec01488150fc252e42c986c50d7e05d400880d72b1206dc92f802f1176483a017c1b70cb6475c211802f078613dc7e28b4d0f0105d6b568bda81db00a440a87e129722154014881501a208643f094b9224203ac0128029102a4fcc5588c9d002232bc012827d01ae06dc90740eb81a2086401488150fc252e401286a323fa165c8908575036e03ac3ed851d112a212c52540eb81a203ac10c94b9005220543f085970aea44842da8a3081d752e40688219005220543f085970aea448401281b7018a1afc4bd40d9925207e45c2802081a30344012828b297208ec01380eb0d8a164c06c9685003f0cdc0138427286a0c8c00f8321131e0882075c23b004e009414580d101b21b141e195e50a46109c0109653084210a43818341019650ac80e80ed00fe513a06cc029102a1f84a5c925f11f9034611d8025051652e42c986c501a2185406c80eb030605d419383cd004a19841458029102a)) (q (ReplayFast.packedGroup 6 0x540148815003e1a8c5b885430fb6190423691d7009b02140128074807b005c00486c50c2a00dc00a94b9004a288c42795c3010a31bc86c4017804a00dc00a80290f7608ec00f86a3039e150c01e86410cb627bc0df880f002e4c5403082db05b225ba01ec025002a007c0e78543006e00a43dd86a3007a11b44f7880f216e4c5201ec01f002a073c012803700522054105804d2236288c01e404d804a00a440a9315007b00943518a53255e2eb201bc025007a06f400a801f0476009c32c8029102a52e46538cfb14a626bc07480370652337485b8f66807b08ec013801f0cb2005401487bb2972002401286c5007a40ac13b803100b64f1430a8d350099016e00f80091731013601286a319f62ba4b148a52807b08ec013806f002a00a440e87d90012007c5ce8b990d3e02e48e280d2806b0284026403384ca2c5a00ac015037a00249ac801f006600d45b08b1914e617cc0d08b66806b00cc00a81bd00124d6400f8031006a2fdc57782051a0900d62f981c51fca59f2019c0092962005400f8657216e005400481bd0066295c4ec89e9038a046452f4033802a06f400f8009006629cc0c882c3102a206c3b582e301122d9a019c015001206f401989391366071408c89ba806700540de86c5006a24f401e81c500662b7c08c8ce6806700249ac80330d8d00f60048caf006e338201ac00924d206f411d80270322206c17181271a0a2bbc1778c78802b00240128cf10012083c03f4009801200940cd807721b6007c00a807700b600d40558a7e806b002401a803d004a066c03b846d0a86037467d89910c0a023c9598c47008f011ca0e408f81ba002401e80252c45016e004801f004a00540cd8077006a00f40478701237e025c37396c714461abc15484eb02aa33ec8d289730f76016c12389ae812f00f40048015006a11b404b9151018d025e004801500ee023c6328b53012e055400f85870012009400a819b26da00d401e95d101ee454401289911aba204c3b988150ef211b405480250d461f6c3488d2b1a3e2d746648163135d025e004801500ee319404781550012009400a8035007a178404b96c10d92205423680d1194e26bc1948a5281a3002401a8025002a178404b96c10d92264440a877901534aec0548a511836273a054c2c30151016e01286a300b62b32063c0250a8627bc3a640778012009400a819b00ee59b44c18009006a00f40684077807a00d400480e080b731540c58a3a807b00d40048025002a066c00f86c5004e00f403b80c71aba206c17183cd2556199402d407780120094213819a807b0024012819b084e00d400480250336009c05c803d003e196401a86bd0012009400a819b06d621c43328d5d10360b8c02dd15100ed00f600480250336007c06a858700b600f46f440d5803e03541aa858700b6022c0e840d5803e00f400480152ace489a01ec58700b6023404e81ff122d00d600f803503f6161caa08275036e1fb201ac009004a00540cd801f007a00d4013902700de035406c8b5d19ba329caa484c9103a1f642a785332bf10366004802519f503560048025003e00540cd803d006a009c81386c5018e357440d82e319f618140748114806b0024012801f002a00f432d90b7012e5b0401a8cfb234a20540db865b216e009467d85330d462eb49889677255e0bfc5294035804a002400a96c1004a332466e93110069025e3ad801e811f00940d9403d803e09d400480250336161c01e934d01b2035201ec009002a00946ba803d0cca009467d8bad17ea4544b3b82b9012d01fe0128b5c807b005400480250366007c2c3865b0c6e0f4cb4882750025005601e8009002a01fc04780e1804a4804068c02517cd02de012846d0052207c3c788150d461f6c2a180d115d1023e004803d002a023c030932103f9023e0048025007a01fc00a801f0b0e1afc014881b0ec252e4549808f03c20704632823b0d7e0a7c056c2dd05be25ba047c02508da00a440a86a30a86311c3ed808f01ba588a047c02526ca288a03fc009004a00f4014881b05c652e400f858724a6199403bcae919e633ea03ac0e919f501a6aa081fb25ed00f600f82750159005692e801e8013007cac786570476048c0dd8021037a1834211812f01c222d401e908900d2564433792bf2976005403a80091ec901d601086c504ee0b8400180cb09ee2b3c0ed814a802b195c3068015059501a612a8633024a35840d38194807b08ec00f86570b0e04bc070860d110a176200fc01f00ea00f4007823a807b01a406e8075007a37e403a8069007a038c00f823b0d02276c03f80b680eb007c0de806901ba007c034808f00ea00f43628077237e1a049d681bb24821b0c90f407780ea007c034808f0d8a1a040b691a10d862f5a03ac01f00d2023c01e834500ea52ec37a860d29ba0d1c885816d2342081c4d48e3101c901d603a8069011e007ca5d86f52d86537401e80e300ee25ca03ac0dd00d3007c034807501c61b1411d96c30c1a0d1456740e58c1a2d4c1588a0f21820d9c8e6407580d2038c037834501d64a94072807515d603b2072c0eb00d2038c00f81bd26b2054457a80e515f10546952935900de0d140a88bb305764bd47ec4151a6b201bc32480e5155a0aec5da40ed97622ab2075c01f037a01a4071806f068a4e1c0c888150f7603b437480eb02a2) (q (ReplayFast.packedGroup 6 0x15c48a40758132201c35f80688023047c03a8011295214ac15980d7056e0dd40f984510a1a14241e78177184e50b468b4075822e066c08f852500ea1c0c443807b0896143428493db26e101ee29280750e061bec08f807b0a1a142420b908d286e02c415a407b80ee1144229837480eb149408f8117007a066c0188077037a04640958bc92d7a01ec00f8075006a068422282b708f200bc21781f706d22c942f089068343149409596bd00ea1434943850880eb112c03a850883370684292811f01ca06f408c83d7008e069c00f8089033656ac1dd919b01c1069e0de8119034e00f432880e500ee011c67781b510061f848ac41b583f60f2c456867e834f07ec32d85312c9247ec38182fb2185068608b803c8337187c08c80e50aee011c0448cef0c4501d62a38545138901ae035826b00e9045e63286610a6201c40f580d701ba0f0c0f7819b084210a412f81170146346412691fa822f045c6a08d23118d066e003806d2d3258140d387030d721b4407b896b0092324419f4061837a33bc30a806123ba043a030c61519de0184380851f110e043e04488b880c303946778119017a44843f487710c2a011c08c8015007a099c3bf802901ba03848508eaa80b700543278046801b066c615857f01c9002e005834703421784006400b823217ec615805b001606dc655405b804e01ac1d583271dda016c08780dd00c1043e2f0810f00c61edc3b8877f04ba405c69641a1808e06842fd8118836700f4014806300290036238800c834f500c51c843683430d1c1ab4195832a2d7c2fd8b56832b17bc2f48b5a801b3c54015800b2c0203ac0068d81034e3ac420783132a523fb47a38443036635940658fc8801b3c54015800b2c0203ac2938195034235f420783132a523fb47a384430366359424f80cb001a141a0d9c4430ac615c487b932b15e100aeb0080eb1e2a36142388ebd0056266c75a85630ae254a400390f680570e1401541a7870e00aa0d1c38b005506861c1802a807f00fc015419b8bea00aa0ccc6010055065e1be802a832b0e3c0154191898600aa0c7c4bb0055062e263802a830717e40154133826627aa0bdc213000d05d6328845482db0ae4b4041638afe08520afc31704850556207907e81031b5c04041518bde14ba0a5c007010904be0a58151025e009c036805482a3095c097414b8052147401e412f8052146c01740b5816a03aa096c08926ed046e46e80ea8013002412c4119801233f208ac009044903fe00481b481e700244e940ed8012082202ac00900a90206004808081d700244de40e9801211fa072c0091a0d038e0048d0281c300244df40d980122dba06ac00915f9034e0048b3481a300244fa40c78012275a05ec00912f102e60048a6e816f002453640ad80122722055c0092d2502a60048a9a812f0024b33408f801212d2044c0092c390216004947080ff0024a2e407d80124dca03bc009121501d60048bd280d7002464040618012297202dc00915ed01360048bfe808f0024687403d8012321201bc009176d00d60048cd280630024674402f801232e2014c00914c100960048cb4803f0024686401d80122da200acafb001300740de8025005200bc65384c90a9601bc0048cf12cfa20543bc88e9002a007c06b911f08ba0264664843b241649a42304029802a03740128015003a33740088bf519f603a4b5b93a2803b00a4012801d19f500a601b8029004a00742a1803100124d6400a801f234a205440987730c9e03746788b5d175a52fc15d8bf503e2477401a4037803a0094574401d802a007c2c086572b1e08ec0dd82711c0600741b14035804a1a8cb11807c806300bc00a80090d8a00c430a823b006e011ca5c80250d8a00d201bc031006e00bc0148015004a311cb1180b6806f00c400486c50c2a00bc00a801f0cb214c411d80370077109c6074037a972009436290b5006b260c56781991d7900c6014801f0942563c00a83d31c0500be06e8014805300a400a81bd005d00a600a80090d8a00a40188cef0c2a064440d8761006a097480095d103c603cc01d80bd01ba057c2a8403580620054632801f27ca00d41008012806b00d401880292ba22d4c05e8c6500121b1430a8cef003e0ac416a8099100e1bd47184035804a00243628cef0c2a00c45498e868063007c0fd865b002a475c018941b21ce00d408d8c128063007c01483dd002900a600a801f039e319401480090d8a007c30a81cf2972009454990d8805307ec035931720ca5a3a00bc0270c36537a00ac01f002e563c0dd823b006e27cc0de802900b600f400480150cae16046fe81c9009a52e4018892d1d1d00a602d8009002a007c00b86570b0206f40dd958f1bfa072401b804d0052206c17188150ed652e40eb405b802e007c00a85810376563c6fe8037047627cc01488150ef203fa026c1cf0e02080c16c8ae4806f002400f8015002e195c2c081bb037a00dc0e782032912129201bc017037a00dc00a80290f761a8c13b803d2c2200c49898d31101d00f600b8037037a04b200bc0150052207c3c78017007a01340128f66809b009467d8a5317ea240466e403d802e00243628615004a0054014881529721a8c01e804d00b609dc5498b751a6a1f6a02dc01500b6319411d801f015a430a026c05b18ca00dc026846c80b700f400b8025006e) (ReplayFast.packedGroup 6 0x99c00b85ef0bf6039408c92bf007a03ac01d801d2d8603a401a80b7233e12e43df87b90f861dbc3b98741020e07743bf828d00520a0402a403b801e01b200bc02f0d4e009400a802b008e00ec0758017006a33cc401877923be00a403d8058802f00ec01786a7004a0054015804708ee005c0588050807700240368045009e183401d96c3016e2a02027c0450cca00ec00e8025002a011c0728089038a53840f2804f006e0aec13381e117e64d7a027c04f0011011601d801d004a00540238119008a05440724045804a046400a802b00b601ec01482c30122009400a805b00f600a416181190cca011c133858700ba44ec022803d0d1a219202ec025002a01ec01482c3002e00d4017804703ca4d7c3b680eb0f7a477a02dc025023200bc3538047002a099c015805b015600dc15d862b003e161c5c5804582321994015805b2276038479f403b805e1a9c0238025002a099c004805b008a199402e81191eea06fc89381af015600dc15d862b003e44ec01d803c80bb1994004806d004a003c0dd8df90112195c2c094e103922634101825304190116004806d004a01149a3805d001e06ec6fc8f1f290e39e4a70807e80bb00940238009005e1a9c00a802b1eea449c02cc0ab00a10116004802f0d4e011c012801504ce00ac7448e871a62170c0228f75224e01460288036808b00240238025002a099c03b806d001e06ec04983891bf209540228b7e80a702747b7402b801201bc429802f0a3200f2012c02f004a00f402381bd023217ec28c832f051e1f9c3e08067001201b4030802b02e900ee28c8829101e1f943de835e805710f486d8034804b0094353802e804b00241958037004a00a4097806d00b6109c01892af0faa03ac49e8552804b1984004806d03d601c40ab80590b9622ca004c047005e0024014804d001204bc02d82c1004a01d401582770152040416282b302160024097803500ba03aa012c05b015630043c3826b0235002602d804700760134017803d0d4e14640128015001201f408982c500a638ec01b4053809a009400a808b003e01f4029877104d2525a004c0470076016c004802f007a009400a808b0a321a9c03b807b015620ac3e080eb01ae467c04c948b006900960268075006e02ac15c85190d4e0094880403b80aa011c0048007007602d408a806b01a902d600392bf0232045400f813f002900ee00480070cb200ea035c65d00750026004805580f600da004c009009900962fd81bd0231002600e80b5018e0a0415c82a100de0214075802500d60022012c0eb00de1464012826b00130154004825121b602e2063c2a105c2021402d8d37012e557a05ac2a105c2021402d80b5022a02a413b8d32816b0a84170808500de02d40de84270c3a30ac75040b5815200540b690ef1ff6039400f81e50b0e4d32058c0ab002e00d2033c93d08c500ae03a802a80b7011c3258119037a016a032c0790161008e74e8e75016a008c6b28e2f290a38741538ba7030a2de2011cd811a7a34ec0bc819f292204a40b281671c3a37ec1538111028a2e9c3a48dd30e46008c053806700ca145432a8211112102d605a8d6525c2524205ad485056902ce28693710a1101d605980b521ce07ec98b865b23ae033403a40b5816a500c00880b303f6196c8eb80c727de4ebc4ab95930041031e05981fb192502d686180b3837a00440978119009a00a4023807d0169017609b91de802f01ec00b802b009f37e4004801c8057011c00b80a904ee013c353805d00b600aa02ec0e50bde34d430a80d92c0a241400e404f801600ba015c0a9025e031c3ed87870052046c02640178eb6319422586bd1f9204948bc400b809e017400581190332032c00b800b009e110c0599117021a00aa059c05d0016013c059844300da037424c810d82b640b200bc00b00ba128c0dc8238801b3f04086400b809e002c32e83492b4e005c006908f0241003600580170692013cacf805d0019005e2ce800b106601740de81bb030e005a005c05d009e04ac00581228257013c24941238b4a00ac21740cb80da013e27080b308865b3c0274091a5be007a027c05d092e009c07280810232185467780dd00f202440978015009e00a2048c1b31a39017627180b30d72598c02e80270246258499b86f7073a592a02ec05d09c602cc35c96630886024418980cb1fd9017602e8091a66e1bdc7c0405d89c602cc35c966306de110c06d84731f92016402e8091231212a48e1902282471b5c35c84e30166110c06d966326761a82065c09f1f8252ba059c0b301961b5c00340cb81da02ce3608263088640b2058c06304ee02a46898efe81473cb45cd4093801e04b2043c123002501ee03d8011270e1be4043408b857e0132043c11f147a5ae4632801280f7047c292807b010e02440498095295250744e2407b8a4a1bec03d808b2d7228f405184530041028e2928a3d2d720044284850d0aba15941e6814d294e00840658d6501d5022e0088f5080f714940089387011601ec1e8927b0a1a107c58d408ba9de0ada03dc52500224e1c51e96b900f605347118021056e523422980cb19fe58cc28680eb016618d4a1c848d1ac901ee292807b24f605ac811407b80224e1c03d8525147a5ae4051808b1c460084a01905f291a114c31a920b1829028e0518169056501ee0c6819280af)))) (q (q (ReplayFast.packedGroup 6 0x48d4a614023803e457c1d88022805700243078f4d074a3cb472182ce8053002400a80250c1e083c6c440258012005456e88ef003e18c41628025005203746b3950311ee12e488f87b90f861dcc3a0802b005e2c640c28e3316161004ade402f802a00bc6ba402b81ce37c46ff8105020e06140ee8b79054601ca014c009002a2b7400f863128e600c40198029005500ce00a88ef1aea007c2fd8d672a06067c1b693e080630054a398d75003e18c4014802b005f17ec5b3402b803e067c719402982fe359a012c0150362086a00ac009058a0acc1588c65002203340d881ad0042009454184ef01be050c00a813901fa1bec36886d51f4a393490f85db005206548479442805300ac7af4015801200446328d690c220052012c009058a0ac40d682b3019a004463280251ad2184479b93550dbd0096004801118ca0b1415980cd056206b401081b1003e04e4ab380250dee00a430786cf0ce63934732802f000607141438ce1006228bc4f080bb05e612cc6654031800602fc7ea8e00805f002416282b10362000c01495670022183c3398139005e032405f402f858a0ac401280290dee03f400f921a80530024162802500520ac4ab3813903620acc1508bd91e6203ec339802f1ebe2cf45cd8e871d8a3ae47978405014a38ca017c009058a0acc5ec80fb1e620ac409c81b1032a00ae00181db23c500a600482b1035a007c0088c6505660334010921f1c0a0c6c36783c91401009616282b1035a03f463282b3019a008437d803902865a1200fc009003e0b140158f290c22009415982b118ca03340d689f3004203f4a1d9684804b00240158f290bc200947bf92690c22007c0148d891aea000c0e2802f1ada2c645b393f90f9500be00480250052007c0158f7f1b1249a400181c50d063ca43088d750aee470c47786fd0bc23bf409888f7087a09bc597402b8012007c014802523861bf4008804911de359c0c8803f1b0213b447b802b1aea06641118d851af625a477e8d5a8057002400f8025005200446b3803f009206f40b882771ada49a46c48d73024e099c019401f803e00a61558008803f002401286fd003e0b8400884f11e521b6c308869d0752446428f80090dfa1bec07e8027856e047c468401f8012009400f86fd191a0b2a012c0090dfa3de42788006803f00248e18025037a009ca81801f0339009600480250dfa3bf45a280090312000c04d92771efe424a013c9351cf900960df81ab00063f140c4401f89e20124534401d84ce3ffa00ad06d037a4e1a008c06d0022005413b40118092001c03680112c0a2e6a00ac06d000e020a008c00900221b4c632806d000e005400f801d0d424b4c0b188d1104a4f0a00fc009002a182c00886d30daa01b4003960518ca03747da86a1004a1bec07e92270562028412d96a71ade4b6a00ac00900221b54632801501ba007c01285ed0c2d00960a1852b1ea6405427a401f8012004436986a10b3a185a00ac011002a185a00ec69f08d253b200ac0090da61b542d1859d0df61a8423294ec802301b40038a83003e0044004815f18ca185c79086b725a61122008c009003e005403680072c0a000c0248c65002235946ed801d03b235ec0cb8d7d081e24d40db86170d6e16ec50895e6803f012403680072c0a06f42d282770022359449a8ddb003b35cc0d18e7e802b01b400380c302710046004806d000e090406e8135033d002600a81bd0012005404080ed002202a413b80af004a580a00ac00901ba005400e801f002201d4014801101a202f408c86a5025e02ac379878f01d600440be809705ed007e008804c802b007400a801102321a9401480650079007600e801f002a004400480270232013402381832775007e00e8009004e007c012c0110295007e162827e803b007408c8009004e066200ec01d0012009c30e401d802201d40048027000e02141708ea0802f014c81740118012002c036802701020464008822901ba02ac00b84d5011e03942bb80e3015a04bc4f140178012004411480ab01ba01b404081190d4a03ac10580171822009200bc011001201b40408017088e44dc6778615021d005e008800901ba08a4036802707a90046004806d010204640138011237e005c0158cef017a002400586c301ca06dc017885d0fa6007c0449679003900be3ef85e92241005e06d8008802300442c3802b04ea005caa090e7036e14da00bc02f002e01b40758009004e020408c86a5017a02ac012402f81ba0022015c00901ba00a4004806d004e01e4017800b0102036c07b81190d4a02dc01e8015008e3444618401180da00ac03d80110012009c040811900fa034c0188035002a04bc35282c3105220ac3b7874f0276042c983821c806b01ec0144031802200ac03d802f805200240368027002a018c01e402b801201b4013801f0022020406e812f02321a9406980ad088a46fc06d857907aa3b4419c8367064a0eec03f90ea8023002403680270102034c00b81190d4a03ac00880dd00fa00960978009001600d401480f3006200dc25f94f0802303ac0db8009004e020408c8c6500222514290802506723994258803d01e600c489180fe804b008409280b2802f0024005870100da13ac293846f00ee02dc098800901ba00a40368027007a01e400a80631b3100260048047004a01b40158015005e) (ReplayFast.packedGroup 6 0x5481e8fe91e5a376a002c0090002001c56e860f2cd2000c00a8013000a2f6c6538caf04d606148ac878905e900160048001000e2b74307801b000613a406f9669002a1aec009801f09963a74385829d02e600145fb8bf500561e946ed8bd51fd2045c13b40058012000400384e900263a7413581851d064174717400380120004003800b01ba08f436b817b1809000600480030022003493b80011896183ca0180c301450006004800d0006004400080170dfe0064174816912e60ec400240198012005c008800109de003493b80191346009a00cc0090dfe4fdc27789dd1736100430886d3056e559c07e8c89223a051c06f40178002003493b80030022500c0618f2d11610006004800d000600041d6867528060b9c79681691aca26ca001c003002e000400989b30032540c6fa4019802e000400181d31995000e006801703aa000c008800915ba373400990651e56062200bc0090022004c307800d24ee0064001401180da0034832801100920034009818924ee000a000c00100220124036800d0b560754001801300523a8c2d78ea10c2e555c0c44001801200342d581d50006004c0008dcd15ba00747b69109002d0076004800109d2373435c800d02a6007433a82e505ce0b8479a816f1ea63c4200ec0090b5600040128add001a07540018013002f0e74a694001801216ac0068013003a008c1d680010cf628e420f841d1ad500060048023075a007400685ab03aa000c009801f002e5444016814908361524a1b8ea31d3a3a6c806814f1c5209142d784051d2e000475083a51af100b600485ab003a008c00b9511005a03ec287850b0d3a2822016c01d0046005c2d58013005a3a746fa847b1d3d00b6004800d2a220eb451c82e706f205bc18e850e802f00241d6800d0b5607540018013003e534c33a8149002d008e00685ab03aa00bc011802c805f007400685ab002600bc33d809f083e107407c94d71d3d00be00484ef001a16ac0ea867b0ce6390c04f8a3912b63cb401780310c22288200ec5ab004a0072018c009012a033420088d1013227741499346805f00240028279173500a62d58c6a804b0034635401d801a16ac0ea8013003e0074b1981a9004a00a469c8ea28053000c2d78029005b0ec40ae40298026007cad483a11d410096004800d0b5607540018013003e0eb40a48ea329a616bc1ce8ea0803b00342d581d50006007c00e80231982009401485af005a0e74760402d8a9a0e7475e40299d7e1534761402580120eb4006801300523a8c0128e34805300241d6800d0b56075400185af073a00340098ea11c6600960b482e6804716ac0aa401d801a16ac0ea80030026007c0ae92451982534c1d8800900060eb4167854d05ce05a471685b31c69005e00182cf248a11ecb50400d801200347c2801d00220eb4126801711610076004800d002202747c28003049a023400f92a105c2443454181251e5a047c06f84ef1aca040c5cd860f13650046036801105c10036050808d003e10dc004808d002600343078ea10032000c1258e7d03be3cb46bc40199d4207040ed8ccd1e9e39f2006c0090026007c00c80531d3e027407c8df502c200b411980a1011a003437f83050e5a005c181812904be35e41278ea30816051484b8dcb1c32029c0258158801b007c04e92a1001a007200cc00900322b74307801d876e026a00cc0091b9a007c950809d011a003417080111e5a13a45418d64801b004c7e2800c802f047400440138012007c16280130dfe373418283030182006400b8009003a004c37f852500da0eb41628305027a142434e83b123c9007600480130dfe0b1418183050182007c4c982790012004c37f82c5060608ac88e85230012007c00982c50dfe0c0c18280c11e9210d200cc009002601b41d686ff058a0c1400f801d1326006427795e5076206fc004800500250076292800900261bfc162830500da0eb427784010012004c00f801d1b9a014c285401d8012004c37f82c5060a0c0c06082790012004c37f82c506060c1411581472239006600480130dfe0b1418183050182010a00ac38d0011004e00482c5003e005435d800705320a6c00e80230302072c30781cd09de13a408494850dea1bdc0d2927d2c5e035c42880131da2053404f832106ce0064b2891908047002400a82c50d760a6c14c800922fe0074003801f180a002c8ea84e901de03c437a86f701be45ec0d591771b2602840df8013026608c491081412045007600480070d76003cb3486d700be069200acfc5001200546b38023058a007401f81bd0c221b5c13b848f173649a435b8c070afe1bd40d5808729d9007601181bd002a09dc6b6801d1ae5008e01280dd004600546b3803f0092007c3189473033e05fc6af4025803e00543188023004a23bc0c780491ace13d401f8d80804b00540118025001200546ba8023001623dc111801f0c62062c02481991b0a36046bd86d506a6272c0f58968804b00fc6b34023802a007c3188025004623bc00588f70082002400a860f1b12026c0e2868324d213a400f802904ee542c1678365078617c2014c009002a183c6c4926909d200ac6ed4023804a00a400484770c1e49a400a809b003e18c46b384bf1b120b1401580232a16376c27788f7223e1f0c5858b1916ce1e3c1e240238046376c05f83a10b66)) (q (ReplayFast.packedGroup 3 0x33406b80cf18c600347bd8508801b00240008015003e001c0cf860f212254347198e2503be357a005c009000a000435d8a40800b00240008015000e59a456e860f001a002c00289b31376259c4d78b39136d002e005800d801200040038add0c1e006c00191d501be005400f88510dea02644c781c9035a20b4130880680170024000800715ba183cb34801f002a339c6728cdd17de4de47ae40058016000c00284cb196d002e0048001000e2b74307801b0006475427480df002a007c42886bb00263a74005870b018a00ac6ed82772a160f0c7d282ce80170024000800709d2004c74e86bb15ba183c385829d02e6) (q (ReplayFast.packedGroup 2 0x41f980091f8a00140008015000e1aec009860f00060a6c7508d792c5e077c3a38e7c8007002400080070c1e042437a8015001606ac00781bf10b21bdc0e680030d76007c00680df1da248b40108b5101ea0d9c2c484131f9a41645a7805700d2527a006c0090002001c3078109002a1bdc7e28005003e) (ReplayFast.packedGroup 0 0x9000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34277 : (runProg 6 (evenMask 217) (s34277,get4 s34277 0) p34277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 46] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h82 h84 h90 h94 h104 h109 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3826,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1067,Z4984,Z1067,Z1067⟩,⟨(R u7 Z1990 7),Z5653,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u20 Z2682 20),(R (R Z7256 u28 28) u92 92),(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4368 u63 63) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u57 Z1248 57),Z5231,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2206,(R Z5750 u120 120),Z2206,Z2206⟩,⟨(R Z2900 u64 64),(R (R Z7690 u28 28) u92 92),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z555,(R (R (R Z4726 u63 63) u120 120) u127 127),Z555,Z555⟩,⟨(R (R Z1653 u92 92) u94 94),Z5424,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u109 Z2334 109),(R (R Z5865 u63 63) u127 127),(R u109 Z2334 109),(R u109 Z2334 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z774,(R Z4861 u76 76),Z774,Z774⟩,⟨Z1822,(R (R Z5531 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u121 Z2538 121),(R (R Z6844 u28 28) u92 92),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3611⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3866,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u82 Z1103 82),Z5005,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u104 Z2057 104),(R (R Z5679 u63 63) u127 127),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z2735,(R (R Z7413 u28 28) u92 92),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4510 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1447,Z5249,Z1447,Z1447⟩,⟨Z2234,Z5775,Z2234,Z2234⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7739 u28 28) u92 92),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u109 Z638 109),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6305,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3375⟩,⟨⟨Z808,(R (R Z4886 u76 76) u120 120),Z808,Z808⟩,⟨Z1852,Z5568,Z1852,Z1852⟩,⟨Z2598,Z6921,Z2598,Z2598⟩,Z3649⟩⟩,⟨⟨⟨Z163,(R Z4042 u76 76),Z163,Z163⟩,⟨(R u7 Z1145 7),(R (R Z5028 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R (R Z5707 u63 63) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2772,Z7488,Z2772,Z2772⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4587 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u62 Z1516 62),Z5272,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2250,(R (R Z5801 u63 63) u127 127),Z2250,Z2250⟩,⟨(R u121 Z3060 121),(R (R Z7766 u28 28) u92 92),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u74 Z683 74),(R Z4804 u76 76),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1746,Z5474,Z1746,Z1746⟩,⟨(R u109 Z2431 109),Z6718,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3439⟩,⟨⟨Z917,Z4923,Z917,Z917⟩,⟨(R Z1895 u45 45),Z5593,(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2645,(R (R Z6982 u28 28) u92 92),Z2645,Z2645⟩,Z3713⟩⟩,⟨⟨⟨Z265,Z4211,Z265,Z265⟩,⟨(R u20 Z1189 20),(R (R Z5056 u63 63) u127 127),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R Z2161 u10 10),Z5734,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u126 Z2818 126),Z7608,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z493,(R Z4684 u120 120),Z493,Z493⟩,⟨(R Z1601 u127 127),Z5298,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2270,(R (R Z5846 u63 63) u127 127),Z2270,Z2270⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z723 7),(R Z4834 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1791,(R (R Z5502 u63 63) u127 127),Z1791,Z1791⟩,⟨(R u104 Z2488 104),Z6806,(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3512⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z4957,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨Z1949,Z5620,Z1949,Z1949⟩,⟨Z2666,Z7024,Z2666,Z2666⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1074,(R Z4988 u120 120),Z1074,Z1074⟩,⟨(R u7 Z1996 7),(R (R Z5662 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u20 Z2686 20),(R (R Z7322 u28 28) u92 92),(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4419 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),Z5235,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2219,Z5755,Z2219,Z2219⟩,⟨(R u57 Z2939 57),(R (R Z7696 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R (R Z4731 u63 63) u127 127),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R (R Z1658 u92 92) u94 94),(R Z5428 u120 120),(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5869 u120 120),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3328⟩,⟨⟨Z780,(R (R Z4865 u76 76) u120 120),Z780,Z780⟩,⟨Z1832,(R (R Z5541 u63 63) u127 127),Z1832,Z1832⟩,⟨(R u121 Z2547 121),Z6849,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3616⟩⟩,⟨⟨⟨Z88,Z3876,Z88,Z88⟩,⟨(R u82 Z1114 82),(R Z5009 u120 120),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u104 Z2069 104),Z5694,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z2746,(R (R Z7444 u28 28) u92 92),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),Z4540,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1469,Z5256,Z1469,Z1469⟩,⟨Z2238,Z5779,Z2238,Z2238⟩,⟨Z3018,(R (R Z7745 u28 28) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z652,(R Z4773 u76 76),Z652,Z652⟩,⟨Z1723,Z5457,Z1723,Z1723⟩,⟨(R u126 Z2388 126),(R (R Z6411 u28 28) u92 92),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3382⟩,⟨⟨(R u1 Z823 1),(R Z4890 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1856 104),Z5573,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2607 u122 122),Z6928,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4062,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,⟨(R u71 Z1158 71),(R Z5039 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),Z5712,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z2781 62),Z7581,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4606,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1555,(R (R Z5276 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2254,(R (R Z5806 u63 63) u127 127),Z2254,Z2254⟩,⟨(R (R Z3093 u28 28) u64 64),Z7800,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z693,(R Z4815 u76 76),Z693,Z693⟩,⟨Z1755,Z5479,Z1755,Z1755⟩,⟨(R Z2452 u127 127),Z6722,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3446⟩,⟨⟨Z954,Z4927,Z954,Z954⟩,⟨(R u109 Z1902 109),Z5598,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2652,Z6990,Z2652,Z2652⟩,Z3729⟩⟩,⟨⟨⟨Z270,Z4240,Z270,Z270⟩,⟨Z1197,Z5212,Z1197,Z1197⟩,⟨(R u74 Z2166 74),Z5738,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z2828,Z7631,Z2828,Z2828⟩⟩,⟨⟨Z515,(R (R Z4692 u63 63) u127 127),Z515,Z515⟩,⟨(R Z1605 u127 127),(R (R Z5302 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2276,(R (R Z5852 u63 63) u127 127),Z2276,Z2276⟩,(R u62 Z3183 62)⟩,⟨⟨(R u71 Z739 71),(R Z4838 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,(R (R Z5508 u63 63) u127 127),Z1797,Z1797⟩,⟨Z2493,Z6816,Z2493,Z2493⟩,Z3527⟩,⟨⟨Z1038,(R (R Z4965 u63 63) u127 127),Z1038,Z1038⟩,⟨(R u104 Z1953 104),Z5633,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u20 Z2670 20),(R (R Z7192 u28 28) u92 92),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1084,Z4992,Z1084,Z1084⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5668,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2706,Z7337,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z324 71),Z4434,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1385,Z5240,Z1385,Z1385⟩,⟨Z2223,(R (R Z5760 u63 63) u127 127),Z2223,Z2223⟩,⟨(R u57 Z2944 57),Z7715,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z620,(R Z4738 u76 76),Z620,Z620⟩,⟨(R u1 Z1672 1),Z5433,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2348,Z6035,Z2348,Z2348⟩,Z3341⟩,⟨⟨Z794,(R Z4870 u76 76),Z794,Z794⟩,⟨(R Z1839 u40 40),Z5547,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2556,Z6868,Z2556,Z2556⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3881,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),Z5016,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2078 104),(R Z5699 u120 120),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2758,(R (R Z7450 u28 28) u92 92),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4552 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5262,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z2242,(R Z5783 u120 120),Z2242,Z2242⟩,⟨(R u57 Z3032 57),(R (R Z7750 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z666,(R Z4778 u76 76),Z666,Z666⟩,⟨Z1734,Z5464,Z1734,Z1734⟩,⟨(R u126 Z2394 126),(R (R Z6495 u28 28) u92 92),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3388⟩,⟨⟨(R u65 Z849 65),(R (R Z4895 u76 76) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1861 104),(R (R Z5580 u63 63) u127 127),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2623,(R (R Z6961 u28 28) u92 92),Z2623,Z2623⟩,Z3672⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4116,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5044 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5716 u63 63) u127 127),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u62 Z2789 62),(R (R Z7589 u28 28) u92 92),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4618 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1574,Z5283,Z1574,Z1574⟩,⟨Z2258,(R (R (R Z5815 u63 63) u120 120) u127 127),Z2258,Z2258⟩,⟨Z3103,Z7813,Z3103,Z3103⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4825 u63 63) u76 76) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u66 66),Z5490,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R Z2477 u64 64),(R (R Z6754 u28 28) u92 92),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3469⟩,⟨⟨(R Z966 u84 84),Z4932,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u109 Z1911 109),(R Z5605 u120 120),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2658,(R (R Z6995 u28 28) u92 92),Z2658,Z2658⟩,Z3756⟩⟩,⟨⟨⟨Z293,Z4316,Z293,Z293⟩,⟨Z1210,(R Z5219 u120 120),Z1210,Z1210⟩,⟨(R u74 Z2177 74),(R (R Z5742 u63 63) u127 127),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z2864,Z7637,Z2864,Z2864⟩⟩,⟨⟨Z538,(R (R Z4706 u63 63) u127 127),Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5307 u120 120),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2285,(R (R Z5856 u63 63) u127 127),Z2285,Z2285⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z746 71),(R Z4843 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1813,Z5515,Z1813,Z1813⟩,⟨(R u104 Z2500 104),Z6828,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z3534⟩,⟨⟨Z1049,Z4975,Z1049,Z1049⟩,⟨(R u104 Z1961 104),Z5639,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2674,(R (R Z7228 u28 28) u92 92),Z2674,Z2674⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1099 u18 18),(R Z4999 u120 120),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u71 Z2019 71),Z5673,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2716 u84 84),(R (R Z7353 u28 28) u92 92),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4467 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z5244 u120 120),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2228,(R Z5771 u120 120),Z2228,Z2228⟩,⟨(R u57 Z2948 57),(R (R Z7734 u28 28) u92 92),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4745 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u65 Z1695 65),(R (R Z5442 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2365 62),Z6087,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3355⟩,⟨⟨Z804,(R (R (R Z4875 u63 63) u76 76) u127 127),Z804,Z804⟩,⟨Z1847,(R Z5556 u120 120),Z1847,Z1847⟩,⟨(R Z2584 u18 18),(R (R Z6907 u28 28) u92 92),(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z5022,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u104 Z2082 104) u120 120),Z5703,(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R Z2767 u125 125),Z7466,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4570,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u62 Z1504 62),(R (R Z5267 u63 63) u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2246,(R (R Z5788 u63 63) u127 127),Z2246,Z2246⟩,⟨(R u121 Z3047 121),(R (R Z7757 u28 28) u92 92),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z676,(R (R (R Z4783 u63 63) u76 76) u127 127),Z676,Z676⟩,⟨Z1740,Z5469,Z1740,Z1740⟩,⟨(R Z2423 u45 45),(R (R Z6539 u28 28) u92 92),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3425⟩,⟨⟨(R u82 Z897 82),(R (R Z4901 u76 76) u120 120),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1868,Z5588,Z1868,Z1868⟩,⟨Z2640,(R (R Z6972 u28 28) u92 92),Z2640,Z2640⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4195,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5051 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z5723,Z2141,Z2141⟩,⟨(R u126 Z2806 126),(R (R Z7594 u28 28) u92 92),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u74 Z473 74),(R (R Z4670 u63 63) u127 127),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1584,Z5294,Z1584,Z1584⟩,⟨Z2262,(R Z5840 u120 120),Z2262,Z2262⟩,⟨(R (R Z3119 u92 92) u122 122),Z7831,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4829 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,Z5495,Z1787,Z1787⟩,⟨Z2484,(R (R Z6769 u28 28) u92 92),Z2484,Z2484⟩,Z3500⟩,⟨⟨(R u20 Z976 20),(R (R Z4936 u63 63) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,(R Z5614 u120 120),Z1931,Z1931⟩,⟨Z2662,Z7010,Z2662,Z2662⟩,Z3762⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4350,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5224,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2194,(R (R Z5746 u63 63) u127 127),Z2194,Z2194⟩,⟨(R (R Z2875 u120 120) u127 127),(R (R Z7651 u28 28) u92 92),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4716,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1640,(R (R (R Z5311 u63 63) u120 120) u127 127),Z1640,Z1640⟩,⟨(R Z2292 u76 76),(R Z5860 u120 120),(R Z2292 u76 76),(R Z2292 u76 76)⟩,(R u126 Z3207 126)⟩,⟨⟨Z758,(R Z4849 u76 76),Z758,Z758⟩,⟨Z1817,(R (R Z5520 u63 63) u127 127),Z1817,Z1817⟩,⟨(R u57 Z2512 57),(R (R Z6839 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3589⟩,⟨⟨Z1056,Z4979,Z1056,Z1056⟩,⟨(R u104 Z1966 104),(R (R Z5649 u63 63) u127 127),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2678,(R (R Z7250 u28 28) u92 92),Z2678,Z2678⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1070,Z4985,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5656,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2683,Z7258,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z315 7),(R Z4412 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1341,(R Z5232 u120 120),Z1341,Z1341⟩,⟨Z2207,(R (R (R Z5751 u63 63) u120 120) u127 127),Z2207,Z2207⟩,⟨(R (R Z2902 u40 40) u64 64),(R (R Z7693 u28 28) u92 92),(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z564,(R (R (R Z4727 u63 63) u120 120) u127 127),Z564,Z564⟩,⟨(R (R Z1654 u92 92) u94 94),Z5425,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨(R u109 Z2336 109),(R Z5866 u120 120),(R u109 Z2336 109),(R u109 Z2336 109)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z775,(R Z4862 u76 76),Z775,Z775⟩,⟨Z1826,Z5532,Z1826,Z1826⟩,⟨(R u121 Z2541 121),(R (R Z6845 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z1108 82),Z5006,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u104 Z2058 104),Z5691,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z2740,Z7421,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4511 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1458,Z5251,Z1458,Z1458⟩,⟨Z2235,(R Z5776 u120 120),Z2235,Z2235⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7740 u28 28) u92 92),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4769 u76 76),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u65 Z1704 65),(R (R Z5453 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6307,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3376⟩,⟨⟨(R Z809 u76 76),(R Z4887 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1853,(R Z5569 u120 120),Z1853,Z1853⟩,⟨(R u82 Z2599 82),Z6924,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z4045 u63 63) u76 76) u127 127),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R u7 Z1146 7),Z5036,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),Z5708,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 Z2774 62),Z7567,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4598,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u62 Z1520 62),Z5273,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2251,Z5803,Z2251,Z2251⟩,⟨(R Z3069 u127 127),(R (R Z7767 u28 28) u92 92),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u74 Z685 74),(R Z4807 u76 76),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1749,Z5475,Z1749,Z1749⟩,⟨Z2432,Z6719,Z2432,Z2432⟩,Z3441⟩,⟨⟨(R u20 Z922 20),Z4924,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1898,(R Z5595 u120 120),Z1898,Z1898⟩,⟨Z2646,Z6984,Z2646,Z2646⟩,Z3715⟩⟩,⟨⟨⟨Z267,Z4214,Z267,Z267⟩,⟨Z1191,Z5208,Z1191,Z1191⟩,⟨(R Z2162 u10 10),(R Z5735 u120 120),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2821 u120 120),Z7615,(R Z2821 u120 120),(R Z2821 u120 120)⟩⟩,⟨⟨Z499,Z4688,Z499,Z499⟩,⟨(R Z1602 u127 127),Z5299,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2271,(R Z5847 u120 120),Z2271,Z2271⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z725 7),(R (R Z4835 u76 76) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1792,(R Z5503 u120 120),Z1792,Z1792⟩,⟨(R u104 Z2489 104),(R (R Z6808 u28 28) u92 92),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3515⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z4959,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R Z1950 u40 40),(R Z5622 u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2667,Z7025,Z2667,Z2667⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3833,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1075,Z4989,Z1075,Z1075⟩,⟨(R u7 Z1997 7),Z5663,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2694,(R (R Z7333 u28 28) u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4420 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1364 u28 28),Z5236,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2220,Z5757,Z2220,Z2220⟩,⟨(R u57 Z2940 57),Z7705,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4732 u63 63) u127 127),Z599,Z599⟩,⟨Z1659,(R (R Z5430 u63 63) u127 127),Z1659,Z1659⟩,⟨(R (R u109 Z2345 109) u125 125),(R (R (R Z5870 u63 63) u120 120) u127 127),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3335⟩,⟨⟨Z782,(R Z4866 u76 76),Z782,Z782⟩,⟨Z1833,Z5544,Z1833,Z1833⟩,⟨(R u121 Z2548 121),Z6850,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3617⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u82 Z1115 82),(R (R Z5011 u63 63) u127 127),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u104 Z2071 104),(R Z5695 u120 120),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z2748,(R (R Z7445 u28 28) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),Z4548,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1470,(R (R Z5257 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2239,(R Z5780 u120 120),Z2239,Z2239⟩,⟨(R u57 Z3020 57),(R (R Z7746 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z654,(R Z4774 u76 76),Z654,Z654⟩,⟨Z1724,Z5458,Z1724,Z1724⟩,⟨(R u126 Z2390 126),Z6443,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3384⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4891 u76 76) u120 120),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u104 Z1857 104),(R Z5574 u120 120),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4084,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5041 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5713,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u62 Z2783 62),Z7586,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4607,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1556,Z5278,Z1556,Z1556⟩,⟨Z2255,(R (R Z5810 u63 63) u127 127),Z2255,Z2255⟩,⟨(R (R Z3094 u28 28) u64 64),Z7801,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u74 Z696 74),(R Z4816 u76 76),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1760 u66 66),(R (R Z5480 u63 63) u127 127),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2454,Z6723,Z2454,Z2454⟩,Z3452⟩,⟨⟨Z958,Z4928,Z958,Z958⟩,⟨Z1903,Z5599,Z1903,Z1903⟩,⟨Z2655,(R (R Z6992 u28 28) u92 92),Z2655,Z2655⟩,Z3732⟩⟩,⟨⟨⟨Z287,(R Z4244 u120 120),Z287,Z287⟩,⟨(R u20 Z1200 20),Z5215,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u74 Z2171 74),Z5739,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2829,(R (R Z7633 u28 28) u92 92),Z2829,Z2829⟩⟩,⟨⟨Z519,Z4696,Z519,Z519⟩,⟨Z1606,Z5303,Z1606,Z1606⟩,⟨Z2279,Z5853,Z2279,Z2279⟩,(R u62 Z3189 62)⟩,⟨⟨(R u71 Z740 71),(R Z4839 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1799,Z5509,Z1799,Z1799⟩,⟨(R u104 Z2495 104),(R (R Z6819 u28 28) u92 92),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3528⟩,⟨⟨Z1041,Z4966,Z1041,Z1041⟩,⟨(R u104 Z1954 104),Z5634,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2671,Z7200,Z2671,Z2671⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1090,Z4993,Z1090,Z1090⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5669 u120 120),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2713 u120 120),Z7339,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4452,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1386,Z5241,Z1386,Z1386⟩,⟨Z2224,Z5768,Z2224,Z2224⟩,⟨(R u57 Z2945 57),Z7727,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z621 u45 45),(R Z4739 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2360 62),Z6059,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3351⟩,⟨⟨Z798,(R Z4872 u76 76),Z798,Z798⟩,⟨(R Z1844 u40 40),(R Z5548 u120 120),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2560,Z6879,Z2560,Z2560⟩,Z3632⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5017,Z1129,Z1129⟩,⟨(R (R u104 Z2079 104) u120 120),Z5700,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨Z2761,(R (R Z7451 u28 28) u92 92),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z361 71),Z4554,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5264,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z2243,(R (R Z5785 u63 63) u127 127),Z2243,Z2243⟩,⟨(R u57 Z3033 57),(R (R Z7751 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z667,(R Z4780 u76 76),Z667,Z667⟩,⟨Z1735,Z5466,Z1735,Z1735⟩,⟨Z2401,Z6497,Z2401,Z2401⟩,Z3390⟩,⟨⟨(R u65 Z853 65),(R (R (R Z4897 u63 63) u76 76) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u104 Z1862 104),(R (R Z5583 u63 63) u127 127),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2632,Z6965,Z2632,Z2632⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4117 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5046 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5718,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u62 Z2790 62),(R (R Z7590 u28 28) u92 92),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4619 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1580,(R (R Z5284 u63 63) u127 127),Z1580,Z1580⟩,⟨Z2259,(R (R Z5816 u63 63) u127 127),Z2259,Z2259⟩,⟨Z3105,Z7827,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z710 7),(R Z4826 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u66 66),(R Z5491 u120 120),(R Z1764 u66 66),(R Z1764 u66 66)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6755,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3470⟩,⟨⟨(R Z967 u84 84),Z4933,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u109 Z1914 109),Z5606,(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2659,(R (R Z6997 u28 28) u92 92),Z2659,Z2659⟩,Z3757⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4326,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1222,(R (R Z5221 u63 63) u127 127),Z1222,Z1222⟩,⟨(R u74 Z2180 74),Z5743,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R (R Z2872 u120 120) u127 127),(R (R Z7645 u28 28) u92 92),(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4707 u63 63) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5308,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2289,(R Z5857 u120 120),Z2289,Z2289⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z748 71),(R (R Z4846 u76 76) u120 120),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,Z5516,Z1814,Z1814⟩,⟨Z2503,(R (R Z6829 u28 28) u92 92),Z2503,Z2503⟩,Z3572⟩,⟨⟨Z1051,(R Z4976 u120 120),Z1051,Z1051⟩,⟨(R u104 Z1962 104),(R Z5640 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u20 Z2675 20),(R (R Z7238 u28 28) u92 92),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1100,Z5000,Z1100,Z1100⟩,⟨(R u71 Z2021 71),Z5676,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7356 u28 28) u92 92),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4468 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5245,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨(R u121 Z2955 121),(R (R Z7735 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z631,(R Z4746 u76 76),Z631,Z631⟩,⟨(R u65 Z1698 65),Z5445,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2367 62),Z6091,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3359⟩,⟨⟨(R Z805 u76 76),(R Z4883 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1849 104),(R (R Z5558 u63 63) u127 127),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2586 u18 18),Z6911,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3644⟩⟩,⟨⟨⟨Z141,(R Z4014 u76 76),Z141,Z141⟩,⟨(R u7 Z1139 7),Z5023,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R (R Z5704 u63 63) u127 127),Z2083,Z2083⟩,⟨(R Z2769 u125 125),Z7471,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z365 71),Z4576,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u62 Z1509 62),Z5268,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2247,Z5796,Z2247,Z2247⟩,⟨(R u121 Z3048 121),(R (R Z7763 u28 28) u92 92),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z677 u10 10),(R Z4800 u76 76),(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1741,(R Z5470 u120 120),Z1741,Z1741⟩,⟨(R (R Z2427 u45 45) u63 63),(R (R Z6553 u28 28) u92 92),(R (R Z2427 u45 45) u63 63),(R (R Z2427 u45 45) u63 63)⟩,Z3427⟩,⟨⟨(R u90 (R u82 Z899 82) 90),(R (R (R (R Z4902 u63 63) u76 76) u120 120) u127 127),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1871,Z5589,Z1871,Z1871⟩,⟨Z2642,Z6975,Z2642,Z2642⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4200,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5053 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2157,(R (R Z5724 u63 63) u127 127),Z2157,Z2157⟩,⟨(R u126 Z2807 126),(R (R Z7595 u28 28) u92 92),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R Z4671 u63 63) u127 127),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1585,(R Z5295 u120 120),Z1585,Z1585⟩,⟨Z2264,Z5841,Z2264,Z2264⟩,⟨(R (R Z3120 u92 92) u122 122),Z7851,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4831 u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z5496 u120 120),Z1788,Z1788⟩,⟨(R u104 Z2485 104),Z6770,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3505⟩,⟨⟨(R u20 Z977 20),Z4952,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1942,(R (R Z5616 u63 63) u127 127),Z1942,Z1942⟩,⟨Z2663,Z7012,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4364,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1232 u120 120),Z5225,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2196,(R Z5747 u120 120),Z2196,Z2196⟩,⟨(R (R Z2876 u120 120) u127 127),Z7663,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z545,(R (R Z4719 u63 63) u127 127),Z545,Z545⟩,⟨Z1641,(R (R Z5312 u63 63) u127 127),Z1641,Z1641⟩,⟨(R Z2293 u76 76),(R (R (R Z5861 u63 63) u120 120) u127 127),(R Z2293 u76 76),(R Z2293 u76 76)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z764,(R Z4850 u76 76),Z764,Z764⟩,⟨Z1818,Z5525,Z1818,Z1818⟩,⟨(R u57 Z2516 57),(R (R Z6840 u28 28) u92 92),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3591⟩,⟨⟨Z1058,Z4980,Z1058,Z1058⟩,⟨Z1969,(R Z5650 u120 120),Z1969,Z1969⟩,⟨(R u20 Z2679 20),(R (R Z7253 u28 28) u92 92),(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1072,Z4986,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5659,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u20 Z2684 20),Z7268,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u7 Z317 7),Z4416,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1355,Z5233,Z1355,Z1355⟩,⟨Z2213,(R (R Z5752 u63 63) u127 127),Z2213,Z2213⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z7694 u28 28) u92 92),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R (R (R Z4728 u63 63) u120 120) u127 127),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5426,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u109 Z2339 109),(R (R (R Z5867 u63 63) u120 120) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,Z3319⟩,⟨⟨Z777,(R Z4863 u76 76),Z777,Z777⟩,⟨Z1827,Z5535,Z1827,Z1827⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z1109 82),Z5007,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u104 Z2061 104),(R (R Z5692 u63 63) u127 127),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2741,(R (R Z7434 u28 28) u92 92),Z2741,Z2741⟩⟩,⟨⟨Z334,(R (R Z4512 u63 63) u127 127),Z334,Z334⟩,⟨Z1459,Z5252,Z1459,Z1459⟩,⟨Z2236,Z5777,Z2236,Z2236⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7741 u28 28) u92 92),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4771 u76 76),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1706,Z5454,Z1706,Z1706⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6407,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3378⟩,⟨⟨(R Z810 u76 76),(R (R (R Z4888 u63 63) u76 76) u127 127),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1854,Z5570,Z1854,Z1854⟩,⟨(R u82 Z2602 82),Z6925,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3653⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R (R Z4046 u63 63) u76 76) u127 127),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,⟨(R u7 Z1148 7),Z5037,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z5710,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u62 Z2777 62),(R (R Z7568 u28 28) u92 92),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4599,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1553,(R Z5274 u120 120),Z1553,Z1553⟩,⟨Z2252,(R Z5804 u120 120),Z2252,Z2252⟩,⟨Z3071,(R (R Z7768 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u74 Z689 74),(R Z4811 u76 76),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1750,Z5477,Z1750,Z1750⟩,⟨(R u109 Z2438 109),Z6720,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3443⟩,⟨⟨(R u20 Z926 20),Z4925,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u109 Z1899 109),Z5596,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2647,Z6985,Z2647,Z2647⟩,Z3716⟩⟩,⟨⟨⟨Z268,Z4218,Z268,Z268⟩,⟨(R u20 Z1193 20),Z5209,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2163,Z5736,Z2163,Z2163⟩,⟨Z2825,Z7627,Z2825,Z2825⟩⟩,⟨⟨Z500,(R (R Z4689 u63 63) u127 127),Z500,Z500⟩,⟨(R Z1603 u127 127),(R Z5300 u120 120),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2273,(R (R Z5849 u63 63) u127 127),Z2273,Z2273⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z733 71),(R Z4836 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1793,(R (R Z5505 u63 63) u127 127),Z1793,Z1793⟩,⟨Z2490,Z6809,Z2490,Z2490⟩,Z3519⟩,⟨⟨Z1023,Z4960,Z1023,Z1023⟩,⟨(R u104 Z1951 104),(R (R Z5624 u63 63) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2668,Z7176,Z2668,Z2668⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3835,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1076,(R (R Z4990 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5665,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2695,Z7335,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z321 71),Z4423,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1365 u28 28),Z5237,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2221,(R Z5758 u120 120),Z2221,Z2221⟩,⟨(R u57 Z2942 57),Z7708,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z602,(R Z4734 u76 76),Z602,Z602⟩,⟨(R u1 Z1663 1),Z5431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u109 Z2346 109) u125 125),(R (R Z5871 u63 63) u127 127),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3337⟩,⟨⟨Z787,(R (R (R Z4867 u63 63) u76 76) u127 127),Z787,Z787⟩,⟨Z1834,Z5545,Z1834,Z1834⟩,⟨(R u121 Z2550 121),Z6859,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3618⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,Z5014,Z1118,Z1118⟩,⟨(R u104 Z2074 104),Z5696,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2755,(R (R Z7446 u28 28) u92 92),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4550 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1472,Z5258,Z1472,Z1472⟩,⟨Z2240,Z5781,Z2240,Z2240⟩,⟨(R u57 Z3021 57),(R (R Z7747 u28 28) u92 92),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z656,(R Z4775 u76 76),Z656,Z656⟩,⟨Z1726,Z5459,Z1726,Z1726⟩,⟨(R u126 Z2391 126),(R (R Z6453 u28 28) u92 92),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3385⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4892 u76 76),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1858,(R (R Z5576 u63 63) u127 127),Z1858,Z1858⟩,⟨Z2619,Z6944,Z2619,Z2619⟩,Z3670⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z5714 u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z2786 62),Z7587,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z4610 u120 120),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1559,Z5279,Z1559,Z1559⟩,⟨Z2256,(R Z5811 u120 120),Z2256,Z2256⟩,⟨(R (R Z3097 u28 28) u64 64),Z7804,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4819 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1761 u66 66),Z5488,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2461,Z6725,Z2461,Z2461⟩,Z3454⟩,⟨⟨Z961,Z4930,Z961,Z961⟩,⟨(R u109 Z1905 109),Z5601,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2656,(R (R Z6993 u28 28) u92 92),Z2656,Z2656⟩,Z3753⟩⟩,⟨⟨⟨Z288,Z4248,Z288,Z288⟩,⟨(R u20 Z1201 20),Z5216,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2173,(R Z5740 u120 120),Z2173,Z2173⟩,⟨(R Z2851 u63 63),Z7634,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z531,(R Z4700 u120 120),Z531,Z531⟩,⟨Z1614,(R Z5304 u120 120),Z1614,Z1614⟩,⟨Z2280,(R Z5854 u120 120),Z2280,Z2280⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z742 71),(R Z4840 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1805,Z5510,Z1805,Z1805⟩,⟨(R u104 Z2497 104),Z6820,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3530⟩,⟨⟨Z1044,Z4967,Z1044,Z1044⟩,⟨Z1956,(R Z5635 u120 120),Z1956,Z1956⟩,⟨Z2672,(R (R Z7217 u28 28) u92 92),Z2672,Z2672⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1097 u18 18),Z4995,(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u71 Z2016 71),Z5670,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2714 u84 84) u120 120),Z7342,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4464,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1387,Z5242,Z1387,Z1387⟩,⟨Z2225,Z5769,Z2225,Z2225⟩,⟨(R u57 Z2946 57),Z7732,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4740 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u65 Z1692 65),Z5436,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2362 62),Z6071,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3352⟩,⟨⟨Z799,(R (R Z4873 u76 76) u120 120),Z799,Z799⟩,⟨(R u104 Z1845 104),Z5549,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2581,Z6901,Z2581,Z2581⟩,Z3633⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3983 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5018 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u104 Z2080 104) u120 120),(R (R Z5701 u63 63) u127 127),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨Z2764,(R (R Z7452 u28 28) u92 92),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z362 71),Z4566,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5265 u120 120),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2244,(R Z5786 u120 120),Z2244,Z2244⟩,⟨(R u57 Z3034 57),(R (R Z7752 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z673 u10 10),(R (R Z4781 u76 76) u120 120),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1736,Z5467,Z1736,Z1736⟩,⟨Z2406,Z6527,Z2406,Z2406⟩,Z3422⟩,⟨⟨(R u65 Z856 65),(R (R Z4898 u76 76) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1863 104),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2634,Z6969,Z2634,Z2634⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4118 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5048 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z5719,Z2136,Z2136⟩,⟨(R u62 Z2792 62),(R (R Z7591 u28 28) u92 92),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4620 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1581,Z5292,Z1581,Z1581⟩,⟨Z2260,Z5838,Z2260,Z2260⟩,⟨Z3114,Z7828,Z3114,Z3114⟩⟩,⟨⟨(R u7 Z713 7),(R Z4827 u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R (R Z5493 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2481,Z6757,Z2481,Z2481⟩,Z3471⟩,⟨⟨(R Z968 u84 84),(R Z4934 u120 120),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1920,(R (R Z5607 u63 63) u127 127),Z1920,Z1920⟩,⟨Z2660,(R (R Z6999 u28 28) u92 92),Z2660,Z2660⟩,Z3759⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4330,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1229 u84 84),Z5222,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2183 u122 122),(R Z5744 u120 120),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R (R Z2873 u120 120) u127 127),(R (R Z7648 u28 28) u92 92),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4708 u63 63) u127 127),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5309 u63 63) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2290 u76 76),Z5858,(R Z2290 u76 76),(R Z2290 u76 76)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z749 71),(R Z4847 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1815,(R Z5518 u120 120),Z1815,Z1815⟩,⟨Z2507,Z6830,Z2507,Z2507⟩,Z3574⟩,⟨⟨Z1053,Z4977,Z1053,Z1053⟩,⟨(R u104 Z1963 104),(R (R Z5642 u63 63) u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u20 Z2676 20),(R (R Z7248 u28 28) u92 92),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1101 u18 18),(R (R Z5001 u63 63) u127 127),(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨(R u71 Z2022 71),(R Z5677 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7358 u28 28) u92 92),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4471,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1391 u89 89) u92 92),(R (R Z5246 u63 63) u127 127),(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,⟨Z2232,(R (R Z5773 u63 63) u127 127),Z2232,Z2232⟩,⟨(R u121 Z2956 121),(R (R Z7737 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u109 Z632 109),(R Z4747 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2368 62),Z6095,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3372⟩,⟨⟨(R Z806 u76 76),(R Z4884 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 Z1850 104),Z5566,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u82 Z2590 82),Z6919,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3645⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4026 u76 76),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1141 7),(R Z5026 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z5705 u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2770 u125 125),Z7472,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),Z4584,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u62 Z1510 62),Z5270,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2248,Z5798,Z2248,Z2248⟩,⟨(R u121 Z3058 121),(R (R Z7764 u28 28) u92 92),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u74 Z679 74),(R Z4802 u76 76),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1743,Z5471,Z1743,Z1743⟩,⟨(R u109 Z2428 109),(R (R Z6555 u28 28) u92 92),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3430⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R (R Z4903 u63 63) u76 76) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R Z1893 u45 45),Z5591,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2643,Z6976,Z2643,Z2643⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4204,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,(R Z5054 u120 120),Z1182,Z1182⟩,⟨(R Z2159 u10 10),Z5732,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R u126 Z2815 126),(R (R Z7596 u28 28) u92 92),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4676,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1590,Z5296,Z1590,Z1590⟩,⟨Z2267,(R (R Z5842 u63 63) u127 127),Z2267,Z2267⟩,⟨(R (R Z3121 u92 92) u122 122),Z7852,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4832 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1789,(R (R Z5498 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2486,Z6772,Z2486,Z2486⟩,Z3509⟩,⟨⟨(R u20 Z980 20),Z4955,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1945 u40 40),Z5618,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2664,Z7016,Z2664,Z2664⟩,Z3764⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4366 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5229,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2198,Z5748,Z2198,Z2198⟩,⟨(R Z2877 u127 127),(R (R Z7688 u28 28) u92 92),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z551,(R (R Z4720 u63 63) u127 127),Z551,Z551⟩,⟨Z1642,Z5418,Z1642,Z1642⟩,⟨(R Z2294 u76 76),(R (R Z5862 u63 63) u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R u126 Z3302 126)⟩,⟨⟨Z770,(R (R (R Z4858 u63 63) u76 76) u127 127),Z770,Z770⟩,⟨Z1820,Z5526,Z1820,Z1820⟩,⟨(R u57 Z2518 57),(R (R Z6841 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3593⟩,⟨⟨Z1060,Z4981,Z1060,Z1060⟩,⟨Z1975,(R (R (R Z5651 u63 63) u120 120) u127 127),Z1975,Z1975⟩,⟨Z2680,(R (R Z7254 u28 28) u92 92),Z2680,Z2680⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1073,Z4987,Z1073,Z1073⟩,⟨(R u7 Z1995 7),Z5661,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u20 Z2685 20),Z7275,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4418 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1358,(R (R Z5234 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2217,Z5754,Z2217,Z2217⟩,⟨(R u57 Z2938 57),(R (R Z7695 u28 28) u92 92),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R (R Z4730 u63 63) u127 127),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨(R Z1656 u94 94),Z5427,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R u109 Z2342 109) u125 125),(R (R Z5868 u63 63) u127 127),(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3326⟩,⟨⟨Z779,(R Z4864 u76 76),Z779,Z779⟩,⟨Z1828,(R Z5539 u120 120),Z1828,Z1828⟩,⟨(R u121 Z2544 121),(R (R Z6847 u28 28) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1112,Z5008,Z1112,Z1112⟩,⟨(R u104 Z2067 104),Z5693,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2744,Z7442,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z335 7),Z4519,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1461,Z5254,Z1461,Z1461⟩,⟨Z2237,(R (R Z5778 u63 63) u127 127),Z2237,Z2237⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7744 u28 28) u92 92),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z646,(R Z4772 u76 76),Z646,Z646⟩,⟨Z1712,Z5455,Z1712,Z1712⟩,⟨(R u126 Z2386 126),(R (R Z6409 u28 28) u92 92),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3380⟩,⟨⟨Z811,(R Z4889 u76 76),Z811,Z811⟩,⟨(R u104 Z1855 104),(R (R Z5571 u63 63) u127 127),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u82 Z2605 82),Z6926,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R (R (R Z4047 u63 63) u76 76) u127 127),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R u7 Z1149 7),Z5038,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),Z5711,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z2780 62),(R (R Z7578 u28 28) u92 92),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z387,Z4602,Z387,Z387⟩,⟨Z1554,Z5275,Z1554,Z1554⟩,⟨Z2253,Z5805,Z2253,Z2253⟩,⟨(R Z3092 u64 64),Z7799,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u74 Z691 74),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1752,(R Z5478 u120 120),Z1752,Z1752⟩,⟨(R u109 Z2440 109),(R (R Z6721 u28 28) u92 92),(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3445⟩,⟨⟨Z943,Z4926,Z943,Z943⟩,⟨Z1900,(R (R Z5597 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2651,Z6986,Z2651,Z2651⟩,Z3725⟩⟩,⟨⟨⟨Z269,Z4239,Z269,Z269⟩,⟨(R u20 Z1195 20),Z5210,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2164,(R (R Z5737 u63 63) u127 127),Z2164,Z2164⟩,⟨Z2826,Z7630,Z2826,Z2826⟩⟩,⟨⟨Z503,(R (R Z4691 u63 63) u127 127),Z503,Z503⟩,⟨(R Z1604 u127 127),Z5301,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2274,(R (R (R Z5851 u63 63) u120 120) u127 127),Z2274,Z2274⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1794,(R (R (R Z5507 u63 63) u120 120) u127 127),Z1794,Z1794⟩,⟨(R u104 Z2491 104),Z6811,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3524⟩,⟨⟨Z1032,(R Z4963 u120 120),Z1032,Z1032⟩,⟨(R u104 Z1952 104),Z5632,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z2669,(R (R Z7178 u28 28) u92 92),Z2669,Z2669⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,Z4991,Z1079,Z1079⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5666,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2700,Z7336,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z322 71),Z4424,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1384,Z5238,Z1384,Z1384⟩,⟨Z2222,Z5759,Z2222,Z2222⟩,⟨(R u57 Z2943 57),Z7714,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z605,(R Z4736 u76 76),Z605,Z605⟩,⟨(R u1 Z1666 1),Z5432,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R (R Z5872 u63 63) u120 120) u127 127),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3339⟩,⟨⟨Z788,(R Z4869 u76 76),Z788,Z788⟩,⟨Z1838,Z5546,Z1838,Z1838⟩,⟨(R u121 Z2551 121),Z6865,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u82 Z1121 82),Z5015,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R u104 Z2077 104) u120 120),(R (R Z5697 u63 63) u127 127),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨Z2757,(R (R Z7449 u28 28) u92 92),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4551 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1487,Z5261,Z1487,Z1487⟩,⟨Z2241,(R (R Z5782 u63 63) u127 127),Z2241,Z2241⟩,⟨(R u57 Z3022 57),(R (R Z7748 u28 28) u92 92),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z661,(R Z4777 u76 76),Z661,Z661⟩,⟨Z1729,(R (R Z5463 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R (R Z6493 u28 28) u92 92),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3386⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z4893 u63 63) u76 76) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1859,(R Z5578 u120 120),Z1859,Z1859⟩,⟨Z2620,Z6960,Z2620,Z2620⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4100,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5043,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),Z5715,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z2787 62),(R (R Z7588 u28 28) u92 92),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4614,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1564,(R Z5282 u120 120),Z1564,Z1564⟩,⟨Z2257,(R (R Z5813 u63 63) u127 127),Z2257,Z2257⟩,⟨Z3102,Z7812,Z3102,Z3102⟩⟩,⟨⟨Z705,(R Z4821 u76 76),Z705,Z705⟩,⟨(R Z1762 u66 66),Z5489,(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6729,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3456⟩,⟨⟨(R Z964 u84 84),Z4931,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u109 Z1908 109),Z5602,(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2657,(R (R Z6994 u28 28) u92 92),Z2657,Z2657⟩,Z3754⟩⟩,⟨⟨⟨Z289,(R (R Z4251 u63 63) u127 127),Z289,Z289⟩,⟨Z1202,Z5217,Z1202,Z1202⟩,⟨(R u74 Z2175 74),Z5741,(R u74 Z2175 74),(R u74 Z2175 74)⟩,⟨Z2863,Z7636,Z2863,Z2863⟩⟩,⟨⟨Z535,Z4704,Z535,Z535⟩,⟨Z1620,(R (R Z5306 u63 63) u127 127),Z1620,Z1620⟩,⟨Z2282,Z5855,Z2282,Z2282⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z745 71),(R Z4842 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1808,Z5511,Z1808,Z1808⟩,⟨(R u104 Z2498 104),Z6822,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3531⟩,⟨⟨Z1046,Z4973,Z1046,Z1046⟩,⟨Z1960,(R (R Z5637 u63 63) u127 127),Z1960,Z1960⟩,⟨(R u20 Z2673 20),Z7225,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1098 u18 18),Z4996,(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u71 Z2018 71),(R (R Z5671 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7343 u28 28) u92 92),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4466 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5243,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2226,Z5770,Z2226,Z2226⟩,⟨(R u57 Z2947 57),(R (R Z7733 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z628,(R Z4742 u76 76),Z628,Z628⟩,⟨(R u65 Z1694 65),(R Z5440 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2364 62),Z6075,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3353⟩,⟨⟨Z800,(R Z4874 u76 76),Z800,Z800⟩,⟨Z1846,(R (R Z5550 u63 63) u127 127),Z1846,Z1846⟩,⟨(R Z2582 u18 18),Z6905,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3641⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3999 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5020 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5702 u120 120),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R Z2766 u125 125),Z7464,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4568,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5266,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z2245,(R (R (R Z5787 u63 63) u120 120) u127 127),Z2245,Z2245⟩,⟨(R u121 Z3046 121),(R (R Z7753 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z675 u10 10),(R Z4782 u76 76),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1739,Z5468,Z1739,Z1739⟩,⟨Z2408,(R (R Z6533 u28 28) u92 92),Z2408,Z2408⟩,Z3424⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R (R (R Z4900 u63 63) u76 76) u127 127),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1864,(R (R Z5586 u63 63) u127 127),Z1864,Z1864⟩,⟨Z2635,Z6971,Z2635,Z2635⟩,Z3679⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4119 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5050 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2138,Z5720,Z2138,Z2138⟩,⟨(R u126 Z2803 126),(R (R Z7593 u28 28) u92 92),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4668,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1582,Z5293,Z1582,Z1582⟩,⟨Z2261,Z5839,Z2261,Z2261⟩,⟨(R Z3118 u122 122),Z7830,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4828 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1773,Z5494,Z1773,Z1773⟩,⟨(R u104 Z2482 104),Z6766,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3472⟩,⟨⟨Z969,Z4935,Z969,Z969⟩,⟨Z1924,Z5610,Z1924,Z1924⟩,⟨Z2661,(R (R Z7000 u28 28) u92 92),Z2661,Z2661⟩,Z3760⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4334,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5223,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2189,Z5745,Z2189,Z2189⟩,⟨(R Z2874 u120 120),(R (R Z7650 u28 28) u92 92),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4712 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5310 u120 120),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2291 u76 76),(R (R Z5859 u63 63) u127 127),(R Z2291 u76 76),(R Z2291 u76 76)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1816,Z5519,Z1816,Z1816⟩,⟨(R u57 Z2509 57),Z6837,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3579⟩,⟨⟨Z1054,(R (R Z4978 u63 63) u127 127),Z1054,Z1054⟩,⟨(R u104 Z1965 104),(R (R Z5646 u63 63) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2677,(R (R Z7249 u28 28) u92 92),Z2677,Z2677⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1102 u18 18),Z5002,(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u71 Z2023 71),Z5678,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2719,(R (R Z7360 u28 28) u92 92),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),Z4475,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1393 u89 89),Z5248,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2233,Z5774,Z2233,Z2233⟩,⟨(R u121 Z2961 121),(R (R Z7738 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4748 u76 76) u120 120),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u65 Z1701 65),Z5448,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6227,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3373⟩,⟨⟨(R Z807 u76 76),(R Z4885 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 Z1851 104),Z5567,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u82 Z2596 82),Z6920,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3647⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4036 u76 76),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1143 7),Z5027,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R (R (R Z5706 u63 63) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2771 u125 125),Z7484,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4586 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u62 Z1515 62),Z5271,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2249,Z5800,Z2249,Z2249⟩,⟨(R u121 Z3059 121),(R (R Z7765 u28 28) u92 92),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,(R Z4803 u76 76),Z680,Z680⟩,⟨Z1744,(R (R Z5472 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u109 Z2429 109),Z6715,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3437⟩,⟨⟨(R (R u82 (R Z913 u66 66) 82) u84 84),Z4922,(R (R u82 (R Z913 u66 66) 82) u84 84),(R (R u82 (R Z913 u66 66) 82) u84 84)⟩,⟨Z1894,Z5592,Z1894,Z1894⟩,⟨Z2644,Z6979,Z2644,Z2644⟩,Z3712⟩⟩,⟨⟨⟨Z247,Z4207,Z247,Z247⟩,⟨(R u20 Z1183 20),(R (R (R Z5055 u63 63) u120 120) u127 127),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R Z2160 u10 10),Z5733,(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u126 Z2816 126),Z7605,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R (R u74 (R Z488 u66 66) 74) u76 76),Z4680,(R (R u74 (R Z488 u66 66) 74) u76 76),(R (R u74 (R Z488 u66 66) 74) u76 76)⟩,⟨Z1591,(R (R Z5297 u63 63) u127 127),Z1591,Z1591⟩,⟨Z2269,Z5843,Z2269,Z2269⟩,(R (R Z3123 u92 92) u122 122)⟩,⟨⟨(R u7 Z722 7),(R Z4833 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1790,(R Z5500 u120 120),Z1790,Z1790⟩,⟨Z2487,(R (R Z6783 u28 28) u92 92),Z2487,Z2487⟩,Z3510⟩,⟨⟨(R u20 Z989 20),Z4956,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1948 u40 40),Z5619,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2665,Z7023,Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4367 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5230,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2200,(R (R Z5749 u63 63) u127 127),Z2200,Z2200⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z7689 u28 28) u92 92),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z553,(R Z4724 u120 120),Z553,Z553⟩,⟨Z1652,Z5421,Z1652,Z1652⟩,⟨(R u109 Z2332 109),(R Z5863 u120 120),(R u109 Z2332 109),(R u109 Z2332 109)⟩,(R u126 Z3303 126)⟩,⟨⟨Z771,(R Z4859 u76 76),Z771,Z771⟩,⟨Z1821,Z5530,Z1821,Z1821⟩,⟨(R u121 Z2535 121),(R (R Z6842 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨Z1064,Z4982,Z1064,Z1064⟩,⟨Z1977,(R (R Z5652 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u20 Z2681 20),(R (R Z7255 u28 28) u92 92),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3824⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34277 ok34277)
