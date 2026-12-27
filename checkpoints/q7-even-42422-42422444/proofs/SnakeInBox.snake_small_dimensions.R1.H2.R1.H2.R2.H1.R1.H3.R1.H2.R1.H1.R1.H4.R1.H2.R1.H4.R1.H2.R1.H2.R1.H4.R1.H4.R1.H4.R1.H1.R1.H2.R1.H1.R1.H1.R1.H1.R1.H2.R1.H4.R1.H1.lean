import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s29037 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3522869) (lf 90117) (lf 90117)) (node (lf 2885984291) (lf 810733701544968220) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 5903651732698609958920) (lf 1581121) (lf 1581121)) (lf 15504007363)) (node (node (lf 352267) (lf 3309929) (lf 352267) (lf 352267)) (node (lf 57727649128485) (lf 8855446054063609479208) (lf 57727649128485) (lf 57727649128485)) (node (lf 129206375243971) (lf 5682272791614206427148) (lf 129206375243971) (lf 129206375243971)) (lf 131407411962059)) (node (node (lf 14027071633) (lf 92365687947275) (lf 14027071633) (lf 14027071633)) (node (lf 3288719399) (lf 918834386253217846) (lf 3288719399) (lf 3288719399)) (node (lf 1080987069898653840) (lf 6272631656766815633428) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 132507057856721)) (node (node (lf 10671595675) (lf 1008911876090232843) (lf 10671595675) (lf 10671595675)) (node (lf 12148162724) (lf 666609718516678668) (lf 12148162724) (lf 12148162724)) (node (lf 123159866687700) (lf 7453223280784909303834) (lf 123159866687700) (lf 123159866687700)) (lf 17114775774))) (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 55528894341157) (lf 139648446742556) (lf 55528894341157) (lf 55528894341157)) (node (lf 5033746499) (lf 7453223270889304653832) (lf 5033746499) (lf 5033746499)) (lf 56631493189671)) (node (node (lf 6346382602072256233604) (lf 3441009) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 128104447385737) (lf 116559775957036) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 8781343810401557757964) (lf 130305886871749) (lf 130305886871749)) (lf 1957999)) (node (node (lf 3557007381) (lf 918828891312324652) (lf 3557007381) (lf 3557007381)) (node (lf 62125695672361) (lf 117660629778496) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544308436063486623764) (lf 6272613643467817746454) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 2023651)) (node (node (lf 88521223397517) (lf 1106020) (lf 88521223397517) (lf 88521223397517)) (node (lf 1107986125593821334) (lf 936831194120192022) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305037) (lf 7453250305681208459296) (lf 15101305037) (lf 15101305037)) (lf 3326217))) (node (node (node (lf 4630618117) (lf 3539277) (lf 4630618117) (lf 4630618117)) (node (lf 56628540137507) (lf 98967321215016) (lf 56628540137507) (lf 56628540137507)) (node (lf 11953868503918561476612) (lf 7674611221371986198536) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 135805726941351)) (node (node (lf 1302673) (lf 3506557) (lf 1302673) (lf 1302673)) (node (lf 129205167038635) (lf 864790091213045812) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 7453232280287582666764) (lf 6375989323) (lf 6375989323)) (lf 132507192090799)) (node (node (lf 954862087519248516) (lf 837768496066019380) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751766673) (lf 13691027532) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232641470535) (lf 7969741119849947774998) (lf 52232641470535) (lf 52232641470535)) (lf 7986667575)) (node (node (lf 6375596059) (lf 1053954472319729740) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 5534653800828964536328) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321375) (lf 7453277329477995986980) (lf 15101321375) (lf 15101321375)) (lf 3473693))) (node (node (node (lf 581639) (lf 3408225) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 8265006128515753967656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 5534689831825006821388) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175145191)) (node (node (lf 3288473613) (lf 10470121500) (lf 3288473613) (lf 3288473613)) (node (lf 11068316686594672508964) (lf 1035926877187637300) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1712209) (lf 8191264172823892541452) (lf 1712209) (lf 1712209)) (lf 9372022478413690945710)) (node (node (lf 270359) (lf 864793387331960843) (lf 270359) (lf 270359)) (node (lf 12550840499) (lf 15033204832) (lf 12550840499) (lf 12550840499)) (node (lf 135804653068439) (lf 7674728322658879438870) (lf 135804653068439) (lf 135804653068439)) (lf 1900760)) (node (node (lf 4362346513) (lf 1144042956669141003) (lf 4362346513) (lf 4362346513)) (node (lf 4362575917) (lf 6493920521460625080328) (lf 4362575917) (lf 4362575917)) (node (lf 123710025179297) (lf 7674755355251759988778) (lf 123710025179297) (lf 123710025179297)) (lf 3326251)))) (node (node (node (node (lf 155659) (lf 3473723) (lf 155659) (lf 155659)) (node (lf 12013838499) (lf 100066027552796) (lf 12013838499) (lf 12013838499)) (node (lf 35738356162593) (lf 720650711330979848) (lf 35738356162593) (lf 35738356162593)) (lf 1053968771877191842)) (node (node (lf 1400971) (lf 3441003) (lf 1400971) (lf 1400971)) (node (lf 3288670217) (lf 98967589650476) (lf 3288670217) (lf 3288670217)) (node (lf 15772278987) (lf 6493929530858903093260) (lf 15772278987) (lf 15772278987)) (lf 1071986469458690250)) (node (node (lf 1543675923) (lf 1144006672784883723) (lf 1543675923) (lf 1543675923)) (node (lf 4228243499) (lf 123157785346106) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 7453232284685629177876) (lf 5839151123) (lf 5839151123)) (lf 1085498367919390896)) (node (node (lf 12550627475) (lf 1144019866924613643) (lf 12550627475) (lf 12550627475)) (node (lf 1499191) (lf 720652914447876108) (lf 1499191) (lf 1499191)) (node (lf 14967005339) (lf 7231889373497756303386) (lf 14967005339) (lf 14967005339)) (lf 3195139))) (node (node (node (lf 1204363) (lf 3260743) (lf 1204363) (lf 1204363)) (node (lf 99517145063587) (lf 8855392004271011168284) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161584323) (lf 747672309095251976) (lf 14161584323) (lf 14161584323)) (lf 108203214782563847118798886)) (node (node (lf 7527046286980775231620) (lf 3359091) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8560081976655523119240) (lf 126455380754476) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8707854109071898132676) (lf 720652910354235404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826572574823)) (node (node (lf 99516339626131) (lf 963864887586111532) (lf 99516339626131) (lf 99516339626131)) (node (lf 91882494582086001678942224) (lf 128655746220096) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 7674566193072293806102) (lf 119311307530389) (lf 119311307530389)) (lf 1859763)) (node (node (lf 720662262378037388) (lf 15435874315) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362526761) (lf 792721503199559712) (lf 4362526761) (lf 4362526761)) (node (lf 14832738461) (lf 891800691847708704) (lf 14832738461) (lf 14832738461)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3293521) (lf 11074084997) (lf 11074084997)) (node (lf 88859811120682653817520134) (lf 810740298614734888) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 116561924366530) (lf 972852292208803848) (lf 116561924366530) (lf 116561924366530)) (lf 9076870068535266394278)) (node (node (lf 1433739) (lf 3408255) (lf 1433739) (lf 1433739)) (node (lf 8633859947400709554314) (lf 117659824472116) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449862223) (lf 7674611223571009454092) (lf 7449862223) (lf 7449862223)) (lf 140203907735727)) (node (node (lf 5838921751) (lf 918833289358835764) (lf 5838921751) (lf 5838921751)) (node (lf 132503030800529) (lf 139651667968076) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748167) (lf 765694404186161174) (lf 119311441748167) (lf 119311441748167)) (lf 2023607)) (node (node (lf 10805829787) (lf 116554944118795) (lf 10805829787) (lf 10805829787)) (node (lf 94905178115550791936065562) (lf 6124949611188743929864) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967038111) (lf 8191147093527231856678) (lf 14967038111) (lf 14967038111)) (lf 3227941))) (node (node (node (lf 1630343) (lf 3514795) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 112161460944936) (lf 26940786663461) (lf 26940786663461)) (node (lf 127008023109831) (lf 6124985642184786214924) (lf 127008023109831) (lf 127008023109831)) (lf 131957033582760)) (node (node (lf 5435957257) (lf 1008892084880637963) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 102266795671606) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396644407632502292496) (lf 5903633724897170210836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 62129856716849)) (node (node (lf 729111) (lf 1008908577555300363) (lf 729111) (lf 729111)) (node (lf 12282388643) (lf 15435874404) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 7674755344256643710998) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007677)) (node (node (lf 123708011454623) (lf 7822176177757792567324) (lf 123708011454623) (lf 123708011454623)) (node (lf 4094009373) (lf 6051207670890045292552) (lf 4094009373) (lf 4094009373)) (node (lf 123709890896033) (lf 1071964470836232254) (lf 123709890896033) (lf 123709890896033)) (lf 3506477)))) (node (node (node (node (lf 548883) (lf 3277119) (lf 548883) (lf 548883)) (node (lf 15235080355) (lf 105563585773596) (lf 15235080355) (lf 15235080355)) (node (lf 12953452704) (lf 7674566185375712411656) (lf 12953452704) (lf 12953452704)) (lf 13134604253569890156580)) (node (node (lf 81000833945388945089052676) (lf 3162479) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318121824421) (lf 7084387488397454164012) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388921925) (lf 7969669056758351577100) (lf 44535388921925) (lf 44535388921925)) (lf 1071985919098699946)) (node (node (lf 12013707411) (lf 837764098019508268) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 139650460008506) (lf 7449600047) (lf 7449600047)) (node (lf 14295916691) (lf 7453367392674450538516) (lf 14295916691) (lf 14295916691)) (lf 974947)) (node (node (lf 18143888236557) (lf 14228185172) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638307581975) (lf 909804098797781004) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060556288154) (lf 7453376403172240179226) (lf 122060556288154) (lf 122060556288154)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 7084324435803647606824) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235342531) (lf 7674593206973476683784) (lf 15235342531) (lf 15235342531)) (lf 135805726957799)) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 1400875) (lf 954857685714108460) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 6493992581253686394892) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 69826438324303)) (node (node (lf 117108525670533) (lf 1035922481624170540) (lf 117108525670533) (lf 117108525670533)) (node (lf 97318524526761) (lf 954868680830386240) (lf 97318524526761) (lf 97318524526761)) (node (lf 990910679573217476) (lf 6125057705276382412822) (lf 990910679573217476) (lf 990910679573217476)) (lf 958549)) (node (node (lf 990879889489035404) (lf 16107233392) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 532533) (lf 972865488697360416) (lf 532533) (lf 532533)) (node (lf 53332690001951) (lf 1044923081460006944) (lf 53332690001951) (lf 53332690001951)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3424597) (lf 13221601413) (lf 13221601413)) (node (lf 127004935774371) (lf 100066832859176) (lf 127004935774371) (lf 127004935774371)) (node (lf 954875284410613892) (lf 8781532959386884407304) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870067985174806694)) (node (node (lf 1695879) (lf 1105931) (lf 1695879) (lf 1695879)) (node (lf 1417261) (lf 128654940913716) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 7453277316283856453644) (lf 16040730831) (lf 16040730831)) (lf 140203773485263)) (node (node (lf 819742003734659206) (lf 12214919222) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8855234388183685070992) (lf 126458065109076) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 122610110881943) (lf 882787994900611094) (lf 122610110881943) (lf 122610110881943)) (lf 16577781975)) (node (node (lf 14966579355) (lf 1144030862913814612) (lf 14966579355) (lf 14966579355)) (node (lf 12550750362) (lf 7231754255613330292744) (lf 12550750362) (lf 12550750362)) (node (lf 53332690018385) (lf 1071947978161766438) (lf 53332690018385) (lf 53332690018385)) (lf 3227943))) (node (node (node (lf 79174032212100) (lf 3457381) (lf 79174032212100) (lf 79174032212100)) (node (lf 3288670247) (lf 11275108392) (lf 3288670247) (lf 3288670247)) (node (lf 1035945575865442438) (lf 7231790286609372577804) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 13355992209000575549514)) (node (node (lf 9731940489) (lf 1144000075715018763) (lf 9731940489) (lf 9731940489)) (node (lf 130304007577741) (lf 116560447045686) (lf 130304007577741) (lf 130304007577741)) (node (lf 132506252353741) (lf 8781325800401094754324) (lf 132506252353741) (lf 132506252353741)) (lf 1657386792661942320)) (node (node (lf 729109) (lf 1144016568389681163) (lf 729109) (lf 729109)) (node (lf 6863008549520194945170) (lf 128658296356966) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287348821) (lf 8781623039076013375510) (lf 53332287348821) (lf 53332287348821)) (lf 2089087)) (node (node (lf 864779649745649808) (lf 7084324429206577840156) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 69823350956087) (lf 675614715057192968) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714698912) (lf 1071975465952673854) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 12953452704) (lf 6125057697579801018376) (lf 12953452704) (lf 12953452704)) (lf 61029942616135)) (node (node (lf 112710479126669) (lf 3309935) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289447) (lf 864785693166534700) (lf 128104984289447) (lf 128104984289447)) (node (lf 1495239061920104460) (lf 6272586616372495335436) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175177933)) (node (node (lf 14161207443) (lf 11543830572) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 1144016568390025274) (lf 11745452199) (lf 11745452199)) (node (lf 1728659) (lf 693636810148102166) (lf 1728659) (lf 1728659)) (lf 1007667)) (node (node (lf 10478020867438799962124) (lf 14362435670) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 135252212596902) (lf 738671711003901972) (lf 135252212596902) (lf 135252212596902)) (node (lf 1810645) (lf 7453223284083444187168) (lf 1810645) (lf 1810645)) (lf 3178761))) (node (node (node (lf 1409359877) (lf 3375437) (lf 1409359877) (lf 1409359877)) (node (lf 810742502000967812) (lf 8264916056523206393896) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1613893) (lf 6494019600652427411464) (lf 1613893) (lf 1613893)) (lf 131407143526599)) (node (node (lf 647199) (lf 3391869) (lf 647199) (lf 647199)) (node (lf 90067113590792198824411146) (lf 7822257255745224917044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465223) (lf 8191093036038052151308) (lf 5436465223) (lf 5436465223)) (lf 110621361578709332299202606)) (node (node (lf 954848892909928580) (lf 1144008871808172043) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 132504104607919) (lf 9371981922920320254016) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 7674584207470803320854) (lf 1761367) (lf 1761367)) (lf 8523800663)) (node (node (lf 4228128799) (lf 17046790270) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 972885279906660420) (lf 1531963) (lf 1531963)) (node (lf 12913288357382309134366) (lf 7453250307880231714852) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3162395))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 8633913988392851816488) (lf 127005875298467) (lf 127005875298467)) (node (lf 12027664488512300269574) (lf 8191291192222633558024) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129454227497)) (node (node (lf 7600842271574581133446) (lf 810733704162213916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 33538124898341) (lf 8486457135990288580660) (lf 33538124898341) (lf 33538124898341)) (node (lf 14966972615) (lf 1071933684510605324) (lf 14966972615) (lf 14966972615)) (lf 9372026984762366017710)) (node (node (lf 7896026205551422750854) (lf 963870385144250422) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 123159664394326) (lf 3959857203) (lf 3959857203)) (node (lf 122609976631495) (lf 999881586957074454) (lf 122609976631495) (lf 122609976631495)) (lf 16510681304)) (node (node (lf 4362346525) (lf 128649974808587) (lf 4362346525) (lf 4362346525)) (node (lf 4094124085) (lf 5682263782215928414216) (lf 4094124085) (lf 4094124085)) (node (lf 1585320401457315872) (lf 8191327237512327004198) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162411))) (node (node (node (lf 92368641532036) (lf 3408231) (lf 92368641532036) (lf 92368641532036)) (node (lf 7046766631) (lf 139649252048936) (lf 7046766631) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 7969660049559096819724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 131407546245323)) (node (node (lf 10805715081) (lf 11275395112) (lf 10805715081) (lf 10805715081)) (node (lf 1062944631225090188) (lf 126456051843126) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1008921229322190992) (lf 693635710636474388) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 132507192107185)) (node (node (lf 729097) (lf 12885426187) (lf 729097) (lf 729097)) (node (lf 3557072917) (lf 139653681234026) (lf 3557072917) (lf 3557072917)) (node (lf 123709622509781) (lf 6125039693076896153626) (lf 123709622509781) (lf 123709622509781)) (lf 14093884496544902398014)) (node (node (lf 1008911880453079184) (lf 6862999529118679597084) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 96114251527134608856891438) (lf 7674521149379438624776) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 6913040483) (lf 8191291226307494019142) (lf 6913040483) (lf 6913040483)) (lf 3391797))))) (node (node (node (node (node (lf 155653) (lf 3227961) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 8486313007608072929308) (lf 2886000675) (lf 2886000675)) (node (lf 4362592317) (lf 6272586614173472079880) (lf 4362592317) (lf 4362592317)) (lf 15504007331)) (node (node (lf 614411) (lf 3342697) (lf 614411) (lf 614411)) (node (lf 2751766537) (lf 9372026945722454507560) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 5903633720499123699724) (lf 15772262603) (lf 15772262603)) (lf 131407411962027)) (node (node (lf 14027202705) (lf 1053934678895296523) (lf 14027202705) (lf 14027202705)) (node (lf 4228259887) (lf 105565599039546) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 6493992585651732906004) (lf 1728595) (lf 1728595)) (lf 132507057856689)) (node (node (lf 10537361555) (lf 105559827677195) (lf 10537361555) (lf 10537361555)) (node (lf 12148162708) (lf 666609718919331852) (lf 12148162708) (lf 12148162708)) (node (lf 14967087307) (lf 7453232287984164061210) (lf 14967087307) (lf 14967087307)) (lf 17114710238))) (node (node (node (lf 1204359) (lf 3162439) (lf 1204359) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 954848889621086236) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6644359235) (lf 7674584199774221926408) (lf 6644359235) (lf 6644359235)) (lf 61029808136231)) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 128104984289417) (lf 117659287601196) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323589) (lf 6051252709085342334988) (lf 130306155323589) (lf 130306155323589)) (lf 62129856929895)) (node (node (lf 5704491029) (lf 954857684640038923) (lf 5704491029) (lf 5704491029)) (node (lf 62126769446957) (lf 123158187999296) (lf 62126769446957) (lf 62126769446957)) (node (lf 102762974708232082422267924) (lf 720658407912374294) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2023635)) (node (node (lf 86322065875085) (lf 819211) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362526773) (lf 765696606900404250) (lf 4362526773) (lf 4362526773)) (node (lf 15101304989) (lf 792721499508572192) (lf 15101304989) (lf 15101304989)) (lf 3195149))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 7822230227550390878248) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940561512599404548) (lf 8781415865796572561416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407143297191)) (node (node (lf 1433745) (lf 3539325) (lf 1433745) (lf 1433745)) (node (lf 129205167055019) (lf 9371810779537410097204) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449731147) (lf 8191102043237306908684) (lf 7449731147) (lf 7449731147)) (lf 140203907735783)) (node (node (lf 1237015) (lf 12080701492) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 126457528238156) (lf 132504104607917) (lf 132504104607917)) (node (lf 65427317907527) (lf 8191102048734865047574) (lf 65427317907527) (lf 65427317907527)) (lf 2089207)) (node (node (lf 4228112407) (lf 1080976068271767559) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 5682227753418909384712) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862815) (lf 8560081973902582349860) (lf 140202833862815) (lf 140202833862815)) (lf 3490077))) (node (node (node (lf 1122439) (lf 3440993) (lf 1122439) (lf 1122439)) (node (lf 8486322024707362447494) (lf 864783494143279144) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 118211393151171) (lf 5682263784414951669772) (lf 118211393151171) (lf 118211393151171)) (lf 132506789404841)) (node (node (lf 5435957261) (lf 918820095219302428) (lf 5435957261) (lf 5435957261)) (node (lf 11068316686594672508940) (lf 1080962874132430900) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 62128917192783) (lf 8560199054298754662412) (lf 62128917192783) (lf 62128917192783)) (lf 1974385)) (node (node (lf 5972959255) (lf 12483354682) (lf 5972959255) (lf 5972959255)) (node (lf 12148170915) (lf 128657893703776) (lf 12148170915) (lf 12148170915)) (node (lf 135804116066455) (lf 7674737329858134196246) (lf 135804116066455) (lf 135804116066455)) (lf 1040507)) (node (node (lf 6509830161) (lf 6346436651858344083484) (lf 6509830161) (lf 6509830161)) (node (lf 4362575901) (lf 7674512142180183867400) (lf 4362575901) (lf 4362575901)) (node (lf 123710025113761) (lf 8191264189316566958122) (lf 123710025113761) (lf 123710025113761)) (lf 3375405)))) (node (node (node (node (lf 286731) (lf 3522875) (lf 286731) (lf 286731)) (node (lf 15235063971) (lf 7084387479601361141788) (lf 15235063971) (lf 15235063971)) (node (lf 4362575921) (lf 7231844327605877866504) (lf 4362575921) (lf 4362575921)) (lf 57731139018789)) (node (node (lf 1663115) (lf 3457387) (lf 1663115) (lf 1663115)) (node (lf 7046832169) (lf 7822230229749414133804) (lf 7046832169) (lf 7046832169)) (node (lf 15772246211) (lf 7231799293808627335180) (lf 15772246211) (lf 15772246211)) (lf 1071986469458690218)) (node (node (lf 1812127763) (lf 810742500255236140) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 12483067962) (lf 7449468971) (lf 7449468971)) (node (lf 14430150867) (lf 6494019607249497178132) (lf 14430150867) (lf 14430150867)) (lf 1085498367650955440)) (node (node (lf 6862900449933387776138) (lf 13691314252) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4228309031) (lf 765688910319009804) (lf 4228309031) (lf 4228309031)) (node (lf 14966939803) (lf 7305676349792728727578) (lf 14966939803) (lf 14966939803)) (lf 3252619))) (node (node (node (lf 1335435) (lf 3293511) (lf 1335435) (lf 1335435)) (node (lf 99517413499043) (lf 9371900838335818137628) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235326147) (lf 7231871349203642138632) (lf 15235326147) (lf 15235326147)) (lf 131407277777123)) (node (node (lf 139275) (lf 3424627) (lf 139275) (lf 139275)) (node (lf 1044928033423917192) (lf 128654404042796) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8117504253868195217548) (lf 7453205258689818394636) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826572574799)) (node (node (lf 117108525670547) (lf 1008900880973791243) (lf 117108525670547) (lf 117108525670547)) (node (lf 91882494649641645491191824) (lf 131954281152576) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 121510599237781) (lf 7969714098252183502870) (lf 121510599237781) (lf 121510599237781)) (lf 1728691)) (node (node (lf 990879889489084564) (lf 15704580202) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 532535) (lf 87968782467104) (lf 532535) (lf 532535)) (node (lf 1826911) (lf 909815090625626144) (lf 1826911) (lf 1826911)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3342673) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120685952419553286) (lf 8486313014205142695976) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 954875284410613892) (lf 1071931485487349768) (lf 954875284410613892) (lf 954875284410613892)) (lf 8781695141208057757862)) (node (node (lf 1695883) (lf 3441023) (lf 1695883) (lf 1695883)) (node (lf 8633913991695816810634) (lf 123157382692916) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448523) (lf 8191120057635816423436) (lf 14027448523) (lf 14027448523)) (lf 140203773485287)) (node (node (lf 84023517546408279781031942) (lf 954862086377865268) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132504104607889) (lf 117661971955796) (lf 132504104607889) (lf 132504104607889)) (node (lf 119311441748119) (lf 8191120063133374562326) (lf 119311441748119) (lf 119311441748119)) (lf 17114783975)) (node (node (lf 10805829783) (lf 1053958868151468043) (lf 10805829783) (lf 10805829783)) (node (lf 102816351084699) (lf 6272523563778688778248) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587295) (lf 936839987327385638) (lf 17114587295) (lf 17114587295)) (lf 3309861))) (node (node (node (lf 9740061023700435124228) (lf 3375461) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751782949) (lf 116559507521576) (lf 2751782949) (lf 2751782949)) (node (lf 963883583311200390) (lf 6272559594774731063308) (lf 963883583311200390) (lf 963883583311200390)) (lf 1925227)) (node (node (lf 3288604689) (lf 85768618082315) (lf 3288604689) (lf 3288604689)) (node (lf 130304007577771) (lf 8633913996089433210934) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396716465226540220432) (lf 6124994653782087483412) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 62129454063665)) (node (node (lf 2214764553) (lf 102261292744715) (lf 2214764553) (lf 2214764553)) (node (lf 12282388627) (lf 15704342628) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 8191291199919214952470) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 208915397509180)) (node (node (lf 106113677893777) (lf 8264898035527627112476) (lf 106113677893777) (lf 106113677893777)) (node (lf 35738356244535) (lf 6124994647185017716744) (lf 35738356244535) (lf 35738356244535)) (node (lf 123709622460577) (lf 1071965570347876414) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)))) (node (node (node (node (lf 548899) (lf 3309887) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 8633941003393546321948) (lf 12013887651) (lf 12013887651)) (node (lf 1581232) (lf 7969714090555602108424) (lf 1581232) (lf 1581232)) (lf 13134604255219358924836)) (node (node (lf 81000834017446539126980612) (lf 3244399) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 92919941079177) (lf 102266124582956) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535388921869) (lf 8191029985643268849676) (lf 44535388921869) (lf 44535388921869)) (lf 16175177963)) (node (node (lf 14161191059) (lf 864785690750451719) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 9371864826031473524794) (lf 11879702699) (lf 11879702699)) (node (lf 1761491) (lf 7674728321559367811092) (lf 1761491) (lf 1761491)) (lf 974931)) (node (node (lf 15944730714125) (lf 14227767307) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 936825696562053132) (lf 100617327796375) (lf 100617327796375)) (node (lf 120960373571738) (lf 8781559990880253329434) (lf 120960373571738) (lf 120960373571738)) (lf 3416479))) (node (node (node (lf 1597603) (lf 3244363) (lf 1597603) (lf 1597603)) (node (lf 810742502202319010) (lf 94569274638376) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 14161633475) (lf 7969741112153366380552) (lf 14161633475) (lf 14161633475)) (lf 131407277777095)) (node (node (lf 253963) (lf 3187075) (lf 253963) (lf 253963)) (node (lf 58827026571307) (lf 100067638165556) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898083468) (lf 738667308863750156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110621361578709332567834702)) (node (node (lf 117110136348821) (lf 1053936877918584843) (lf 117110136348821) (lf 117110136348821)) (node (lf 106114751783085) (lf 963875880085143616) (lf 106114751783085) (lf 106114751783085)) (node (lf 990910679573217428) (lf 6272631657866327261206) (lf 990910679573217428) (lf 990910679573217428)) (lf 958517)) (node (node (lf 1302559) (lf 16107044875) (lf 1302559) (lf 1302559)) (node (lf 434217) (lf 93466340605994) (lf 434217) (lf 434217)) (node (lf 69825498701903) (lf 1071944679626883104) (lf 69825498701903) (lf 69825498701903)) (lf 3227927))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 100617059377319) (lf 7084387486198430908456) (lf 100617059377319) (lf 100617059377319)) (node (lf 116561924366468) (lf 7969885227341442498568) (lf 116561924366468) (lf 116561924366468)) (lf 1908841)) (node (node (lf 1433759) (lf 123154362793995) (lf 1433759) (lf 1433759)) (node (lf 26941055131685) (lf 131953475846196) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 7674638245168773726220) (lf 13893198023) (lf 13893198023)) (lf 140203773485231)) (node (node (lf 963857191810515078) (lf 12214255627) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8855301943827497320592) (lf 128657088397396) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 135804250415303) (lf 909809593067487254) (lf 135804250415303) (lf 135804250415303)) (lf 16577781943)) (node (node (lf 14966579351) (lf 1053959969877868630) (lf 14966579351) (lf 14966579351)) (node (lf 102816283967642) (lf 7453115184498247565320) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332689952801) (lf 7674728331454972461094) (lf 53332689952801) (lf 53332689952801)) (lf 3260711))) (node (node (node (lf 756683911430455428) (lf 3506533) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26940786663433) (lf 126455112319016) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 7305577262904345001996) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13355992209000575549482)) (node (node (lf 10805715085) (lf 774711497837576203) (lf 10805715085) (lf 10805715085)) (node (lf 792728653582860428) (lf 117659958689846) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 132505178579089) (lf 6051225691885624573972) (lf 132505178579089) (lf 132505178579089)) (lf 1657386792259289136)) (node (node (lf 270345) (lf 1144016569262653498) (lf 270345) (lf 270345)) (node (lf 1482805) (lf 131956831289446) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 8560289131788860375062) (lf 5973401685) (lf 5973401685)) (lf 69826438225983)) (node (node (lf 1008894837821505680) (lf 94568469331996) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 69823350956063) (lf 7231799291609604079624) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976446263456) (lf 1071978764487606334) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3260721)))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 10469802012) (lf 29140078370853) (lf 29140078370853)) (node (lf 1597507) (lf 6272631650169745866760) (lf 1597507) (lf 1597507)) (lf 61029942616103)) (node (node (lf 112710479093893) (lf 3342703) (lf 112710479093893) (lf 112710479093893)) (node (lf 128104447402121) (lf 8486367059599694495788) (lf 128104447402121) (lf 128104447402121)) (node (lf 1495237412451287052) (lf 693631312589963276) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16175177901)) (node (node (lf 12013756563) (lf 11543085067) (lf 12013756563) (lf 12013756563)) (node (lf 16040452267) (lf 9371999934020294885434) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 8191048005539336503318) (lf 1744981) (lf 1744981)) (lf 811091)) (node (node (lf 10478020865789331144716) (lf 15033491552) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 135252212596886) (lf 882786899080019988) (lf 135252212596886) (lf 135252212596886)) (node (lf 1810637) (lf 6272640670563140157472) (lf 1810637) (lf 1810637)) (lf 3211529))) (node (node (node (lf 2483101701) (lf 3440973) (lf 2483101701) (lf 2483101701)) (node (lf 810742502202318980) (lf 8486276985408123666472) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 55531042021443) (lf 7231889363602151653384) (lf 55531042021443) (lf 55531042021443)) (lf 131407143526567)) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 9371783757939645825076) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6376005711) (lf 8560027917512914272268) (lf 6376005711) (lf 6376005711)) (lf 110621361574202983892762670)) (node (node (lf 954862087519248530) (lf 1144008872681259052) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106114751766697) (lf 116561923440716) (lf 106114751766697) (lf 106114751766697)) (node (lf 52232775721031) (lf 7231871356900223533078) (lf 52232775721031) (lf 52232775721031)) (lf 8523800631)) (node (node (lf 6375612447) (lf 954875280517398604) (lf 6375612447) (lf 6375612447)) (node (lf 34638710399019) (lf 936857582399258694) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101321431) (lf 7674611236765148987428) (lf 15101321431) (lf 15101321431)) (lf 3195163))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 127005875364007) (lf 8855274917277769089064) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736546106338197510) (lf 8781587002582412951560) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282160193960349040680)) (node (node (lf 1187857) (lf 819740897712504843) (lf 1187857) (lf 1187857)) (node (lf 24741897609229) (lf 8855392017465150701620) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 7453367388276404027404) (lf 16040714439) (lf 16040714439)) (lf 8855513644349823500462)) (node (node (lf 2214780949) (lf 1008906381418037302) (lf 2214780949) (lf 2214780949)) (node (lf 3959873587) (lf 14362116182) (lf 3959873587) (lf 3959873587)) (node (lf 118211661586583) (lf 1044917583901868054) (lf 118211661586583) (lf 118211661586583)) (lf 2015464)) (node (node (lf 6509830173) (lf 131948912345099) (lf 6509830173) (lf 6509830173)) (node (lf 4094124077) (lf 5903624711100845686792) (lf 4094124077) (lf 4094124077)) (node (lf 1585320401054597152) (lf 8560081977201117233194) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195179))) (node (node (node (lf 1138699) (lf 3424615) (lf 1138699) (lf 1138699)) (node (lf 57727112241161) (lf 8486457129393218813992) (lf 57727112241161) (lf 57727112241161)) (node (lf 12175328513094792527882) (lf 8191020978444014092300) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 131407546245291)) (node (node (lf 11879456905) (lf 11274616843) (lf 11879456905) (lf 11879456905)) (node (lf 1062946280693858444) (lf 128655075131446) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080978823360118928) (lf 6051252713483388846100) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 132507192074449)) (node (node (lf 1269787) (lf 12886040640) (lf 1269787) (lf 1269787)) (node (lf 33538661720085) (lf 139654083887216) (lf 33538661720085) (lf 33538661720085)) (node (lf 14564384981) (lf 6272613645666841002010) (lf 14564384981) (lf 14564384981)) (lf 140204310388959)) (node (node (lf 1008911880453062800) (lf 7084360458003596869660) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 96114251527134608856825886) (lf 7969669054559328321544) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 7181475939) (lf 8781650087062056714310) (lf 7181475939) (lf 7181475939)) (lf 3424565))))) (node (node (node (node (node (lf 286725) (lf 3277113) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 8855247889082935050268) (lf 11208532131) (lf 11208532131)) (node (lf 4362592305) (lf 7674539163777948139528) (lf 4362592305) (lf 4362592305)) (lf 15772442819)) (node (node (lf 1155211) (lf 3359083) (lf 1155211) (lf 1155211)) (node (lf 7046766629) (lf 6862999537914772619308) (lf 7046766629) (lf 7046766629)) (node (lf 13893198019) (lf 6051207673089068548108) (lf 13893198019) (lf 13893198019)) (lf 131407411765419)) (node (node (lf 7674638256168252833928) (lf 1080956277062172679) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449485359) (lf 864793389747929146) (lf 7449485359) (lf 7449485359)) (node (lf 5839167571) (lf 7231862348601457147924) (lf 5839167571) (lf 5839167571)) (lf 132507057660081)) (node (node (lf 12550643867) (lf 1053947873035026443) (lf 12550643867) (lf 12550643867)) (node (lf 99517749035156) (lf 675616918174089228) (lf 99517749035156) (lf 99517749035156)) (node (lf 14967087259) (lf 8191102050933888303130) (lf 14967087259) (lf 14967087259)) (lf 3162371))) (node (node (node (lf 1335431) (lf 3211591) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 8486457122796149047324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 6272640657369000624136) (lf 13356277955) (lf 13356277955)) (lf 65427854647335)) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 792726454291169416) (lf 123156845821996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130306155323533) (lf 6125039685380314759180) (lf 130306155323533) (lf 130306155323533)) (lf 69826572574827)) (node (node (lf 5704687637) (lf 954857688331354156) (lf 5704687637) (lf 5704687637)) (node (lf 91880723694654925561987088) (lf 12885721152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12544308434414017740820) (lf 7231844335302459260950) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2023603)) (node (node (lf 88521223348365) (lf 1138788) (lf 88521223348365) (lf 88521223348365)) (node (lf 3691421737) (lf 765696607303057434) (lf 3691421737) (lf 3691421737)) (node (lf 14832804045) (lf 7969786161343779700768) (lf 14832804045) (lf 14832804045)) (lf 3244301))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 88858040197222780681601030) (lf 7896017203845363302440) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289283) (lf 7453277314084833198088) (lf 117111747289283) (lf 117111747289283)) (lf 135805189808295)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (node (lf 129205167022243) (lf 112162266251316) (lf 129205167022243) (lf 129205167022243)) (node (lf 6375989319) (lf 7305676342096147333132) (lf 6375989319) (lf 6375989319)) (lf 132507192058063)) (node (node (lf 3691175955) (lf 12080021515) (lf 3691175955) (lf 3691175955)) (node (lf 106114751733905) (lf 128656551526476) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232641372183) (lf 8781397859094644441110) (lf 52232641372183) (lf 52232641372183)) (lf 2023655)) (node (node (lf 6375596055) (lf 1080976068271767563) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550665770) (lf 5903588682303826657288) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14967038159) (lf 1071946878650138660) (lf 14967038159) (lf 14967038159)) (lf 3522845))) (node (node (node (lf 1237127) (lf 3473761) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8486367057400671240232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 127007486173379) (lf 5903624713299868942348) (lf 127007486173379) (lf 127007486173379)) (lf 15638257833)) (node (node (lf 2214731785) (lf 954848888546885643) (lf 2214731785) (lf 2214731785)) (node (lf 11068316684945203691532) (lf 8855473082258443518004) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192781) (lf 8781559983183671934988) (lf 62128917192781) (lf 62128917192781)) (lf 62129856913489)) (node (node (lf 188425) (lf 12483387450) (lf 188425) (lf 188425)) (node (lf 12148170899) (lf 131956428636256) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571270) (lf 7969885235038023893014) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007723)) (node (node (lf 6510092321) (lf 7084306414808068325404) (lf 6510092321) (lf 6510092321)) (node (lf 4094074925) (lf 7969660047360073564168) (lf 4094074925) (lf 4094074925)) (node (lf 123709890961617) (lf 972874282441359408) (lf 123709890961617) (lf 123709890961617)) (lf 3440941)))) (node (node (node (node (lf 548875) (lf 3162431) (lf 548875) (lf 548875)) (node (lf 11476983971) (lf 102265050841116) (lf 11476983971) (lf 11476983971)) (node (lf 4362477601) (lf 7305631303900850290696) (lf 4362477601) (lf 4362477601)) (lf 13134604255219359170628)) (node (node (lf 1155085) (lf 3506539) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 810742497637990444) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 7453160222693544607756) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1071986469458493610)) (node (node (lf 10134659219) (lf 819749699509993516) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 128655343566906) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 7453250299084138692628) (lf 1745107) (lf 1745107)) (lf 1085497268139327664)) (node (node (lf 1286173) (lf 13690830859) (lf 1286173) (lf 1286173)) (node (lf 4228309015) (lf 882782501033508876) (lf 4228309015) (lf 4228309015)) (node (lf 122060556353738) (lf 7453250302382673575962) (lf 122060556353738) (lf 122060556353738)) (lf 3293443))) (node (node (node (lf 1597579) (lf 3342663) (lf 1597579) (lf 1597579)) (node (lf 99517413531813) (lf 6641602578033813061672) (lf 99517413531813) (lf 99517413531813)) (node (lf 13624729795) (lf 7305658325498614562824) (lf 13624729795) (lf 13624729795)) (lf 128108608643271)) (node (node (lf 253969) (lf 3473779) (lf 253969) (lf 253969)) (node (lf 1044931881915957384) (lf 131952938975276) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8707800064226900869260) (lf 6125057699778824273932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438324327)) (node (node (lf 117110136283283) (lf 94564711235595) (lf 117110136283283) (lf 117110136283283)) (node (lf 91882494649641645491159056) (lf 139650862661696) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 119311307415701) (lf 8191075027137100775446) (lf 119311307415701) (lf 119311307415701)) (lf 135255098540210)) (node (node (lf 990879889489084556) (lf 15704342539) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 450601) (lf 87969185120288) (lf 450601) (lf 450601)) (node (lf 53332690001999) (lf 936836688792502304) (lf 53332690001999) (lf 53332690001999)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3375445) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 8855247895680004816936) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112163408068740) (lf 7453367386077380771848) (lf 112163408068740) (lf 112163408068740)) (lf 9076843046387410583718)) (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (node (lf 8633913990596238000266) (lf 12080414772) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448519) (lf 8560054939110678544396) (lf 14027448519) (lf 14027448519)) (lf 131407411994831)) (node (node (lf 118209782145171) (lf 963869285364187188) (lf 118209782145171) (lf 118209782145171)) (node (lf 7084346957107568115856) (lf 123159530176596) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 122610110881991) (lf 8781415873493153955862) (lf 122610110881991) (lf 122610110881991)) (lf 17114783959)) (node (node (lf 14966595743) (lf 1053958870366240852) (lf 14966595743) (lf 14966595743)) (node (lf 12550815914) (lf 6493884492663606050824) (lf 12550815914) (lf 12550815914)) (node (lf 9371954918370892693662) (lf 972868784883220518) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3162407))) (node (node (node (lf 92918464454789) (lf 3391845) (lf 92918464454789) (lf 92918464454789)) (node (lf 22542605918217) (lf 117659019165736) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035941177349128326) (lf 6493920523659648335884) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 61030076604459)) (node (node (lf 5436088337) (lf 1053928081825431563) (lf 5436088337) (lf 5436088337)) (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298487312) (lf 7674521155976508391444) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 1657386792662138960)) (node (node (lf 270357) (lf 1053944574500093963) (lf 270357) (lf 270357)) (node (lf 12550824099) (lf 16107044964) (lf 12550824099) (lf 12550824099)) (node (lf 9076798001593970114710) (lf 8781587010278994346006) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1941725)) (node (node (lf 123708011454621) (lf 6641602571436743295004) (lf 123708011454621) (lf 123708011454621)) (node (lf 35738356244511) (lf 6272568599774962565128) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976714764496) (lf 1071967769371164734) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326271) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 9371810766343270563868) (lf 15235113123) (lf 15235113123)) (node (lf 1581216) (lf 8191075019440519381000) (lf 1581216) (lf 1581216)) (lf 1892455)) (node (node (lf 86321394720901) (lf 3260783) (lf 86321394720901) (lf 86321394720901)) (node (lf 128104447402149) (lf 837764095402262572) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 6051225687487578062860) (lf 42336231399437) (lf 42336231399437)) (lf 15906726093)) (node (node (lf 10403111059) (lf 864785690750451723) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 954865382295502906) (lf 11879702695) (lf 11879702695)) (node (lf 14430134467) (lf 7674755343157132083220) (lf 14430134467) (lf 14430134467)) (lf 1007715)) (node (node (lf 18143888187405) (lf 14228217940) (lf 18143888187405) (lf 18143888187405)) (node (lf 135801968320663) (lf 972854493581082636) (lf 135801968320663) (lf 135801968320663)) (node (lf 122059885199514) (lf 6125057710773940551712) (lf 122059885199514) (lf 122059885199514)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 3260747) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 774711505958748292) (lf 7527046293573482151976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 15235375299) (lf 8191102041038283653128) (lf 15235375299) (lf 15235375299)) (lf 131407277777063)) (node (node (lf 385035) (lf 3219847) (lf 385035) (lf 385035)) (node (lf 58827831877675) (lf 7084387492795500675124) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 7305649320498383061004) (lf 1695823) (lf 1695823)) (lf 110620845065368920025317422)) (node (node (lf 117110136283269) (lf 1053936880133685292) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783081) (lf 1080969471202197568) (lf 106114751783081) (lf 106114751783081)) (node (lf 990909030104334484) (lf 6493992586751244533782) (lf 990909030104334484) (lf 990909030104334484)) (lf 2023543)) (node (node (lf 2214846491) (lf 17046757502) (lf 2214846491) (lf 2214846491)) (node (lf 532521) (lf 909820591472197674) (lf 532521) (lf 532521)) (node (lf 12913288357932668928030) (lf 6494001601647080685604) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277079))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (node (lf 1630279) (lf 8191246156226359771144) (lf 1630279) (lf 1630279)) (lf 62129454243941)) (node (node (lf 1695903) (lf 774704900767711243) (lf 1695903) (lf 1695903)) (node (lf 33538393350187) (lf 139650057355316) (lf 33538393350187) (lf 33538393350187)) (node (lf 14966972619) (lf 8560081960708442816524) (lf 14966972619) (lf 14966972619)) (lf 140203773452495)) (node (node (lf 963870385950048390) (lf 954863185889493046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8855301943827497287824) (lf 131955623329876) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 119311441649815) (lf 936831191234363414) (lf 119311441649815) (lf 119311441649815)) (lf 16577650871)) (node (node (lf 1318945) (lf 1144031962425442390) (lf 1318945) (lf 1318945)) (node (lf 102816283967642) (lf 7674476113383164837896) (lf 102816283967642) (lf 102816283967642)) (node (lf 53332287299617) (lf 8191246172719034187814) (lf 53332287299617) (lf 53332287299617)) (lf 3309863))) (node (node (node (lf 92368171745412) (lf 3539301) (lf 92368171745412) (lf 92368171745412)) (node (lf 57727649128487) (lf 128654135607336) (lf 57727649128487) (lf 57727649128487)) (node (lf 1663051) (lf 7453151215494289850380) (lf 1663051) (lf 1663051)) (lf 13355992209000575352874)) (node (node (lf 11879456909) (lf 810740300963545128) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693907620) (lf 123157516910646) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 132506252353681) (lf 6125012668180596998164) (lf 132506252353681) (lf 132506252353681)) (lf 132507192107241)) (node (node (lf 5972959241) (lf 12885426183) (lf 5972959241) (lf 5972959241)) (node (lf 3557187621) (lf 139653412798566) (lf 3557187621) (lf 3557187621)) (node (lf 6510288983) (lf 8781650060673777647638) (lf 6510288983) (lf 6510288983)) (lf 14093884496544902529118)) (node (node (lf 1008911880453079196) (lf 7822194192156302082076) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 69823216705591) (lf 7305586267904576503816) (lf 69823216705591) (lf 69823216705591)) (node (lf 1013430876934635680) (lf 1071984262045827134) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3178821) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 128653330300956) (lf 55528357437477) (lf 55528357437477)) (node (lf 4765294659) (lf 6493992579054663139336) (lf 4765294659) (lf 4765294659)) (lf 65427989127239)) (node (node (lf 112711552835717) (lf 3375473) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318121808009) (lf 8633941012189639344172) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912724082885) (lf 7305604284502109274124) (lf 114912724082885) (lf 114912724082885)) (lf 15906480301)) (node (node (lf 7748434236364146507923) (lf 11543863340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040452263) (lf 112163071557696) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 8781343815899115896854) (lf 46734814781461) (lf 46734814781461)) (lf 811059)) (node (node (lf 10478020867438799912972) (lf 15033171979) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1107986125593821334) (lf 720658412006014998) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810589) (lf 747685503234785312) (lf 1810589) (lf 1810589)) (lf 3227913))) (node (node (node (lf 4630585349) (lf 3457357) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 6862999535715749363752) (lf 1368103) (lf 1368103)) (node (lf 55531042086981) (lf 7305676339897124077576) (lf 55531042086981) (lf 55531042086981)) (lf 127008828350631)) (node (node (lf 1187979) (lf 3441021) (lf 1187979) (lf 1187979)) (node (lf 90068884532267569981440010) (lf 105565196386356) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 8781388846397831544844) (lf 7449747535) (lf 7449747535)) (lf 132507192090855)) (node (node (lf 954862087049461892) (lf 819754097288069172) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97318390276241) (lf 117661435084876) (lf 97318390276241) (lf 97318390276241)) (node (lf 52232775720983) (lf 7305658333195195957270) (lf 52232775720983) (lf 52232775720983)) (lf 7986798679)) (node (node (lf 2080595991) (lf 112156897542155) (lf 2080595991) (lf 2080595991)) (node (lf 34638710399003) (lf 999913474740699216) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321423) (lf 8191120070829955956772) (lf 15101321423) (lf 15101321423)) (lf 3277083))) (node (node (node (lf 188423) (lf 3318163) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 105564391079976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12027736550504384708614) (lf 8191327221019652587528) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1621353597059760168)) (node (node (lf 1140957193) (lf 819740903416971292) (lf 1140957193) (lf 1140957193)) (node (lf 33538393350181) (lf 9371900851529957670964) (lf 33538393350181) (lf 33538393350181)) (node (lf 16040845519) (lf 7453376395475658784780) (lf 16040845519) (lf 16040845519)) (lf 9372026984762365821102)) (node (node (lf 188437) (lf 1035927978913873974) (lf 188437) (lf 188437)) (node (lf 3691405331) (lf 128657222615126) (lf 3691405331) (lf 3691405331)) (node (lf 135804653068487) (lf 1071939182068744214) (lf 135804653068487) (lf 135804653068487)) (lf 2015448)) (node (node (lf 53328528777233) (lf 139646433263627) (lf 53328528777233) (lf 53328528777233)) (node (lf 4094124061) (lf 6124985639985762959368) (lf 4094124061) (lf 4094124061)) (node (lf 123710025212065) (lf 1071950177185021994) (lf 123710025212065) (lf 123710025212065)) (lf 3244331))) (node (node (node (lf 106507) (lf 3457383) (lf 106507) (lf 106507)) (node (lf 3288670245) (lf 8634031081983163662376) (lf 3288670245) (lf 3288670245)) (node (lf 13893214411) (lf 8559955859918876213260) (lf 13893214411) (lf 13893214411)) (lf 130307900334283)) (node (node (lf 14026940553) (lf 11275427880) (lf 14026940553) (lf 14026940553)) (node (lf 1433647) (lf 131953610063926) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966672) (lf 6272613642368306118676) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 132507192074417)) (node (node (lf 10404098780955983101962) (lf 963875879145439243) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 93091568025196665124454420) (lf 1053958868151599188) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 720660606935629850) (lf 15101272279) (lf 15101272279)) (lf 140204243271902)) (node (node (lf 1335331) (lf 98966515908636) (lf 1335331) (lf 1335331)) (node (lf 96114251527134608588390430) (lf 8191029983444245594120) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181492323) (lf 8781650092559614853200) (lf 7181492323) (lf 7181492323)) (lf 3473717))))) (node (node (node (node (node (lf 548869) (lf 3359035) (lf 548869) (lf 548869)) (node (lf 11476967587) (lf 9371756723147742019612) (lf 11476967587) (lf 11476967587)) (node (lf 4362592289) (lf 6125039683181291503624) (lf 4362592289) (lf 4362592289)) (lf 15772442787)) (node (node (lf 1269899) (lf 3391851) (lf 1269899) (lf 1269899)) (node (lf 57727112224777) (lf 7084360466799689891884) (lf 57727112224777) (lf 57727112224777)) (node (lf 129206509461699) (lf 6272568601973985820684) (lf 129206509461699) (lf 129206509461699)) (lf 129207851638955)) (node (node (lf 1204243) (lf 1080956277062172683) (lf 1204243) (lf 1204243)) (node (lf 3154468903) (lf 112162668904506) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 7453223277486374420500) (lf 5704933395) (lf 5704933395)) (lf 132506789224625)) (node (node (lf 12550660251) (lf 1080969471201902599) (lf 12550660251) (lf 12550660251)) (node (lf 12148048020) (lf 720652914045222924) (lf 12148048020) (lf 12148048020)) (node (lf 14832722075) (lf 6494019610548032061466) (lf 14832722075) (lf 14832722075)) (lf 3187075))) (node (node (node (lf 1597575) (lf 3227975) (lf 1597575) (lf 1597575)) (node (lf 88255274414891845003001860) (lf 8634031075386093895708) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 6494001586253917896712) (lf 13624713411) (lf 13624713411)) (lf 108203214782563847118798918)) (node (node (lf 7527046286980976582794) (lf 3506545) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1044931881915957412) (lf 11543543852) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 130305886822541) (lf 6272613637970259607564) (lf 130305886822541) (lf 130305886822541)) (lf 62129856929871)) (node (node (lf 46732801187861) (lf 963864884028997643) (lf 46732801187861) (lf 46732801187861)) (node (lf 91882494649641645491191848) (lf 126456722931776) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 12544308436063486509076) (lf 7305631311597431685142) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 1859795)) (node (node (lf 121506840682645) (lf 15436144742) (lf 121506840682645) (lf 121506840682645)) (node (lf 450613) (lf 909811795379175450) (lf 450613) (lf 450613)) (node (lf 14832803997) (lf 8560081971703559094304) (lf 14832803997) (lf 14832803997)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3244369) (lf 10000343173) (lf 10000343173)) (node (lf 88859811084653856798556166) (lf 8264952085320225423400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 936823494652968968) (lf 117111747289221) (lf 117111747289221)) (lf 9076870068535266394310)) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 116560312827956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 7453250294686092181516) (lf 7449731143) (lf 7449731143)) (lf 132507192058031)) (node (node (lf 3691241495) (lf 12080734260) (lf 3691241495) (lf 3691241495)) (node (lf 132504104607913) (lf 131955086458956) (lf 132504104607913) (lf 132504104607913)) (node (lf 103367511432038939215151126) (lf 6494019608349008805910) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2023639)) (node (node (lf 6375858207) (lf 1008922871206674443) (lf 6375858207) (lf 6375858207)) (node (lf 94905178124558541550665754) (lf 6051162634893771505672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17114587351) (lf 765703200279183398) (lf 17114587351) (lf 17114587351)) (lf 3195173))) (node (node (node (lf 1368199) (lf 3490145) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 9371810772940340330536) (lf 1384489) (lf 1384489)) (node (lf 127008023044291) (lf 6051198665889813790732) (lf 127008023044291) (lf 127008023044291)) (lf 16175145129)) (node (node (lf 3288473609) (lf 954848892238331932) (lf 3288473609) (lf 3288473609)) (node (lf 11068316686594672459788) (lf 9371981916323250487348) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 62128917192721) (lf 5682272796012252938260) (lf 62128917192721) (lf 62128917192721)) (lf 62129856913457)) (node (node (lf 5972877321) (lf 954865381221548043) (lf 5972877321) (lf 5972877321)) (node (lf 12550856883) (lf 139653010145376) (lf 12550856883) (lf 12550856883)) (node (lf 8191327264458147414166) (lf 8191246163922941165590) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1007675)) (node (node (lf 106113677910173) (lf 92369446043676) (lf 106113677910173) (lf 106113677910173)) (node (lf 4094074909) (lf 5903633718300100444168) (lf 4094074909) (lf 4094074909)) (node (lf 123709890961569) (lf 1071953475719905328) (lf 123709890961569) (lf 123709890961569)) (lf 3457325)))) (node (node (node (node (lf 286739) (lf 3244351) (lf 286739) (lf 286739)) (node (lf 12013854883) (lf 9371783744745506291740) (lf 12013854883) (lf 12013854883)) (node (lf 11806208975238779502624) (lf 7453205256490795139080) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 13134604255219359170596)) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 7046766601) (lf 100067101294636) (lf 7046766601) (lf 7046766601)) (node (lf 1679437) (lf 7674521151578461880332) (lf 1679437) (lf 1679437)) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 837764092583575563) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 131953878499386) (lf 7449468967) (lf 7449468967)) (node (lf 14295916739) (lf 1071938082557116436) (lf 14295916739) (lf 14295916739)) (lf 1007735)) (node (node (lf 18143888236565) (lf 13691347020) (lf 18143888236565) (lf 18143888236565)) (node (lf 3691307031) (lf 891789700288266252) (lf 3691307031) (lf 3691307031)) (node (lf 122060556353690) (lf 999883785980330010) (lf 122060556353690) (lf 122060556353690)) (lf 3318163))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 99517145063557) (lf 6862963506918730334248) (lf 99517145063557) (lf 99517145063557)) (node (lf 14161600707) (lf 7453232278088559411208) (lf 14161600707) (lf 14161600707)) (lf 128108608643239)) (node (node (lf 385041) (lf 3252619) (lf 385041) (lf 385041)) (node (lf 1044931881915941000) (lf 139649520484396) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 8707854109071898132620) (lf 6272631652368769122316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 61030076833871)) (node (node (lf 99516339626117) (lf 94567328940076) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645356941328) (lf 7896125303430559924288) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 121510330671253) (lf 8781370837496880168982) (lf 121510330671253) (lf 121510330671253)) (lf 958565)) (node (node (lf 990878240020267148) (lf 15704612970) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362510377) (lf 882793496149786656) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701911) (lf 972865486348337184) (lf 69825498701911) (lf 69825498701911)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3391829) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707747) (lf 9371756729744811786280) (lf 100616656707747) (lf 100616656707747)) (node (lf 116561454579844) (lf 7674728314962298044424) (lf 116561454579844) (lf 116561454579844)) (lf 9076870068535266164902)) (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (node (lf 8633913991695749628042) (lf 126455917625396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 8781415867995595816972) (lf 14966989007) (lf 14966989007)) (lf 131407411994799)) (node (node (lf 118209782210711) (lf 1144013270459334708) (lf 118209782210711) (lf 118209782210711)) (node (lf 8855301943827497320616) (lf 14227898452) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 135804653084887) (lf 792716001950433302) (lf 135804653084887) (lf 135804653084887)) (lf 17114783927)) (node (node (lf 10671579287) (lf 1144030862041055243) (lf 10671579287) (lf 10671579287)) (node (lf 12550815898) (lf 630578718783406088) (lf 12550815898) (lf 12550815898)) (node (lf 1843297) (lf 999890383050096678) (lf 1843297) (lf 1843297)) (lf 3211559))) (node (node (node (lf 756683911430455428) (lf 3424613) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 57727112241189) (lf 123156577386536) (lf 57727112241189) (lf 57727112241189)) (node (lf 1035945575395639430) (lf 666609714825691148) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 58830516477995)) (node (node (lf 5436219409) (lf 1080949679992307723) (lf 5436219409) (lf 5436219409)) (node (lf 130304007577765) (lf 112162400469046) (lf 130304007577765) (lf 130304007577765)) (node (lf 12396716473473078771728) (lf 7969669061156398088212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1657386792662138928)) (node (node (lf 172041) (lf 1053944576715079738) (lf 172041) (lf 172041)) (node (lf 12550824083) (lf 17046683748) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 8191327228716233981974) (lf 1777753) (lf 1777753)) (lf 1933532)) (node (node (lf 123708011454609) (lf 6862963500321660567580) (lf 123708011454609) (lf 123708011454609)) (node (lf 69823350956091) (lf 6493929528659879837704) (lf 69823350956091) (lf 69823350956091)) (node (lf 1013431976714764448) (lf 1071971067906097214) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 116558702215196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953452704) (lf 8781370829800298774536) (lf 12953452704) (lf 12953452704)) (lf 57731273482311)) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318121824393) (lf 105564659515436) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 6125012663782550487052) (lf 44535388872717) (lf 44535388872717)) (lf 15906726061)) (node (node (lf 12013723795) (lf 11543085063) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 9371900854828492554298) (lf 16040468655) (lf 16040468655)) (node (lf 1728707) (lf 5903651740395191353366) (lf 1728707) (lf 1728707)) (lf 1007699)) (node (node (lf 10477894764999764770828) (lf 14362402902) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 100617260679318) (lf 675621316220600340) (lf 100617260679318) (lf 100617260679318)) (node (lf 1843421) (lf 6272631663363885400096) (lf 1843421) (lf 1843421)) (lf 3383707))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 810740302977712260) (lf 7822194198753371848744) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 8338874188302428700867) (lf 8781397851398063046664) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108608413863)) (node (node (lf 647179) (lf 3375485) (lf 647179) (lf 647179)) (node (lf 58827831894059) (lf 102266661453876) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465227) (lf 7453223273088327909388) (lf 5436465227) (lf 5436465227)) (lf 110621361578709332567638062)) (node (node (lf 810733704834072708) (lf 1080958476085461003) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 132503030849705) (lf 8634112159970596012096) (lf 132503030849705) (lf 132503030849705)) (node (lf 990910679573102740) (lf 738672806421889046) (lf 990910679573102740) (lf 990910679573102740)) (lf 8523800679)) (node (node (lf 2214846487) (lf 17046683659) (lf 2214846487) (lf 2214846487)) (node (lf 1405158271735988264) (lf 936856482887630916) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 105785658228184424395685918) (lf 747687702258040868) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3293463))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 7822257249148155150376) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687883331) (lf 7674755336560062316552) (lf 56630687883331) (lf 56630687883331)) (lf 57731273498665)) (node (node (lf 1695919) (lf 774704907143184412) (lf 1695919) (lf 1695919)) (node (lf 26941055131661) (lf 954862083760619572) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 909804095509348364) (lf 16040714443) (lf 16040714443)) (lf 9372026984762366017742)) (node (node (lf 963870386419851398) (lf 963870384875814966) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 8855301943827363070096) (lf 139652204838996) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 135804250415255) (lf 972859988790198294) (lf 135804250415255) (lf 135804250415255)) (lf 16577798361)) (node (node (lf 6509830175) (lf 123152013983755) (lf 6509830175) (lf 6509830175)) (node (lf 4362575931) (lf 5534689829625983565832) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401457315920) (lf 8191291208715307974694) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326247))) (node (node (node (lf 92368641532038) (lf 3359079) (lf 92368641532038) (lf 92368641532038)) (node (lf 2751782921) (lf 131952670539816) (lf 2751782921) (lf 2751782921)) (node (lf 12175202411205714526218) (lf 7674512144379207122956) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 13355992207350703931434)) (node (node (lf 14026940557) (lf 819747500218302504) (lf 14026940557) (lf 14026940557)) (node (lf 1062946280693907596) (lf 12214632502) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069898670284) (lf 6272586620770541846548) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 132507192107217)) (node (node (lf 729121) (lf 12886007872) (lf 729121) (lf 729121)) (node (lf 4094074917) (lf 131957099724906) (lf 4094074917) (lf 4094074917)) (node (lf 6510288981) (lf 6051252716781923729434) (lf 6510288981) (lf 6510288981)) (lf 14093884496544902529086)) (node (node (lf 8265006124671624773776) (lf 774704904525938716) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 96111964126363120197550110) (lf 7453160220494521352200) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1859683) (lf 8781560015069509140550) (lf 1859683) (lf 1859683)) (lf 3326257)))) (node (node (node (node (lf 1597573) (lf 3195205) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 131951865233436) (lf 55528894308389) (lf 55528894308389)) (node (lf 5033730115) (lf 7231862342004387381256) (lf 5033730115) (lf 5033730115)) (lf 57731273252903)) (node (node (lf 112711552966797) (lf 3408241) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289445) (lf 112161729380396) (lf 128104984289445) (lf 128104984289445)) (node (lf 130306155323595) (lf 7453178237092054122508) (lf 130306155323595) (lf 130306155323595)) (lf 1080994218401956012)) (node (node (lf 1220629) (lf 918828887084204043) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 116561118134336) (lf 1450033) (lf 1450033)) (node (lf 12544308436063486623812) (lf 6125039690877872898070) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 111830139851395718072385586)) (node (node (lf 88521223397525) (lf 15033524320) (lf 88521223397525) (lf 88521223397525)) (node (lf 135252212498582) (lf 891795197846405142) (lf 135252212498582) (lf 135252212498582)) (node (lf 15101305045) (lf 7453232291282698944544) (lf 15101305045) (lf 15101305045)) (lf 3293449))) (node (node (node (lf 2483134469) (lf 3490125) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199971) (lf 7084360464600666636328) (lf 30239724199971) (lf 30239724199971)) (node (lf 55531042021381) (lf 7453250292487068925960) (lf 55531042021381) (lf 55531042021381)) (lf 135805726941383)) (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 102816082665643) (lf 8265006135112823734324) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 6272640659568023879692) (lf 5302214727) (lf 5302214727)) (lf 140203907735787)) (node (node (lf 7822230220957683957892) (lf 819754097556504628) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030833321) (lf 123158993305676) (lf 132503030833321) (lf 132503030833321)) (node (lf 48934106488855) (lf 7674593214670058078230) (lf 48934106488855) (lf 48934106488855)) (lf 7986798647)) (node (node (lf 4228112411) (lf 1053954470104891403) (lf 4228112411) (lf 4228112411)) (node (lf 34638576115755) (lf 5460866824533992112136) (lf 34638576115755) (lf 34638576115755)) (node (lf 17114603743) (lf 8560054952304818077732) (lf 17114603743) (lf 17114603743)) (lf 3440925))) (node (node (node (lf 319495) (lf 3375457) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 7896071247040891846696) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504854511622) (lf 8781623031379431981064) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1621357445551800360)) (node (node (lf 2214731789) (lf 10470088732) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 963869283015376948) (lf 26941055082509) (lf 26941055082509)) (node (lf 8781650092566125297862) (lf 7674755338759085572108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 9372026984762097385646)) (node (node (lf 2214780937) (lf 1144014369970962486) (lf 2214780937) (lf 2214780937)) (node (lf 12282405043) (lf 139652339056726) (lf 12282405043) (lf 12282405043)) (node (lf 122609976533143) (lf 7453367393773962166294) (lf 122609976533143) (lf 122609976533143)) (lf 16510681304)) (node (node (lf 53330676293661) (lf 1080992560946429963) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362575925) (lf 6272559592575707807752) (lf 4362575925) (lf 4362575925)) (node (lf 123710025179345) (lf 8781541985277836836906) (lf 123710025179345) (lf 123710025179345)) (lf 3309867))) (node (node (node (lf 221195) (lf 3228009) (lf 221195) (lf 221195)) (node (lf 26940786647049) (lf 8855401018067335692328) (lf 26940786647049) (lf 26940786647049)) (node (lf 13758980291) (lf 8781316788803793485836) (lf 13758980291) (lf 13758980291)) (lf 130307900137643)) (node (node (lf 11879587985) (lf 1008898681950502923) (lf 11879587985) (lf 11879587985)) (node (lf 3288719403) (lf 139650191573046) (lf 3288719403) (lf 3288719403)) (node (lf 1080987069898670224) (lf 720657308400746516) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 132507191877809)) (node (node (lf 10404224882845061103626) (lf 1008911876090232839) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 99517816152213) (lf 8634112170965712289876) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 6272631660065350516762) (lf 15101272277) (lf 15101272277)) (lf 17114775790)) (node (node (lf 2617548835) (lf 7822230220953321111580) (lf 2617548835) (lf 2617548835)) (node (lf 96114251522628260181950494) (lf 8781325793804024987656) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 8781650096957661364312) (lf 15772475619) (lf 15772475619)) (lf 3506485))))))
set_option maxRecDepth 524288 in
private def p29037 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x566032815880ef018c03b40a3810a028a050c0850141029e04280a682ab01940aa415380ca054a0c5c087031511be034846e88e301a4238446b80d211aa3acc7450eb1390e2168e429e9303f47144f47809638ea701c0671c051f663ec82ba9e8b072c754c0651d513d0e30280349e831a543b747e7914a1f9a79fc0650396054279ec69d05e93cee18180eb08120c923f7c38b0fa11f6e3f787da9b5705846d54f39809238ea79bc69d09513cd6011803108d93cce2f584fe9e6307342f081f288e701a42394ef38b9a3a7e28985929027217440947d1861a017c0df8ef30fa23a7a41bc30d037e0f0c74f83ff0fa31f44457880e8fab205c41b47b991661ee23c6c0150f1a1f52715c0491c553cbe14b80ff00ce01da796c1cb01b13cae10282349db33b6415e4f298096386a787c05f1e1d01ce33180728f5b012470d40bb8f5a02ea793c103099a0362792c1031e47133c06c4f21854601ca78fc7070cd101e602582a300f13c7637484ea9e37208c3cc4f1980b6020c3c88f009dc7019c7714f1788420f02759ceb301753c561838e9e9e272094418c8b510613c46044831301b13c3e1c5824c9e1b09dc3d3c05b01761e9c459879900d6001411d45b981fe07ca2bcc7730b71112e2bc844a9e17019c18a80d89e0f06fc03f8f069e1310041fe4f0782160e4475a4f058d462de2781c5cf0b6d3c0625b805b0842116a77fc05b08b51eae3d580ba9dfb210c2754ea39d4602ea3d5c7ab0f3a01aa3d8c7b101753bee3b983fe878319b423d43bd87820ef44544e238ba6388a3c5c05b0f153be63d380ba9def1fb4206832c847708ec1234ef58e0e0d52779c3c307ed3bc6204832c9ddf174c2774eb39d66092a776c77307f9204644b88108f531c1c1a84789802a02ec3d487888fbf21743ef4eeb8aaa1942774c06503a615440a94821915e2082416c8171059388e05d84ef1c461e9a773c0c106990ae61e182b89177019c45d4ee581020ae2771c63708e13b1604280f505da3b123c7c78f1095289e0908125144d3a560ea84148f1b21743c64e55862a097245dc3151d291ebe3d780ba90b3216443488ce909f22ec42747d98fb2395419247798e7216bc3bc4ee1808a03c471c4e9786b60fd41e3480781e63a5a3cbc797100d3b7e02480749dbb134406c4edb808e01d276cc0bb0f521f6a76bc8b30fb139760248e5c9dab080c311824c9da722bc3e8479d915e1e7275ac05d01763ad40a54ed1918e201a767c1010bd607e2766c7db0fde0ca23d1c8b50f45384e74d832891531c7c3b58e1311513b2e3bc88c58ed6384c4624ec99c0e21aa752c71f1d4a21aa763ce470c1d22f645e876a9d8b013c0504ebd8102017c1018ebd05761f3c761c8b50fb53ace75987d09d6307b420c47cd80be3af23c8c82d0f1f02ec3c887b08f0f1f343ea87870f1e1e644158eb0904f1eac05d478b81761e9c3d587870f161e644138eb19d6201aa760c8af104d3afe3ea885d10553af610182469d7710842a284609d73011c71d4e29809238a2195c32b01751fbe45a87ee9d6f022c26580d88f6722bc3d94eb58f663ace45787aa86571ebc19587f58f1e1fd2758c00708b53a5e04281a51d2d1ef644b87bc9d4f3a9c3e64eaf881a0c92756c8b30f9901be031806e8f7722d43dd4eab81e61062411c8b310451ea645a87a89d473a8c3d74ea9821a05423dac7b5112e1f4a753c8b30f313a9646388a89d470914750c78f0fa9221e45d888684771f5405d878f0f5d08ce119801d04753a7e10182449d3b0c9474dc0bb0fda22cc3d34e99853e106274bc04d01413a56102825c80eb018c03a4e93919a228e37787958f2a228a361c6c30efd3a462d285309d1f15ec3ae4e8d841e08443964e638b52398a745c1db0bb11fe645d87f88f2f1e5c45bc8b70ed53a2645c85d69d0f0d7c1c14e858e921d72741c1e51d03176445cc8610f271e4c45c876a9cfb142c2bd8e7c9cff1cec3bc4e7d826614ca73dc361070539e642788bb10c139de2cd876e915722ac38f4e7589e61c22428c8b110a139ce3a1877e9ce31984737c7450eb51d6633087589cdb213442bc8c710ad39ae1e783d106da0b22734c6090e591fee45887fa9ccf0d2c19c80d88c1300bc01886089ccb085418d82c89cc707ac04c81ac9cc30c6416445018d2a166c24184a889ef13dc06285009cbf006c018844a8413082410383d2823b157c2ac811c9cbb018c15080749cb7168420981f49cb30ca472bc7cd1cab22cc3f6480d91662032729c0c501aa07ca728c8291c9f225c3da4e4d86c20e02725c0cb01a200d2724c72f0c26391e3b5886f116222f2722c20904161cb2721c06909a611aa038c063020201c2720c5a1095d38fe3a2875e9c7b12dc2764e3b81f238e6031807083f7043409c41f583f603040fa4e378d3a1dba71ac7430eb938ce2f18e31899e13fa717c6691c5b1d143ae4e2b80c603ec14e80729c53018c15080729c4f03fc1a94e259046388e45988428ad70c5c36f45678ad61c8c2b345dd839a07cc2ee876e9c43133470fc069084a11b270ec063099a11b270dc06301fa01c270cc4cd08d5385e34e8e158b521dba709c8c7116d384610682c690db22ec4364e0f85c238363b587e7114a22fa705c69d1c1316843b74e07918e2312702c50f0a2200d2701c20d06320992700c32305c1) (q (ReplayFast.packedGroup 6 0x40d629890338e461d72818c86f1111402e02a844c88a7402c24d44498892007c229502f8f0a1e54379502d90aa22b2815c7470eb940a641e8498a04f16642868532a04b0d841e95023909e21b4306871b0a3d408628685349fe701f40408ff2a03f0d841c2501d830a06ba80dc7550ad940663aa839aa02f1e144458676a02b0d7c1c247e3910a1f8a809c6a50ce940460f68414a01f166c241858ca01b1674804500b910a20e2804c1850b1d401e4288520a00b0d1c20c50038f8a1daa800c81f10893ffe1168ef49ffb04c429a4ffb910a22da7fcc50d0b193fde2cb876e9feb04cc1c24ff386460b8a404c7e710113fc63f582e49fdf1d0c3be4fed8e861e027f5c6790edd3fa61a184169fcf0d841e64fe586b20f227f1c20705913f6e041807d1fb53f8604180811fa93f7e09983869fbb0cec2094fdb89ca12627ecc31f03aa105a7ebc07f00fa0f8c0ef81989fab17ec33b4fd38d2e1dba3e0c07f010601f40cb8499107a1f027e8c05f10563b0475088270016091a7e7c083098621a27e6c08501e603627e5c59b0b25363e314887d0e3d0ffe1e183fe9a3334640de8fca9a333f3468c81c51b1d3f360e181bf038e346a0fbc10103ed3f2e0e081bf1ab11e8e3d1882499a703a406e80e719a53f262108fc788b63c6e78d806a9e4707340808f229ca301742a288b51ca2052a7e2c30308120fda7e1c03d01ce0a340354fc18bfe1a227dfc5a303613ef6672862319b93eee08a8f3e9f731714289858c9f6f073c08a818a9f6b1a742584fb38dca186435a4fb18e9a1dfa3d4c29f0f513ebe1a683530dfa0aaa7d6c11b06c2062a03cc0fb00f13eae28985970b7616327d4c10f0392067c0c54fa7846608d41b183829d9b0b4c1008ecc9d4701fc02f830d037e3a8a790c30704060f0c1c88f209f4b1c0c1554f438a7216da31fc6071e8518e631c863f0e593e8e2d3876e9f4310c4217872c9f3f20b422c4ed981020c241e18ed89f3b03ec73f4f9b8b4212a2753cea7048d3e66266846c9f2f04f42d381ac9e433c8415e4f9589b611b277ac35f0701364e0818ef49b23364c3118d909f2713642394f918f42212c2774f8f83a605427c6c6950d1d3e2e00c806e9f131afc3464f87862e1bf41a84f8584ce01ba7c1c38b1e293cb60328f2c8e0b1c143b74f8185de1dba7bfc5e303f107de2f181f69efb1c1c27f4f7b8b4a1dba7bcc139028204441c04f778bfe1a3a7bac0fb1c713dce20e84589ee314e40a94f6f8d321dba7b6c10d02b13dae30a846c9ed3054c018846a9ecf10a42274f65803638e21e2c79707893d8e123801308b53d86212846a9ebf0e241254f5b89b23d6a7aec6930d1d3d6e2af8470900b20143e94f598dc619a27abc55f08d53d56380876e9ea700cc2264f4f90d21ec43cc882d1e9d3d4672282349e9f01ac00384589cb30c0430d86e71cb2091a7a6c54502953bf64348efc9e4f10942394f21873e1f7278cc41d08b53c5e26d80d89d9b0bfc76682ba9e0f210c2744eff805e045c1c182388fb3020416982010fb13be6024806e9de31e740354429885610a43964eef918a1dd276acea10f3e01aa765c83f11593afe0248e38873f3b4c78a4397872e1c941cf4ebd84963aee75f845a8fb30bfc3ec423b80be08ea759c05f1d653a5e3b18eca9cff011c71c4e5b897e3c623c3c0610f0d20de02f88368573020415c4e0189763bba463c3031de10f0604183c09187020c78b4579899215e2460c30d1e0d22fe0308ed4916b130475d48b38b52396a039c06300e522c60348f20915f01a479348ab89723bfa452c3071d79226e3b38e9691331d8c73f406b80b601aa33ac7650ce919de3b286768ce71d9433946718eca19c2308c72f0c21091602f8244812701f404942bb81020aea0bec07f02f905fe03f817e88bb018422e445b80c2116a23cc08308f11166030845888c30184230445f80c2117a124c05f0491093602f824c848f017c123424b80be092a0a5c05d029511de0418476812301f4048437d8e660df2291c7310a45149e39885268a4b1cc429245218e62148215ec081057911ee041847a8eeb1d8c3ba43c58ece0f121e4c76707910f1e3b383c68a3f1cc428f47778ec61dda44bc3e11c01184e39786128c1b1cbc306460f8e5e183a448c8b1115521ee458887a90df22c4437487f915e21fa401c8af10051f2645787c890d322cc77c401591660052417c8b31121206e459882e9017206c4054801903620023f5c81b0fd51f1640d87c490cf21a4433485590d2215241fc869107d1f0e43487c291172294445487d914a21f241ec8a5107921c64528870910b231c4424877918e21da40bc8171135220e40b88829097205c425485d90ba2262440c85d11011f2e42e87ca90b7225c42d4805912e201240fc8b5103d1f1e45a87c68ed7230c3b548ad91821daa3c2c8bf0ed51c7e456871e802b1e1400a4f4b878606fc18483f69e2b017c78a4ee3899a3b8a72ac0671ca91de63b187789cfb169c73e4e8f8e8e3a3a732c0891cc939860448e609c3301a470c4e33820238ca054c0850151029604280a484bb019c12e448d81161232132c06704c90986033826084bf019c12f426380ce098a167c089059d0b1e04482c68593022416442cb81120b2a708c0891c210b3604482cc88db01a4236415180ca05420abc06502ad) (ReplayFast.packedGroup 6 0xcec494c22d05e52496753806a91c71d8c3b2897319fe25ba470c5e309f123761c68db691af1d1c4a4474192ca42b446e87412166433c47188e11252235c3ae89cd126224d246bc8d7011602140148019010e15fc09c89250a0a048c0a48d7919ce16ac2f38590926319ac85680cb01921d143a189310dc224ec35683f51aba0e3c6e848e1a166256c47048e781160214016801911cd256e47190b31376256c15a899f139a1d742bf85971381273606580c90116022439087450e8642fa4e0c029003204e4856808b010e16442f08c80933f433c045808713a6252c2cb85910b26267c4e6495b91c642b4044895a93770fd44a58597219e022c0438cfd0b22164c4ea89d1133f16ac2818d789333048c736495b9b8e0e3c6a446c38e961b0a1e2c73106b60fd41e249559ba60e3c6b0490d8b3624323a0c74121ae26623a0c741218625524acc959191e12446454959892612546b049558a7223744aa87430eba252c2c049558a72238c85680cb018e17344aa48e3819200ac13288e31cdd2556044808712aa25641e181491a9525666ac838f1b9d255668d838f1b0924fe37d84fe925f324c1c78cc291c70324015825d0cca09923a0c08b010e252c3a085930e56238c48e492189ca3a22471c99507b61d9c471899e921b032c05e808b010a00b400c844f095612c438084fe91cf113c25547418e82267a454c35108311d062cd853912921d742b7894b11ba1d9c3a088d7124a24841ee87310a0a22b442a892f0a3d1d063b6853912921d742b7894b0e820d6c3b390ad018e02f4045808501120f6c454893f0e4e1cac34788e311ce273404782b517163482471c731205a2432454c59b07b61db44a58767011602244dd87310a0a22b445488550bee412434788e2927f0f6c4a58767132a1d742b7802900561cc428288a9115a17dc42a872d2092147c1b8811f127d252606580c70116021c39187430b9a165249fc8ad10ce1e143f3808b010e0e0c1c3872b043216542d58e810bae075424b8419063e0b9a471c76707b61cc42cd88ad10ce238c4e08127056a252485e8ba2921b412408f8383128e049c47048dd8ece022c043890d07b643344ad894b12aa1cc4456885521ae256486990490b56047c2c885950b3a1cac46e8383024e24fa86bc0c7017a3a7c2ce90d583e61052869c76707b61cc44568855010a021c2b885051d020754290811f0352076c46e50d18b021d72867c57d2055433606580c70116021c2cb8fab19fa16442c987230eba426c20a4cf78b4233da865c22106f932a60458085005a006434a8ca899ff1a4c67f50c9887a1832863c8550a3d43162d484aea18716ac2ce90c18116021c2c850bf8d1e1a4434986de9a430f6c3b3879706b606341ed82b5078a0f241c68c87032207cc690492f887a24ba85ec08b010e047c0c783830bb21cac2d58594a16f165c67e4cf78d3242da654c44f0961320667b8ca9078632023fec8710ff90bde042808906860bda859c085010e42ca85dc85d0f5d42e667d819118cd32060428087190232a285bc08b010a13c425750b58bf6183a67ec08b010e16fc2c84cf7811233dc85a8191032633f285accf7010a0224635818f194d42ce2d181ed03593e5e32c860e9297022c043859919e9236646c81230242252a46cc8d9024a239a673cce718c206446744e6d8a0a15cc2904d798e8205242b981230a8e39b42904d17810a00a400c80871f2e06a267ac50d0b25320667a839119ce345c0ca8c808c5718ac3964cf5810a021c6bc8cf5032a325a858c7850f2a1bb25d1c7670112021c1e48ba30f2d0bde34d82f69147228c3c250a98f0a21c43064d7b843a412a67bc0850112021c64c8d7b032a33da7e4c88b0ce53e2625f8fc89afb23143bb43c58ece0f6c1e24cff811602247c44ca9810a021c64dcc9b215233fc0c98ca89937326c6be50af89fe12ba74fc08b010e3a7a856c029018e0542803d007117942ae816851e99f321b43c987150c1d326e67c8195193542a60c7819118dd429e18c820d04bd42961488f2aa1470c54102829104bd428602880a4878b0ad41e2421384260854396509f81020bfc3d7509d840a0a5412f509b8bc2173284cc05f03fe005284bc4c30842188c23050958c46117a849c48d0b3640fa848c083098221a2847c30d038e209a846c26d03fe088a2dbc5d10b6d422e39b8776a11303fc0e680d8a10f136c23850858e0e133427d508386260ba410382c6a10300c48348e05027141fe2899008a0fb17ec308507b89261244638416798f2059c6305079820203cc63b507789723c6c22f50758cda3b323f0c8170fc141ce3218264a0e3030c0fc506f8cda1ada836c6950d150426084810b18c52fde5ff866d17ed41ae02b8034a0d318043a9872ca0cf0bfc19287db1dc9419617f820105a60aea831c4c70c32116a830c0d7018a417e12f801d00dd4176374832ca0b7073c08a8158a0b3153482bc4d908e140de269903685e30bc482ac0f501490d5e2f0858e869f0d5c061834ea0a710540d3876ea0a30d9c1e6504f9c0e1dd2826c38d1a81412e2fc860ea09314142b88520a08f17e4354860f0c5221dc43550458e4a0e0a821c59f0edd41062cf8530a07f144c2c74141821e062a09dc141003604ea81ec57b204d40ee2bf9026a0731a4c3b744fd81ee13f281bc42d08d9))) (q (q (ReplayFast.packedGroup 6 0x23e236cc20504c91b5e36b80d70db130b6390872705323a3418a825e844f07fc12282270f8e1f3a615c05101412f965f2816519dd30060258e3897bb03ec86e4bdb80ee01d40628bd9803e11aa5eac623209123de2d28534894307fc47b4027804e005c250844c917322e42ed45e58bca1dba5cfcee50fbe427a4d5c07d010633023c7c30f060e377a276c78f09d9189e354862693171cac392856c92bb080c11d47cd860e1f3247cc69b0edd23de13490d691231d0c3af47a398ae12545ea4789830a4332327c64f0e42192a39fc1b718c11c06241868889c71a7404f84b286bb009c00b8699089906461ae8bdb177e06445ec435d86ba2f140c98c0086bb06540c78bc2848708843094241802600147e341478e861d6a02cc5f90c1900560338065072e0052020c1d51d010056020895d002a15ec47b870112a2265c0a4824112a2266c06880cf019a02fc032827702de05cc6b383a700b2199c4a189a7136213944c585a50ede1a5436d89ab0d4634bc0a38cf08483033405f806700ca05bc0b983a719d6347c4a18147826607ca020c015019a02fc033806500c601045f5815d02c22f7460381f302663722020c95d002a15ec4a88041132d051634c8f7a80830524032806307162fc200ac041002a2544032806307160e3c5f840598cca23e200ac95d0b021c0407488f7008225742b7853911a2266c4a889911342359c13386650cce269c4d8873f048609042fc84e30f461cc4034806500b200f421d806b028a1e644118869002a11640eb835d0a0e2e7c44885d8828b051c0a287888f47009c00b844f02ca01944a8838b1aa10106380806700ca350c29c80410f4605946b98d3a8f47254401e80e900d2019c0328165075a34f403584b9083a1e6441184588083019c031806900ca008c00b8c2d17d612e40ae816117ba301c09c81a5031a2f240718d7318561074020849708b21e8c0484d73804e005c2274d6792a20eb447c4d438b02257247bd0e100d2019c03289511aea1d6c3a288f7134e350c6b3861f1ae537264a883a7128535d60a489971adf1d1c3ad4be7824a149a4aec95d00ce01945f38d6f1bb20e3c74289509ad7141428f495d92ba23e45f3875d00ca01a42b380d1019e1d143a187610cce1b7c4cb8d751362269c35489b498bb1d24873495d80d2019c0328be70ace25746ea8d6b1a85257603280690ace09dc4ae8996986b30d43a38c5c98ab1d1c62a4c3598ba315461a4c5d932e15d44cd4c5580d201942858568986b26442bb899a91ef0344066874711ed2576034806500c631745fe853f18a91c06380806900ce01940318be70ace257462e8bfd186a31541c7853f1d0a255a4aec70112ba1d726bac06900ca37fc6fd853f1ae935ae29f899692bb1c045f380d1017e1d143a487430ec235ac47c866709fe37e4871895c9ad7034405f806704ee0a246eb8f7d1b912f9e06880cd0eba40ac47bc7430b9922ce0b48be68e0323dc38088b29ac705845eb4ce997ce05745ed4c1182e605bc0b28ce8829709343da814a8e03034406685cd0a9e358c06880bf0eb61c046084d6381a203342e6857b0a9e02fc011801703e616743b78d6b0eb643a46fe813d21ce439406880cf00ce01940b28d3f04ee23e44a886650cce1b7c6b150e980ca018c0b7815d17f137f6032806317c605946764c598a561dba459c8b301a202fc62c84f91ef635ae06880bf09fe1a6427c4c5980ca018c62c48b380c601942c087470eb635ac62c80bf01a213fc27c870711663d526b5c5810e8e1d6c6b580d1017e304427f866711f209dc032806317fa058460a4d6b80ce01940318c3502ca350a62ccd6b02ca31626fcc61501a2033c05f806900ce13fc36f8dd71bf2188c6fe50e380ce019487150e18e921d6a694c59d0edd24fe09c8386927b438447a48f78e861d6c694893f1ce523d647b83a7075a23d247bc8f7076624f2873c06700ca0d7c1ce50e580ce019403190e49a53438469450e597f230c46e5c38f12a134a66e58950912322444314c1180ca018c6948bf902c23042694c17302ca34a26b6c3b112851c0627f84f90e0239da6b1c06900ca018c1c78bf91ac635b413b862311f219944d34dcb80ce43941c6838f1b95439603380651a7e0e2c6aa50e39bae0e3c6b5493f81a202fc49f50e180ce01941cb50df9056220432e50dd854601da86dc6850d0e191a7e2c1b91f89436620282710659435e180823aa1a71e1c12350cd86ce0f3a861c55502a542f62ce81b0a17707fc824c30f048d3dde2748ef19de2211a77dce4b08d9374e2ff86909ba318dc84e4dcf81aa03140fc4dc7863208341758e610d260d426dbc74f0efd3616746825c9af31014145832c9ac30c4477d410b837a042c0a54d5980ba07143d74d4b8a2a348621a872c9a37044400e8363026d33fe183824c99fb070c0a54ce78b3611f47dc4cc3a1761ad2649c4d70d0210d42464c8f8f0a222c3384a23991e04840928a22991f28040918ad6991701940a9802901b13206033825f005603625d1c74b0ef92e2e3aa872c93ab17ec30649d38b4617c24e8c74f0f012706289858d206e15b228ec71b0a3a18424ddc76d035a06ac02680a4933f120c25849738bf621ac442867092cb1a8c2fe867092b701440544949811602247bb493b88260c7c377493590de2282498c0850112) (ReplayFast.packedGroup 6 0x20c03e8fdb093612644ce84e1079207b449b85f487931db44a287e5032e066c03e808309363f6c4ce849909c20b9434b848f027624dc2fa81ef014e234c511843d02422392172c08300fa1f9424d84391fb623a44ce419b857e1ccc1e482e512ca1a5c0cd876b0fd63fcc48d419b857e1f941e482e50e96259434b8809133a1db403f808300fa1d8c27e8589107e126c21c88d50fd21f0c2df88f113ba066c21e811f0a6a273a46ac7630b7e223241fc841107a1fac2df88ea90133f6c42087c50fd63f5c7f988d48e971d2c34b89648e970b9415f83c90fca1ccc3a589331fe61fa43f5883f0ed63f6c3b1899d0b7e27823a5c2e5057e0f243f28733010601f43a58ff310a220243c2883d1fb6126c4ce8439087a248c474c57f1af520263b384fd030a0b8a3a5c2bf07921f9439987e90fd61f9c41f876b11d23f6c3b1899d09fa1b462df818512e113f603f808301022e9c33f8ba485cb0afc1e487e50e66261434b82e50fd21f9c41f8fdb133a16fc4c487630f090f261ef883b0d2e26120cbc945032e13f448183c907be0f644b043c989fa240c15f807f01021b444c289610d2e0d64172880907911b4615f867512ca1a5c3684675908220f43f586748da31f943b6808300fa3f6c24d8499133a13842f6857f0da2259c49188e90fce3fca27ec7e50eda020c03e84fd12d2126c24c84e10e9525a64b28697057e222439980830102210441e87eb0f0a23ac3a1877d0cf219ec5da42e580fa020448a82e5130513f64b28697057e222437187e5091e26742728fdb108220f43f588eb09fa3fba4b2c2bf1359240e15f876d030a163c2c8872b07a619fc4d6483b87be0f9448a46d1887a268a27ec67b010601f404086790da2378427e8cc6833308844c14197928a0afc3f28197133a3f6c41d8841107a21bc3e287eb033219d43b681850b1e23b639583ce91d71ccc3c28763111919d647486750d2e25b2474c7330ece0f643c246758cea236e1ec83e5121d19d639987850ece0b8a0ccc2bf0e6622243c287630e2a1d9c33a819905c622343c187810cf61c941e6488d80fa020449c82e513b90b8e03e808112d60b94487419980fe01f404088ed126606647ec82e28ceb0afc444807f00fa1a5c33a88ed1f2e066448181d50676105a444c3e707ca23b434b88d48f831ccc041807d014e2e443c2851b87ce0f9446a4197928a0afc3f2876d00fe020c03e888d0bda17bc27081d5020207b424c88410f8a146c444819711da0f9c0cc4197810601f43f284e1093221043f587c500fe020434b9027023e065c47588d507ca0b9611082e48a37123c4a2851b02761f0434b80a7024a234e041807d010231ac33f8c748f8323b451387c0911b0afc2bf88890a3e268a428c6751259147e2b787e50e66020c03e843d093620ec41e886f10a2149c28f87170a3a0dec3c248898fca1db403f808300fa02044e58697124627241f2822105ca1fa43e1883f093213842f881d503da066447246758d2e276215fc7e50eda020c03e896507ce0f7c15f8889111a20fc7ed849b093210e4270867512d210f446989c7131a40d233ac7e5057e25941ef8889111a20fc7ed888b119a16ac33a89890d4a1dd44c087390b7625f2444c08301023f8480989dc8ceb1f944b283e7057e020c03e888d111620fc4668fdb0936126427086750d4a26da33ac99d0b561db44db87750e76263474285f503da236a15fc96507b20f7c1f3866b0dc61f94247808300fa020434f86750cee2224446886f107e3f6c24d849909c20afc474896991d6260c4eb88ff83da274a474c76d087a234c4748969138e06146ba48d38eda1d2e49b85ec857f0f641ef83e7138a3e5c15f85bf11d225a40c2877f0e4a0f3a15fc07b09ba16fc469898111d225a447f85cb030a0cec1e8841703d60afc06c4675810602042fe85fb13521d2c3bf87810d4219d4446883f13bd25963f28733010602044de8fe10cea404c4b286a1135227745d187650f0a20f44efcfdb138b16fc4eb49bd8eca264e3998ffa931b267449bc57f134610f44c9491fa0521e123f2c7e50e6626f434e86990d2a24b44ed89d907ca1d947fd8083010219d480989650d4227744d4874b0efd1f9603e80810fca263448f86990d2a277c49b89bf9fc208841f28ff1111d247e4c6807d0102271448f869304420f944df87e385ca1f8c7f0498d8d361a744e247e58fca246c34e898c8fcb1ccc03e808104420f9417287eb21e2020403e822107ca0b943f2886f21de183a87ac367073143ce0928e6c9f2f087c7cb50f18e2a1daa877c6530caa39bc4d450ed8cca39ba6bdc50d2081195e32b8d7aa1d70c5413150e9805e006c11b50e7840a0982872c869001a1162871c7290c99434e395839ca0fb0d841e748bb852222ea824c41d08b93df607b80a69e770b4c79d4f7b89ae0c6c34286da9e0b09048694e6183fe09ac1224cff840633fa6ffc74d0a26171c2b24dfd887a41f25ebc59f0a6505c60b88bd69bf737e47828b749bf31aa43528b709bbf10f45344935926a1bba6ecc1ff061a09126ebc29f05d2375610382349aeb14342c74d7383a205026b3c72d0852354630180349a8718cc7ca4d3d841a398269dc30d07163aca68fc0f900ed33c6021860b088533be34a860509021a22675c34d0d360d52660c0ff03e207e41a683550b46)) (q (ReplayFast.packedGroup 6 0xde4635819f194e17c42e9892b0442275a229c095010201f43b689450fca123c1728197057e01cc07a81a1891a00cc00f81a08793147c4b540f580fe01f469e80f501ae135c26982c9059608540c2858f192e328464e87230ce903d62468033086640241664073928a065c15f851b128a26b43b287e50e66020c03e807301ea138448f40f5928a02540cb82e5057e03dc03e808119961f942478cc90792007c24680f5179601240238caf06f231aa1e4c09500fa02046648945032e0b9415f80f700fe326466587e5091e0f2426b80f51796105c657837918d6043c09b441784660a8414e870a81eb02ac00080f500d50f2603e8081128a123401981a1847232bc0b5c9a30442246a07bc07d0102099c10d8233195d03d605580b700fa02043d0884b09de38042e78e53194d01ce4a28197057e26b43f2848f0eda020c03e80811a7a03d403984e10dee3d542658499091a20e421680f681eb007400f82c901ae1232039c945032e0afc69e89ad0fca123c0b580f501ae0c6c246842d00e503d669e87e5091e0b24019848d09ae134c039c0730eca020c04087030c9e03d2039c76501060204385807301eb26a44c980f482d705ac4a28197057e34f404a89ad0fca123c05580b7016a01f4164823901ae0c6c189848d0e1610b40d082a9196a32f45e38cad1962188c1398f048553086c41f41a18eca1ccc04180810fd105ae4a2819705ca0afc69e80950fca123c03e8033040e123426b816b197a32e43c18cb30ee626da0b5c945043620fc7d282a481ef193c44289a901eb17f433b40978c463c1204ac945032e0b943f2848f012e0afc34f816b01ee1db407985f101e203d406189ad057e1f94247808300fa02040d080950552378c6f08da10ba624ac4df89d68553030c4d68d3d059200cc10383c90da10686055800101060204054801d009e0b246f18db9187e37846d0821b1de238020b5c9ad057e1f94247869f0fca123c053876d02d60b8c46d416b891e02940268045014e01fc04180810552363461f8d0d034205ac6d042a9891e0294026804f008a00740538d3d05920b3418d831308a6086c41f84171eaa0aa220bc48f014e0294022804f009a114c850870b082e14d4395864b079d114e03f80831b02308468381a102d6366220bc08300fa020410d883f0cc626a42fe874b08a619da171c1850b21025e4a2819705ca26b43f2848f0eda105c06280f7091a00cc00f84270866163c04b82f10152068c29a89450fca123c054880911b608e417140978e661a6c04b88ef07ce13f220bc7e5091e1db415f90a1014e029400e801f009e105c24680d709960b2440488db05c520263b687e3830a163c39583d285c71f943b6807f01020b8c3a58d7f1b7a36ec0d085f11b2e174c4eb843d138d1d2e4d182210e95086e10f821b12590b8e03f808300fa020424d8d89107221040c28ed10fd60b8c28fc07f01023f9220bc04d20410bc606180c5059200cc24642e5935a25140cb83c90e6601f4040876505e2105c28f82190ed63fc4172451f8102020c6dc807d198e1ccc3f284fd091e1f8c054804d0a3d1f8e041808100fe363403e8cc70346147e1bc8d0c882f0bc44a281970a3e1ccc1e484fd010601f469e841701860b2400e8033040e1b441a4870301ea338c4d58cb704de20fa368c0c5010601f436889ab196e33441348199107e03e415486630dea26a42368fbc8da303143f2848f00fe020c07880a90c96360c6c08809107e0aa433186f5135211b46c8464b83461b4220bc9450e661f940cb83c909fa34f4178851f091e002c05a808300fa1f8c4d5864b19a2105c119820704ce222411c82c919c6012402b831b17a6336c6728fc30c363a9a325c07f00fa020c64f81d11a7a26ac38186f90626338c67282c90c36009410a89a91e221364325441780fa020c65b807f193e07444d5807b19a209a441f88890552018c20b870b099e23840cc441789ba0c6c06c4199810601f466b8cd11956105c20481991229222603e80830102198c37a89a919ca17f43568fbd0cee415c2ae888f0efe1fac44647e39a7a1f94247807f0106029c052801d008a013c02682c906261b446c18d811012214441f46d1810601f404081a10da22024428890111e620fc3f148518eca1ccc041808105521fa633187e9135120fe480822111e520264048c2104e63702404c26904da3112368cd091b3e05ac61742f1928a065c39987e5079213f43b2848f0156003400080b700fe020c03e808109aa1234019801f086a10b42c582390da232646bf8d8b014a0bc40788d87180609fc03587991046116c3f4c5fd202d1b4603f807d1a7a0b3416480c3063602941e78ca1193a325c39286758c4619444d4451f8e661f941e484fd091e1a7a27ec7650d36276c7fd8fe087930f94172c91b057f1a6c4d94197928a065c4b2419b89ca175a0cbc945032e0b941e484fd0ece1d8c34b819b0fca123c041807d0b160afc5c880a701e603d420b42bf857e1f940c286d10cea3f6c4ce42e58d2e066c2d582bf0eda0f641f28889121e0b9441e8865030a147c491850d0b261f0e33f83d08a3f0afc42887e5091e147c3e1899d09ca175c2b8902b124d1f0e3b681ed0bea06b407b89ba85cb0afc42886970fca020c03e849b05ca1d2e21e8922879325143998ecb128a065c0cd87e50eda) (ReplayFast.packedGroup 6 0x2d626c1c0c50b9936060c2907c8baf35842eb49cf8e6215dc4e74d7f85623f9a0adc15b0bb135ee28a872c9af30c8c4514d6b827a337a6b3c5af1219358643388a69a4306144764d0d89ca2caa684c4e516a9341e2d58fec99cb0c8c3774ce389aa1232670c4e10b56175a66fc1ab035e03cc0524ca7818e329a66ec4d50b99336e042808b017a032c8574cd786da0f32668c087079d333e0a983969997139456245fd8bfa1a8c3394cc995120f8455e4cc786c204cc1c14cc58aea2b2265fc1610a8d32f61e783d101120db265cc08701120f421b6c36d06de00d265bc087010a06ba65ac1f9035932c61e883cf01121c946584cb3835606bc07981f8996339ac1e8831b0efd02ae1e680ab0e5932be213848c995b13945bb4cab8a1615ec2984ca989b611aa653c0d31cd526f61b389bc9943199471f4c9f806a0db46b34c9d83b625f264bc5af1d151fee45b87370d5216bc82747c582a215b23dfc7bf0f8a1fec3b5871906f9323e3fd871d8e3a0df262ac19f082926f64de83cc939f0f844e74c45834614d24fbc3e707ca27da61fc729079930be2cc850d0a62409c213900a985b10e408f8534984316643b74c038ea6359a5dac5990a1a015c0298534974f0d9c3a4872c974b431c4394b918ca6051a5b9c221043e28c2572c43d168926ae12b89aa956b04942904a2787ca08844b64a158e8e1cb2497c08f125d27862a28c7a93bf22044154993932621ca4eec36720a21d2469e839893b716bc3ba49d98e920e624ebc1870b1e1c8c3c049d3868e104a4e7c1e51171272e3a9839c9393034c0f849c78e6242aa4e2c731115a215487949bf8e9226b24decd3d21e926ee3338146936f1c943ad47e38b3a1f8a4d9c4331a4126b6333875a84471f2411149ab8ea643d24d1c7230b1d267e2fb872c93272154293498d8a3206242c747ff89961232292c7ff100221543b587170a49262633088f2930b40b429349838a0a401a4c0c43d1ad525f62d78e8092e310b4269848c92db1d942fd8ec692d71d942fd8c8e92d31d143284967899617b24b2c3dd13f924e649c8ab707ae2af24b0c5a5088e3ff249cc3df07b22c0a49bc515006924ce442889c925b1494495c85510e5249e3508db69247135c36e491fa006067248ac5f90caa42a2487c887113e1bb2486c7370d521dd2481c5fb1f2d2406081835491e71d1432348f187ce0f7c50a46ad8d4a1ab45b948ef8eb61d843a3858091d71a943568ae491cf077c74048e581de3bf2471cf110825238606981f891b737e45bb48d588d61942469c56f0eb9231e2b88b5c9187281c1f18ac2917f1aa484548b583920362458c1df1171223e818860e907f20fc55a83dd13f522361a184129113083418c82ce90a30f641f383df1415210618d86dc907f0f8c1eb89f8907703a47bb4809837e3b623f4c10d1dfd1f9632a90468c4f1cdc31347c1860643623d4c94b12191e0e1818d788e9703bc82e46f980be423a2dbc4bb0b6d1bde07490768deb03ac75746d1838a39421ffc30907fd1b162638fb28ceb03f473f464b81d2396a2bcc5a111cd147e0e0817e8a37166c4cf44fd80764232271c4c721291266081908488a7073484d441782061ea215cc30905710f260768e0086f703ac4634349897e230a178c1c70af10b9618588be85c7018445a42bf8b3a0b8a154c0571bad086e2d484e283ef168465441a18caa412a0ccc31d20e5065e2ce907e82d707340fb413f81f622c207bc62f185902de2bd8c5481671d9c47140ab8d06399204ac3191c2101ee02b844c80e701cc3498197136501ce0cb89b3012a01f404180730102331c1728ce1128a1a6c69e89ab00f6035c1648207196e335c0558ce50f0602da055c08300fa1bd436284db19c626a430f8cdc80f70b9404a807301ee01f40408083198e1a6c69e89ab19c225144d687e50eda02ac00580b3027e01ec27086f71eaa1c1424c8ce519c6334441c82751da2221472c8fe105c60f941e4413f80fa02040418cc70d3634f406182c9003a081c65b82a9069206640f5883b0da103de34d807d010602046638ce1128a00cc00f82c904720c6c66b8783196e339405bc77313ba088449c40b3812a01cc03e80830d360b944a287e5091e02dc05984e1093220f43e040b780fa0254040808300e6331c34d8d3d128a0b944d6876d01860b2400e802f040e32dc2c682a90a1a0d2409f819918ea03e41bd88508167020c03e8cdf19c21db405b8cdd00f610bc2c6407b80fa020c66f80b719ba1a6c0408cc7128a01ec65b8233040e03d4164831b06261c2a03dc06900fa02040418cc70d3634f44d5807f193e02cc10d82a900f6339407a8ce30e16186c1898f1121760b2c0e787d30772323466b88110722358207ac66308d902de03e80810106331c34d8d3d13562514055800d016e02cc05a845501ea32dc119820704ce0b2411c831b00923ef45e98fd1115503d634d816a80f71a6c03f807d0106327c0408cc700f61be418d80d903920662039c945032e1f9424782bf0d3e25140cb82bf012a1f94247807d010201cc06282f1034101ce4a2819705ca0afc04a87e5091e1db4055800d0016000405b807d010201cc07a80f708a6035c26584d709a6333c66284fd195e105c5e5806b0f32208c756845b20c62f5430a8ccd213a32fa27ec07d0102332403f8c991996)))) (q (q (q (ReplayFast.packedGroup 6 0x45460e981569ac705b40ea8c111ac53266040807f19313a6e1828e9b0e95419e10082d320cd453e6368c670fb231aa790cc6f18c2318c6348f2118d5453617f832ca2970e2c698514981fa01da8a3c6971d494516106831904b941fe08a907e9ecb055c0aa80c11ec9450e269842d08e545061198f2b227f0d7c0298382a27b42ec3eb88830cb53ebe30f8faf08b544ee7e8845b22730034009823aa26f132435d47759dc20a92355c4831f9516ce35585b30ee944d6086815492cf16f44b3858ca26712dc275423980ae08e24dbc9b7070144c61b0872ca25f1804233864ca25b04cc743512b8e4e163c2c9843519c544a6354904b10da24ee44f893a900b0e2c88b8805076d233611e839890fb21f4466512789161632764c8bf1d920682892d0ed21c2380c153511b81de12ec74e490f8bf621c4445911b0c1d19c64878670a247015c8344dbd8e5e36f2890c1c903153c760778f1c8f57016c3d54f4d8c6e387a678c49119e135d625c853f1ee5257e044831901b10b2e25f842108b1085616582c7042a1a224a6c1c51e9924f607e85df1fe5210634288408efb16646ba40cf929a266c49e80d1019e00540a38e3521da199c2d5877d0b021b6c2cc850d12bd3fae073806a9337266c7f58014a23f131c0ff8eba92af23e40cb494f8cd61b6a4a6c7471336255c4a680150e8616bc4a74feb932e16bc4da495f9fd616324abc7470e86266c00a8749074e255c2d7895ea23b08640d0511b9a42086415882f4a2330c7c20948f19d0e08da3c6c1ff0f1a3762461c8f111851f9639b87e48e970c143a543ff837e0ffa857c693215d3e9604f8fa48a371a5428d4f178b3a3c5a58dc763163540d62cc9034a10300cc8404faf850a437a256c3171f5d12ae256876d0955445e1c58dd8a22b0c0c3d787f50f053aee3118ebb17a9444e3978792a2230cfc11682ae99f31cbc67c510f86820ccc06c510d8246401a72fc0551cbe04e2885c22d070144261b28382a20f040476e51058afe17b2881c3e10646103a880c76707ba1e4a87fc22d1c9943f63bf878121f7105420990f9862e422287bc1df0bb143d606980d50db932d60438085196912c6042808b09613796043808b0b2503c607880a49b4b36946f2840d1b5d43662ce90d8a1e31ca4390839aa1df190439650d99f2e164c7dc81d101b143460f5841891c3030c47050c78a2a10da6bdc7551af542ae0d881ad025242aa170c2b505c12c6e3b38765163542be35e868aa157021c01a509b9ffa1c2a65ac0bd018e32d2834c08b20d12e2e7fd8b8aa12b133c2e64f1783063c5a847c31305952e2e2898b8aa11b3bcc2c8507781ae41da842c313058d41fe0e781529dcf034c7735077818a0d32839c20705992f965f2816f02ba2fea838c1cf022a0542834c4270069417606b82c6902b205c40a504f8cda0aea823c53520631cac1c14cdd99ba164a816c4d908d940a61af8b8a91370f6c44d50178b3a14640c1901719c6164a80bc59d1f2e163c24681831c9506060c0858ea0270fbc574500d8a1a3e5a360c68f0d820b1a805c129006940261b1836500693fee1b48ffa8aaf155c801c54b0e593ff606180c50dc13fee1b580349fe7133c27c4fb3863a097a659cfb319653fc604f90c49fcb1cac1cc4da5880a101c6d24a4f8762293a5a5c57716953f8634b8d289fb716747ecc1810b253f5e0a7901a9f7b1d247de4fc98222044c3964fbd86d60e627d9c1cd03553e962d48fb49f2f16742c64f7783f206a27b7c20310113c5e28c858e9dff2d5c2b98b5e9db3127c3b746498ea21922765c56f1c6915962b48f8f0ac93abe590814915d93a9e1f28a969d4b168c3b74e8b8e4a1d72735c42508dd39961568ebf054d398e6b583809a9714546a584369cb71a7c3b745478e72151c3ba48c587e2231445f4e599d4a0682728c6550d460b62020c0410829391e3758e129c7f1d443968d518c0235426fec4450a69216602b844d006608d22a3c8590a8d35ae114822f0069329e21e89931bf925b6352865905b1223e28a906885b31cbc16c8793116e25b444f88850dde0b4c69042d9911e227c4368887216a0b646904b9f85fe2e7a59fc0ef0dd20c14709467385621a843394971887a2cfa476c57b0ebd238e2d58e9690c721bc431419791da329c6c089dd030a16740cb85130b5617142e48593079e00541b7815112e2398c47183d092e31d1c4b8848d0ad2007c2bd8d6a9c231a9432c87751d9242d2700c571130132c62d48f6e994f32c46534df995820f845464de389ca22e26c6c3b115ad223e2fd86ef05aa0b744478d209aff15d474048979afe363444b4de18e5e378a690c5fb0ce532ae1ef83e5153123b665881850b3a23b465381970a2617142c983cf091a0d841b7801f084e337c655813c994f348465348ed8b3a06144768e9f032e144c2e485ab1f96005423f83cf06da026c7359071035923b60c28cb111da3782653c59d030a40342c98ca719b9378e3b28e4713a937860c28fcb201a11f465385cc9baf29046e0c3ad156536f63c285fb1f9136ee3a190d09b7339cc26e8fec9b4301a478b4d9f9ce60c6c7f34cb1830a32c267ac5a7030a33d26ccc3b11599365e1ef83e1151136460c283ce9b1b08647264d8b885211326c4cb25076a29c2513c72f144d361e397896c969715d45a54b598ae6) (ReplayFast.packedGroup 6 0x471e63491c5a22e31ba712c0ef0dd613ba6bac6c518fe1bac0778d7509ba135c63d8c750a7642e471282ca9aeb1b1463f86eb236a03e403180ef097235d44158ec11d42211c27791c38ba231ec0e680d905fa0c6c18e8c6b18d2080c30f8275048d35d620e80f9097235d47b9845b18c214e430f81cb19160c746344d0b9e8e31c2680cd011a162efa8a6c61500fe318c0418c75010231ac362861f18fe31a43428f7b1a7a161c47c45b1851210148a642d5898e22ac780845f002231d42d882d518f5470630c91b320c6277e4ef865aa37f10841a488331d82418a3f0c30b05761f8435a51a5883e4234638423b80be1ec411d87d5002611ea4aec08112b93bf613a826904e631f46338bbf167e3d2463b4b3f8d8a31f44928e5d177d2496077830f04e6025a1e3c49d078d224e24e8c7090ff162c63a432b838e06fc1958c7a8f0700040058924884718540e684d900d2190c3198c6918fa0c0413a91b508463c8c06c8c7701f22efc41e878318e920f604184b70f4d1e0e26c81cd00d218cc63e91b50846036407c8bbf1c86157c33bc16518c1108e3198c7d0c8631a413a861506361b1c6378c6b0f9a3b4c3f88e3318ee1bac3c1432b8b16318a16ac58b00f7318c0df8c6e8023108463a841d18e20044006841b060a1ba407784b900c21ec405d87af1dfa205c3de87df091e0b5435a86b70c2a188c634832b18f6162c631807b02fe319c1dc906518d6025485382d104ce2cfa195c77318dd0b56210841d0846004c00680ef097201845c08b83093620e441e88850f0a19dc16a832b07ae2e7a362c6c510fe0a2c3a5487f8516186437484b910fe224c22d487f8dd2186425c887f08be224e695882a90ff0034374830501de1b1419483e10c3212e40308b8110fe211c449882709de1ae42d8873907e63a5a43fc6e90c3221fc32f46c58c320c1437480ef09721fc43f687f71d8220bc425906308be1b1435c8f1d09de106c21085af0cd6123c63a8ce318f534d663686e904ce03bc6858c7d1a6a3c0e415879f20c6001c0354d358c3234ae440865e9a170c140778267012e31a4374829518ce00ec035879f0fea0cb42028c6e9a03099c14d82a118d2447c6334cfb865a10346324c89862212f4235846d0a72157c2aa861518f631e43b981c70d7216dc42d88948c63188c20e84c708c103d629c855f01ea31ec27f84c90ee6071c781462b8c6218aa609c3811d0e1b6602981388abb1a6c19f91a48aa7154c2a4872c8ab315642ae8e8c84c71b6413148b39166304c0b28d2a916705e44594c85990a0b6c1698c88990b321416b8d348db31b641574bcd979a342c63582df1a012f3667d8bcd18da039c8a74d258ac61cb24facd2513ea04944f64d258242048c54541818b3a060268ac17302ca3492689d07b1a2512568df8d15092a31da8dfc497092231d28dec3030f553bc60748ef1217146ee25c85d509dd46e600f846c908b124485c866d108a20c423c513387120b9285cc49122654236025806ea0df429c85182f8944b0c2c83748b187c622c2501ca25024a280a503c1250246281a4f5c9eb03ca076c4f249eb94c207644f550139a06036208dc11b03150fc61f890129ac728fc5b98a62941b0f8c1eb8a0c99d31d8c3b38b10996f30842c04c1187c20f8c4f949419822358c6744911826632da485c91112820f6c4854cb78b4e32da6e9c4e50bb524461ec83e5122135de0a9839a8043252c0108085005a00a400c802b027204f42ce90aa9a07032c063808b010e423267dc2db05ae340a4a4c697129125ae397896a926330e4498874099e7022c0448dd28c8f1c9439486468ebf1d243af4ca3a17233ca0c9cca31aee064c67d51b78bca1c328dac65311ae1d6a60dcc1b179b46d45e382d3179946d616b82db1839438e39290e2a08b41143ad51b398ce182c63848d78116021c39191af11ad46c62e691af8b2e164a7c5c0bd1f1533461b38cd097ef2fdc5f650bf819603240458089217d4096760845a98730224043902498372f2c60d82df187111460168019129611428d6c5130b2946ae01885171f96454e8a9858ca35311f48d3c5bd0b19469611682f4a347429c07b868aa3430fa43c9519f89b63cb28cec1ff04da09228cdc21d151546661609050a32f2d340938a18a32b099415251938bf242a28c8c151005e099274dc0ef1d35463e34b85ff0d15463616082c50469462e2d28f40a3131afc73950fb839216e26dccdb91fda43ec739518787961624055490f863e243a8c2c54d1c8535ce7e58d730b190b861ed82e09ea700747a9518393a236dc20a841321f3137487c518183a20f3a8bfc05b00ba01845fa40f181ce0a34375914c808b0114078517d8d2e0b041e883cd0e52162c34750af8bfe42ba8bdc6fd1ef545e608781130b1d3f062d385349f3713c47cd46bd8d7a3f028bac38b22e945de044831b220d45d6186824a9fcb1c8c7f2517385a20ee416351718c3e0c3475e4097898e025a8b7c6d70db613743c0516d86360b3a8b5c4cd08e145a633387608bdf17b408085eea2cf0a5c208516598e231a46399163898e07fc20e8ebaa2c319b44d7515f81b200ac12e4bfb82c205cc0bb8bfaa2bb084c163515b8c6a097a8acc7f50649455e16b82ff0649455606080d509f532be08c8158878f132c657435b86b60f1a8a9c1d10315)) (q (ReplayFast.packedGroup 6 0x1dcc63f84db1f2a350c06c8255054d278626d80f900c6022418d8c6f01b23cb418681b303923184631839113c21edc40987f51d42398463382071c5631b4138840504960ff41fb86150ee20ee436f82c70dc60b4419349e1821614e471d801f19510eee07c8e2918ce099c88b8ed30fe21f4c72787cf1d860a8c636840507160c340ff8d0118fe0eec63580890636322406a81c9039627848eb8c6299130c6c04480f900c645dc63b826901b10eee68080f91c52319c3298b8117060b4c7728327064a0eec07790b09127224c27d4759878605fa0decc7f0dd212f4077861505fa035c29c875918c201740e1814b18d20c64635909f10ba1ad435c866d0ee631d40de8c7a8297070c02e83910296209c75a8ed3001e09320a5c0090016052a3acc4671911160e04082030942435c633826704e63be45df41bd88ce1d6463f85390c2a020417e80c30abe16ec2c58c6118c601740de91e918da160c7f98ce318ee19ac37480ef1985160e30a858b18c647a4636858301020bf424791e71db231da8f4c2fd062a31a4637820307221ed28f3c1bd00ba23923dac24d0f6a042a472c6e911c91d6663f80c3097a131c2648c7718e631ec2a685bb0eb238c28f2c167177d478e0af8c60a3c3016c8ad8868a3bf0804183826d048d47765df80ff02be31928edc15f23b305446304a398a72151451c51d7821631828eac17918f1474e2af8c7a9c4712ec71151d18cd60b3a8e7c63720c211b28e6c06301f603628e5c16118c1471e0408309104d41ae335914e97b710b470c495385120a3c63680f718f924f6214906a8f2305e48e3465f9e8e31c42f08bdb18e603e4798893d18ee12e420e80611c7601dc75f801b04ce319c774810918c231f46808bdd053631fc6368c690cbe03bc4ef838f18de0e5c22c895303861e4249ec93d196238c25edd0590a9a43b45ed51c9836606dc0da8c6118c6154408a8152980303b403084b701062f7463689df1802456c41351c79dd231e28e1c66b08f546f636f87710b69456e0dc8c6e9803300472e8c6698030c7c76981d51802103413e841114b93006133829b238d277e17e82ff06020c146358c6918fe083414d915a84d309a40ff83010972018407780c509ba135c63d8c750106277c63281bb0ba621a442184b909d2300483d49df810612e403089df10563b047508827048a07140e0838918c23eec63149df8842277c22d861f18f9437e0308c6d01de09fc01d806b0f32208c75690df18d20c040ff8925048a31fc1c484dd09ae31ec63a9091059607140e0853918c2416c63150df98da03bc13f803b00d61e84425879f0fea1e6441184b521be18548a68c7f09ba135c63d8c7501060b2c29c854518c241fc6318c6f037e46f28a6cc6d04fe03bc1828d350dd2429c19482d318d5437e25a80ef1e0231d426b8c7f0dd20b5616a84ee9473056463045f3803a00cc108820f21be083410c80c501f203f407d8c6d05e6083463582d318f231dc63285d5006611ac23685590c6e17cc63e82811471437e2a9846b018a01ba82fc2050526097a7d7cd0118fe03e418e86350536417a680cfaf1a0231b27d7c2a31a3d340607c8c0118e210747d78e1b00de340463b4faf81f230046388faf0092319c3188c69053601da318c2690c62188c4158ea1217540065ee8c6c9f5f03e429c8faf18c24004600841d18e1400607c81cb02a6006c70d806f18ee34041518c6c93bf108425f82cb08b6197c63f862318d20a6c68f465f8a72197c7d78c610396277a7d7c53901f214fc2a28c7918f63d1c2f08f310b02169c81049df81f2054c83f81571916006c6318389062e0c6c18e8e1b00de31b46378c6b18d231dc13380ef04063a8a32fc53901aa137463d854518c2054c00d8e3a8213107425c91b50212159c3058c6d01de1bac32f861f18d20c744ef845913c2135c63a90b9200233c24f0c0f900c63cb406c8c61039a27824efc60b00861074412881f19e231d441687a1105622046ba8bbf0212159c26b8c6d0dd6277c32d4d7581d201aa4efc61918fe187c634831d00ce20b43d08ec1236a12e403080ef1f8645345df80f901b206cc413875f860631ba32fc9df08b5159e0848f4718e2107407c84b91c56319c8d982851f5e31a414b806f003a3ecc30a90df08b504267a38c71083a31fc36286e518da38ac2b38c6680eb03e4031807518e210746ba91c318da0124633810918fe1b942b3c285238104268d98c6718e2107422a856f236a12e418b90f918f614ec22c8825103e33c463a84d71e5a159c5ad4075a36a03e402591c3001a004c2108c750cbe042426b80750c3e31a418e8f2d02d2318203ac0f900c612e422f85390a7e14ec6308c7b039601d483f8c8b21f2099c631831d18da31bc0df8c6901de435a32fc04b0ade194c25c8c7f0c32197c22f85390a7e14ec6308c7b0ebe454232fc6e50c3203e441588811f0a197a8e1d1c318fe1b1430c90630dca31b441588810cbe099c13c828518d2319c45d820511e1470e07c84b90212116c22c861f0a7214fc29d8c6918c231ec18e81cb09ba322a084d1b501f2018c25c882910563b047278ea1108e47240848c6d23863892084c0f900c60c5c87c80d91e5a31ec63781c918c204241c6894ca3933b04423882b1d4203e425c84dd18f617447128c6d1c5601bc6338267052e) (ReplayFast.packedGroup 6 0x1acc0d981d502e62efc14d829702c231f46368c61081a03ac0e781d318de10446318c7b00fe01c463b84bb0ba61bac88a898712fe17c43b6870c80e31acc0b98bbf05260a6c7948c7118de01c463347c981d6039c3dbcc65001e2efa29ec3050a791ace35987b68f7318dc12f47b78c3a2efa113cc610776089a3dac22718c11dc606a80c117b201ba359c0c100ed197e1458c6c8cbb072c32dc17718c918760b98c65039619da30bc4c70992130c6398c7b230a31d2305c54508bd159e17483508a7b1b9c196449b9ec231c2221c06f177d0fe626d8472877b46d46378303062231b463f810309a23c2a1ddc10918c10e3685183278506319a15cc0ff1e59092625c803b1aea1e84425879f11021e64417882301d2092463f86e50c32418c27784eb0cb61bdc780841d18ea126c26a883918f622142d786b30d720c2c7ea424981aa00ec6ba87990f72208c26b84dd18ea31ec78082cb0a8a150430e86170a7231845c08b8302a641fc0838c630a3e0ef4637409584ce138414d8299052a18d45df8c6d18ce00ec1248c731aea1e643cf8ed7101a1fd486f809484a705cc6324095977e334c636831d0dbe1b6c3b8866b20ca31ac701838918de101418183f9064a0ee41688094849300ec31a84e109b6387c1248c710cd635d43cc8ed7103641946358f7b18ea125425b841f08f1092618e84db0db5050e638841d2381042e14b829b18da1b1463e4109801e03d60b08c6480e3003c632840718fa0a143058a7122ce2c92007c0f518fa0024637800f18e6042c68f829318ce042463b81431e8e46cc038801b1e7e2bdc1c68c6082873d1c0048d1f04a6003c639810b01ea31f41498c67021231dc14b8c6d236a018c638841d049231840e581428493002468f829318ce31c4021800f18e6107407a8c7d2366018c085810918ee46d41298f2318f6131463781c707120a5c6368405060603e40b4854518f211642f588251052207c408844307fa123c3b984f909a231fa007c00f0217099c07a8c7d01f20a14077cef918cd003e004800f1e5e31b2007c0f901ea31f48da8009001e03bc63f8f4718de1b9c1248d1f080a042a124cc7d18fe1b9c181831f18e212d426c84cd09a631ec63b870b18ea12ac24a81c70106270c472410b80120a4c6338c6f0606072c07a8c7d236a03e403180d912be094c6358fbb05a6080463183270fb60ae2077c31d233d003e630800f1a3d01d63db8e1c801f0024637829718da0e34085400981ea31f407c8c691a3e099c1dd807518f23d1c32f8c7b001e31cc4f08e3b1d7e31ac00f803718ce46cc1018f95195218542aa87cd18c21f3c3e3822505a631b41c78008801f01d463c865f18f63d1c63883bb1a3e099c63480f518fa46d407c80630c3e1074262845b10563b0475088470f9a31ac18d800f18c2072c796910709ae31dc63a856718da03bc37590b8801f31a468f826701ea31f430f807518f23d1c638841d0cbe31ec262845b10563a844148e4f071e0924007894c80eb0eec68f826718d203d463e91b501f2018c7a38c7100ea31dc268865d18e6107429e8c6b063631bc7918f2d18f63184262839122e114f663480f518fa1974639861f077601d463b8f4718e2347c13391b501f2018c29e80d318de1ed43e68c610fae20b482485390a76055c83f8c7b0712318c7bf84010fa11ed61c88f150fae20b429f90488a7b31a41018307056213448838f231e5a14f203ac3bb1a3e099c63480f518fa46d407c806300ea31cc26d89e118d60c1c10187c901b23cb40e6853d8392318463d8c6f18c63c8429e83910f6a20dc33586150ee21b823e4c3bb1a3e099c63480f518fa0c5c6378c6d01de1bac1c587c11cae3c5232ec3bb09b6347c07a8c7d236a03e40b48c611e5a3afc18b82a687773d1c63f83bb01ea31f4634861b1a3e099c79c8c67236644f21ddc0f518fa31a430d8d1f04ce1b9c636829d18ce46cc85d87d71106197207ac0f518e60eec63740f581f203d4634829b239e1ede00f806e81eb03e407a8c7f1a861ece00f8e3881eb347c63782a318da0e2c07a8c610217042c0b48c7881eb03e47148c671a3e099c63791171da61fc41518c6d080a1d2c63b84cd0fa6216c0e58f691c72007c07a43bb9f5e31a41dd8d1e821304246854143a20e31fc37391c0801331bc7a38e2b17ba31f48d98c67050a31c407d81430f6631cc0048e3b00ee14e400f82971c8638641cb84ab092a2c023d9cbdd18fa3d1c63884c5083a159c63b917122920a5c634400997ba31f47158c67050a03ec00480770f6e0a5c7508dd918d10dc6236842518e1042e085822782ca2efa085c40506060c7c0e180f90cbe3d1c75f8e3900ee31ec6388c670032007c085880f19120ff406a877308da31fc3198643054d042e13387b31da620840048dd90a7231a47218e19053631d463b8c7d083e33c2004c069038601740858cfd18c605840b281070012000c0078c65177e197c7a381c901f231ec75f807718ce099c113880f10261f247698dd918d20a6c14b8c7d18da46cc181822505a631ac4af84b5099a1ebc0778c76844f05945df816118ca03e403b82671c72007c00e8ebf18ce072404381c3028632246368297054631a41cb8c7d061a46cc113837307620ff41fb8773077231fc1b88f951952144c31c4c8980d20c7c181840507fa))) (q (q (ReplayFast.packedGroup 6 0x14ee63b84c7037e01dc0838b811706133c63d877302fa0bc41fe85b50a7622c2085c4c704ce042c5df8d3505321e2c30c8c7c86d70454075811702320e54396814d006218f48a1847309b21652075c119022e00bc13280eb18e6042631e86450e5903ae08c8117005e09941268c7f0c2a097408a8c6300ee0dac0758bbf0212131c083802f01d2039c63b8c6d0996133c14c8c7518f631f4210845b237e209463587bb1062147c23d83b923a1042612680eb177e099c08440eb98fe131c030845504ce01fc007860b053631946368c7d036a103407587af0fea14f21b5c119022e00bc132824d18fe09740118029001203641b58bbf021603f463b436b8052008c00480d901b6046408b802f04ca0974133811518c601dc08441c1852a319a084c24d18fe131c30a807f0012055c3c581c118f615448ea4077805e0bf403b86d118fe0dac132810918c2045c08c824c8ab331940af8bbe86d71b4463f807706d6156428c824c8ab31b4463f807705fa00bc12f85590012428c14b829918ce2efc63e8883077a31da084c16502111b461888c6e8d6b0dac08a83ce8c771b4463045598ebe31b2126c63b21dd084626b86812125083e126855918f6083c108855318f20834019846d18fe31ac2698c750d2219b4275c5d11f562d8a126c03308dd0176017800923b212f40748615006601744f0824d18d2083431b8c6b18fa020418586e50f5e21a442e88430d6a19ac3368c7509a6123424784ea849b2784015802500120934040808318d631d418984d3239a477406c424d861e017425e80e903fa209c769838f049927860e18c6e938712f426384c318ee31cc63a808b115d25fe18b80d909ba2742441c26700120a6463e91b51106253678588c181fe094a441c4db049231ca440c05f04060204074827707163a8c78a8c631da61be48e38c7b0386318408a8790907331ac63787991d5a09dc7c144178626105a410c2731fd5207e07f835110130ba419347dd8c2a188c6348299214d04fe26d8009062e473400c91b5027e31f23d9d1b518f901e60748c6918e607fc5ea87d71096003c632916523761ba43728c6d00f231f23b8c10321b91c3618b8edc8d67003c32ec179177d182e15182970c9d0e361c6845f838e31ba1c6c0e9098e0184185808110d21e6432e845f0c4631a48518c6700760e34035445f81020c2c263865d00c203a43d78ea10f6220b4004878b0c16117c6308539071a31a489981568cbb018407487b1105a002430a878b0c16117c1338c610a72054c0ab828318ce3a1c874426f862a0a641a884d502c631d47808825106209bc15dc34918d509be26a8c751e0220b43d080e905d2319c01d826e84f331ac0fe81cf8616413a0b1c0e9001218540b18bbf039e31a418a82992146429c640825f06a2319c63584dd09aa07f4168803b18fe31d4185866d05761f743ce826f850601aa0e7c163177e185425c80e900c200243118c7f09ba0c5c36d866b18de06cc78880d918d6021c101880918c506ce032867682c7002400782a318ca3e2c6008c7509aa3c2c8e68c69062e188c63f40f581020b4c70940b580120bf418291cd18d901c6137827518ce38ac636400984f231dc03884b718ea12ec63d800918e602d48c28c78816b09e463b8071097631ec0e98c61039a058c632407198de09e463b80e901ea1acc5df800918e60354060807118c202d42aa87b308d502d632e8c7880e301c4634827918ee03a405a81b3061a0024639839102963acc29c82670ee102d613c8c7701d20024639807118d20354041807f016a31d4631842d039e3184637814b0a7211aa359c70d18ca1acc03f8c63039e478a359c07118d21f6c35947b7909613a2359c27918ee03a407a807118d206cc786461d8aaa3182074c0e901da1eda07ac61501ea2efc0048c7301aa03043d9846c81eb18540048c7300e231a40d980d501ea11b481b842518ea31c4041803d04ee1eaa07ac07100ef1f6c634400980e231a40048c6118de0c3413c8c77039631940768077177e12e430e862301ea31fa30ec2771e0903d613c8c77001231840e58c6501da12e40e78c6300fe06cc0388c6900be31bc18681d318f6174c71186e30176216c06a80d30c2a46f203bc07118d2017c13c8c77001231840e58c6501da12e40e78c6300fe06cc637830d104e3b4c76080c100ee38e41c4804b1eca31c429c8f7280ef01c463480c11d7e01dc63382671bb1002600480f4821304245df400984f231dc25c807118d200240e481cd177e318c63d8c6f01d21514460427980e231a440f8c7d04f220843598c6d0c3a2efc0388c691c56471463348218c3a2efc0078c65239601c46348c6f061a073c631861d177e1acc6368e2b18ce07fc3e988110f9e1f1c40f8c7d001e31940d980c101a63ca471c838b080e1fbc8d9801d006e0fdc635917304491ace038861d177e207c41086b3063e0a9a410c0c11d7d207e30e8bbf001e31940388c69104231b418080eb103d208606a80c101a60a8c383835109fe382c8aa481f8c3a2efc7a48c67001e31940388c6902c231840e781d3103e31bc6318c7b1da601fc37c880f898a203c639481f80e231a4637838b1cc1203e26484c1101b31fc63a842d1a85105e17484168dff1bfc27f47db861a31ba109c213059d01c60388c650e1b003c0e587b480e3) (ReplayFast.packedGroup 6 0x476342916c8233188c77e81179fa244e423041159e0231d2084c4cd18ed01de0848bbf001e319403b91ca821301dc33b40b1816201aa083c273104202c6002824480ff09ec3c18eb280f704242364077816201dc63f831718da0c74634827118de0c6c6358f83016201dc63f811518c631bc18d8c6b078601ec083807f0f9d01de058807718da0c4c18a8c6f18d631a408b87cf023218541c58cfe8233045c3e780b100ee31b418a8c6918de0c4c635811918e60e2c17241198162035c79a4117822a318c058807718da31bc1898c6b078601ec083807f8f7605fa03bc0b101ae046408b8031005e0474634807718e601fc0848473029a098203fc07718e6047463480b101ae00c412a846c80ef041c08a8c63016204746348c6f063231ac1e1807b0f9201fc03b8211177e016c263836a8423045463180b1023a31a4637831918d60f0c08b83d50186006c7c28c6f001e319420487c9063e419c63382930822294a08ec0b10186006c08e826704e6110a08ec7c900f602c406b811518c601fc018811d18f613241088bbf049a31cc7b587c91a7631ba126c7c90c4612846338b3f04771eb463b421180f6017c08a8c6300fe01dc4138ec10f5e3a84004821118e6188c5ea8eb300260e24230853902ad084603d811518c601fc03b80b101ae06fe3d387ab0c2a05f601e8370823b00c40be84bd098e31dc08e8c7282fb1f24637807b022a318c03f80b101ae00c47ab8c730c4634ea03dc11500f504762af8e18816302c4637410b84ee2efa075c4d518e902c60758c6900be0454631807f022e01dc083802f037e02c4085817d0f7a084425a84db09ba135c3d88c7318f631d43ea851f08420f0c08e847a842305f43de80b10216045463181bf01d631a403f8119022e01dc014802f0012084430a86390c5631cc63e8349072a31ac126832d0cd61a1463d8c75098a08ea1cac1bf020e1d621a4c00904ea09ec63691cd177d0cb612686830d0a1b2c3968751236108460148023001203640be87bd0162042c08a8c63037e03ac6348119022e041c018802f04220d2463a832d07290d2601880b106920774639810b022a318c03f8077037e03ac634805f022e046401480230012036410887b10faa05f43de8107005e10848e18395849a1d6463543498162042c08a8c6300fe01dc0df80eb18d2017c0188117023200a4011800901b208443d887d502fa1ef4083802f18f60d2463a851f078631ac12686830cd61cb423d842118e6158c1fc434998c60cb4246859b0b1d0cb602f866b0d0a3dbc6354211865a31ec26284c118e631d41fc82111a490cb600481dd18e612e463b832d097e31d2196c34909e613d46718c930d7e1cb42b085cc83bb157c1fc417d8162042c08a8c63037e03ac634805f00fe046408b8077006202ec0ee8c7b02fa12e425b8c7318ea157c31c914282fb00c408b81190162045463181bf00fe01dc0758c6900be042c05d80290046002425a80d903ba31ec3f987d3005e31dc83c8f2501fa31946368bbf081209cc19686e302fa31cc25f8c75069218543e68c6b0d0a09321a4c6db0dbe1a043bd872c83bb1314639817d8c723e52085c0230052002406d80e901b2134463b40b1822a318c0df80eb18d2045c03b8107004600a4017800918fe042c06d80e901b231dc26684cf099631cc63d8c750c461dcc0588895106a44dc1a4811d8cd6093463540b181d231dc2678c7b01621ef442d817d0b6a06342e781dd1ca63192085cc7f022a318c0df80eb18d2017c03f8077072a04743d780bb104e3a8442d8ec1021614e41ff8c730c4611840098f0e87ff14e408a8c63037e00c42af855518f631e43b985b71f3231da085c11518c601fc03b81bf01d631a402f811d0f5e2174750803107fe31ec085862308de31ca085c77301d631a408b811500ee00bc89b866b049a31ac67f838902150ffe0758c6900be0454631807f00ee06fc08e87af1d4200c47c98c730c460e2c69d8e611dfa09dc6338c6d1c562efa08ec117022a132426384c318f631cc63a811d22850e5600483950ea21d4c0ab410b822a318c0758c69022e01dc017824d18d60e2c085439598fe045463181bf01d631a402f807f0232045c03b8107005e1cb42ff824d18d60f0c1ca836b86d602ea1cac117022a00c426484bd098e31ec63b8c73023a38621b5c7bd02fd09361e782ce821706fc02f807f05620f0c67f83d515d61f4c7698811104e1ac41ff40eb822a318c03f8119022e01dc00480eb07120e543968c6f037e0dac63980610216095c12685ff18fe1ad444484c718d60f0c30587af10263d2c2008405080e31b46608c648c172224635801b004600a400480db01d203640378c7709962efc63a89530cda2962085c1150232008c01480090216036c07480d918ee132c2678594821700bc12f826706d631cc030811518c603ac63781bf022e04641ca872d071201fc03b810b18fe182c63b84b90f5e204c31e840518da428c14b8c67177e00ec3d5463d837e01dc0178f4b07ee31ac1dc868322d9182e08a8c6301d60e24637836b18e600bc12f810b18fe008c0148009220e134463280d901fa14ee0b98bbe8217099c03081bf00fe01dc0118029005e002426387af0176204c3fa87bd10b6042c63b853b01b241e40818c6518da1bd42038fc505a23d2c1dc82c718d5)) (q (ReplayFast.packedGroup 6 0xbf40078c650c3607fc1238ed30fe2160e1bd8c6e8477004463e91b500c609a463b80fd0012150c26680d9063e0c7411d82a68a8709a463b80fd0f92099c0088c7d236a003c6328063001231cc2a1858318fe134406c831d063631a46358c6f0102080c20481b921ae12fc2628c7518f6162c3f78c628b0731cc1348c7704ce004463e86e704763ca40a1423b84d208ea2a1c0fd002231f48da80630012187c30c8c6918fe0c7476e4269801e31948e5800f18ca004463e86eb04ce112c637837b04d21fdc639884b097238921ddc7c9001e33ea14dc3010972187c71288471d823b4c7b140118776194c1df8539002231dc7a4825318ce31fc2a18c790aaa2f748a48f2918e631b414d8c710c6231a22a1c00f0cb506d6007915b18c900461df800f18ca00440dd81b518f6318c2af8c73180221fa008c011200114f626b831723990efe03b800902a50046007801118e609a663280770012054c2aa817782ee31e2008c00f18ca300463a826918e2109c025808b0972018422589df00c603a403b8009077e0034008886918fe210c274848f02a605446498b8a8897003c63280770ba6175429e43bf801e31946008c7500ee09a4638804b084e12e403089df00120efc7608f7108b10efe07480770012211c41384e9133a05dc2478153089631e2134c4b900c2277c0078c6501d201dc004841d1cba054c0a88c670a720e2422c882b1d823a84413840d04fa39844bc88fb22ce31a211ec4b91e3108360078c650972135c26e8c7518f630042e98e2518f902c66398c690162319c0ff820d18fe24945ea8bbf1da6003c3f88c65081a1d2a058c30100c203a425a80c500ee002459f8c7f09ae137463a8c7b0106108411e913b0f5e21a4413861f1d421e647608c7d08b228e41c480b11c522efa11ec077001206ec0e28c6518c2003c1ca8bbf059620ac4168ea10f4213e4058420d863e09a486f8bbe81eb31fc26b8c7509ba31ec210808303fa018407484b517022e0c11e8205041a319c63582ff05a6117c07a87af104e2e7c37587df1d82419422c845b0cde150c2a08d8f077e31ba279cc6d0dd6138432987c909b6134c63f870b18ea13cc102820d18ce31ac140907489e7134c63a808309b231ec26d8c7f0dd612d43e4807704be099c22f83ff177e003c632840d1d36459c4c343ff80b6020c18284b511ca1eac83d8037084a392a107c47318f612ec07490a318ce00ec1ff84db09a631fc63a820f18fa0a1c372806b1de21e84638884b084a13bc2e88c7908de155433b420f8532083c3dc43ff918200241ff447380121364239831511820ffe2b183ff0f6511ce82c84d918da13cc239855f02cd13ce0748033083610942168c7118ea12dc2798267214e3ecc6358c7f0dd22112279c42518e200f42168c7509b203a40358ef10dd231fc18e84f28ac700244a64561851e0a0c63e8c670c6a428a29ecc791dd231ea28fc30100ee00243ce8ed3020e059c27cc38902a113d621287c91c4a13bc63e86e91a8631fa279c7a110961e6440d84b71c3e31c483d803d1de2107c78e84790dc6253c63f444380760c143e4809700d631a43cc80671dae00241829065012e31ac4af8c68873f0c7431a8c8084a713cc63e84e1073e41e407e8253177d0e7e63686fb09a200241cf8c7909ea147c06c808918d6110c634863509f1147e031806523c9110e1388c7909ea1bec268851f088610343598c648a3f1f3430a84f99c6a1b7a221c27106021f2422144f58f920bf418d831d18de31ac634838b080a09c478a84439da61fc419282d318ce3d2432e439f8df6134427f84fb18da1f2400485df0bd631ec632880f0376103427c8c6900be09c427a86150a3e110c18d8c6f18d60e2c1cf91c688871b6c22180d88a3f018c03287b489f331b43e4800900ce0c7431a8c8112be0a5436d826720d513d63e480090b0605cc6358bbf01120c6c03180d889e731f437d84d102061dc45df84e389fe05e463c85eb04a5128627d85a109fd110e2bf81f687ff0a6464043f987121c1c14c890107e731bc2008eec872b01dc0048f7086e32efc0728c650f9231b40748c7701b601dc00480d7062e0c541898c7f18d231ac30d827b0f9a1f5c416837118e6418c2718421083a14e463a8c7102a612740b385eb09f10dc65df87c918da0c54634827b062e31fc30d831318d61f343e9885b18de19dc178c0770012054c29c855f05e231ea164cbbf01ca31941648c69236a1f2463680e918ee036c133800900ca1c3463f861b22ea1f5c416836b066a3b3c8ea436b8012036c0748c77236a1f24636870d18fe22bc06c8c730996418c2108c74859346d43e48c6d01d231dc05780db0012019c18a82971e161c3479288af177e132c63f8c7b18e6039463a87730c32319421090631056217489b866b0cda05e46358c79041a0b2419d8ece85cb101429e42bb90360b9415d432d82a63182172c4210986208c22d862318d2185403080830fba429c6368d350f9231dc43491e105ca319212ec3150e0e0a6412e890107123c22172c4e120f2206c0338009038e31ec267895f05750986004806712be31ac3cf87f50f3220bc02d91b501b23c2c18e8c6d18fe31bc3e4828d0dce130c7e7853d07e62892126c1bb21210846081870c82ff01dc0158019005a022c8da8c7518fa12fc63986331df5) (ReplayFast.packedGroup 6 0x36407484b509b6135c26e8c7318ea31ec78080831d82000c0088f890076319c851800f18d100460068bbf04f60a1c63490a318cd000e00491b5042231dc0068bbf09ae31d426d8c731e0220b43d08ec10106137463d84b501d2003c6348641000615840354003801a2efc03b8003007a00ec6388c671176081449e8389072618ea007c6f918dd003603a8615001a003c0578c6c801f02b400680750c2a0124639807118fe004463e91b500c6002425c86eb01de0c7406c84d7041a31d44238421204900360088c7d01f631b4145801118fa03ec63680fd18ee1bac0248c730972003c632800d18c2112c0bb8e24801b01d407e8c7701f631b406d8615009231cc0088c7d001e31943af81b70972018403c882310d2003422d40798dd63bda03ac04918e6004463e91b5001e319403a8c690c3e01e406180c501b603ec07e834918da31dc14d83010972112c39f913a81df31a4024807118fe004463e91b500c6002413a80ef01b213440588c7681df004463e8275009231cc30f807118fe003c632831b18d631bc3e68e5706f501e60248c73002231f403a8c690c3e01e40078c65015e31b413a8c6f0812104453240af809231cc0388c7f00f2004463e91b5001e3194031800904220c5c29e8c7701b231d407484b909ba108463d845b0ba63b0442380af09d101d60388c7f00f2003c632831d214e3ecc82f915b18d60074633806f010201246398061002231f406d80fb01fa31b463b82ff05a60a0425c8e468093004463e807118fe04fc636807501fa31dc375804918ce0a040078c6501de05de42487f50b050126024801118fa01c463f813f18da01d407e8c770dd6030c82f8c69060209d407788490fea0eea077c049002231f40388c7f027e31b403a80fd18ee1bac3e484db01de11b205ad1d318c101260088c7d00e231fc09f8c6d00ea03f463b86eb0f9246d403180770c2a190c634830104ea02d43f887f71da6212c12381fd03fe319c024803501df10942168c71217231d205ac07118fe04fc636801118fa190c6348275060201d407e8c770dd60eea03ac07118fe04fc63684db00f2004463e91b5001e3194031800901b20bf418e831b18d231ac6378275040601d430a82471da61fc479d80ee80eb003c632807118fe31bc0dc831b18d6020409f8c6d002231f418e8c6904ea017c17e87c900f201d463b86eb06f61fc43f68ed310d23c5425b84bb072231d463d8c61085a0772038c079002231f403886150c3618646348c7302ee319c82f80c3016905de0088c7d00e21864639861b18d2185403c8177018617cc12f4177802231f403c80710c2a1864639861b016a31a20a1c2d3065102d60379061237101d607e807480e301c4056c0b518ed01c60388c73002231f43628c6d01f61b9403c8e2b211a319c142814280e301e40088c7d00e2031426684d318ee31d40568c6d1c564234255907b23662d02056c07109a631d4041800f18ca136463d81bb099a31dc2e9801118fa1b9407484b5018a1a8403c831f060a1c2c056890509da02be846907a815b031403c801118fa0a040774071802231f4056865f015a004463e91b5001203ec785807118d102b60088c7d236a00240568c69015e31b407d8f0a815f003c6328c6f0372102405a8c77097a02ba05ac079229102be0088c7d0dce0c7c350807918ee1c2c48389051d3502b60088c7d236a02d40078c65015a31ec0dd8c6f02ee31b43e486e7015e0dea0bbc0ad18f631bc3b9800f18ca06ec264801118fa46d405a8063001203ec7888c6b0f9a25743e987d701d2216c40b8c770d7244dc371866d09fe31d42e78f4317b502b60078c6522b6004463e91b5016a02b463687c90dce0eec057c05f002231f48da806300ee1fc43f68ed31f9e091c85d8c7503fa319c2168049006902b60088c7d236a02d4031800901f63c446358c6f07161f343e7883101f601e40578177106e02b20bbc7cd0f9e3b0c101800f18ca0fbc15e86b103c22572057c0790fa202b6631858b18ea130c8d283c080f3004463e91b5001e3194031800904ce06d4636829d01f60a5c6338c6900f202bc05680e918ee084463f861b21761f4c408823b099a22bc19b84ff18de0e2c20383fd0ee631ec2ef81768477099c0da8c6d053a319c14b8c690012004463e91b500c601e40748c77042231fc30d90bb0fa6204405680af01f6003c632807704763c446358c6f0716101c3e883f718c60ee485e818a847731cc13381b518da0a74633829718d200240088c7d236a018c03c80e918ee084463f861b21761f5c41680770996133c63a8c7b212e0b8c29c832c80f306d4636829718d21f6c0088c7d236a00240da8c6d0476473425a829718d2099c0078c6500f231fc09f84dd18e631ec30f81bb227501e60088c7d236a00240da8c6d0476473425a829718d2017c14e8c6704ce003c632861b21763b4c1348827037631ec26791c909b231dc03c8c7884d331f4634861b0d42020c4d48c7509a6193a11dc1b518da0a5c6348267002231f40078c6505fa0c5c1898c7f18de31ac30d81b912ba185c0bb41b584d231dc07e8ebf002231f411d8c7f0dce46d4031826918ee03f40048543099a036417e87c9063e099c0078c6518ce16d4634895f04aa104463582f3081a06d404082d31d9a244c70986af153516d60088c7d0dce))))) (q (q (q (ReplayFast.packedGroup 6 0x42a056d141117501c6001800f18e6012406b8c7d00e203ac056835081d700345df876f05de0c9a05dc7e118f619b407540718006003c639804918fa00345df807118ee02ec7c384d718ea3c0441687a11aea00ec7c08c66817712d4639800d177e003c0388c7701d21e1c1208003009231fc5ea8c69017631d426a8c7b071a31ac6e3876e817712d4639800f001a2efc0388c7701d209043c38c7f17aa31a40018c7d08ea137c13780ad8e061dba038c003001e012425a80d701a2032c63e800904a61c1c79284cb18fe0d4463d8c7505a201d4634807118ce105c635866d114901d6210805d08c220944148ec3102201d472a914504f101d622f86d107f101762a2805c80e30b4485d81ff0f9e3b0c0e7876f05d631aa024c0d701a2032c63e800d177e0024133829f0532319c634803b009231fc85d87d71d5a20b43cc8d7518ee3c942658c7b18ea0b8c84b805d872a3182024c00d177e00ec03b800904a6137463b8c7b01d21bdc51c83890091003e0018c7d001a2efc03b800917022e0c0078c6900ea099c14f8c67007602b405d8c730c461894310805d18fe094c37e84ad18ee0b4425c816300e235d463d87990f36208c756881b0f8e13f41ba810909ae31d421082cb0a8228e438f838911163c5407741098c4631fc18b86151fa61b6a05dc00318fa185405d8c770e0e13348b590cf09fd039627084951de2107c6ba86a30f32206c23c40bb801a2efc0018c7d00ea0a7c633803b001e02ec63440ad815a0176001800f18d201d419a805d18ee00345df8c7d053e319c01d80bb84ce35d43cc8ead238902b63b6800d177e000c63e8075053e319c01d8267001e31a45c08b83015a035c25a805d18ee02ec1a982d105f20ac40728c730c461894310816318fe35d40388c7b09ae1e643cd8c751046206c3e38421059613f42a083750e3e222c077cd2108f5039663b84b5001a2efc5c08b8309b2134c63d80ef18f2039433b40ef807617446ba807110761e6c24a91930f8e0ddc27e40e580ee002486140bb81d212d40068bbf053e319c01d826700ee002437186fd18fe188c63984d918f602be0578c7902ca430c63040ad80ea003c6348615000631f400480ad0dfa0cdc63f80110c4631ca056c0ad18ee00345df800318fa01d414f8c670076099c0078c69001202ec63980691e2220e46ba40bb815a31dc3b6800d177e000c63e8075053e319c01d8267001e31a430a80090c46058c63f8d7518f612b43cc82f910463c448bd806518ea31842a282ca815b000c63e8707094101d60078c690c2a000c63e807500f231fc3118c73206e02b463b870709323884266834f09423ed2056c00318fa01d403c8c7f001e31a43118c730c2a40dc63a84c3010601a4187800d177e016c03b800901d202b41898f1119d60d341aa84d905d21b8c63d8c670ede09b40ff803b015e31e405d88271da60914660838923b6319205dc1bb18ca179c6e740af8ba23e446ba40ad81d2000c63e807500f231fc0078c690c4631cc30a903718ea130c041830f18d6080c336807f18e2109470f846f205a035c83b8c7b19d60b4434681cf09d61f7c63c8d590c3901fe261841f1eb2211203cc6fd062e0d5203ac00f18d218540018c7d00ea1b8c37e870706720d0c63f8c77061e188c63980e90012270c200800d177e016c008903709b231d463d808318de1dcc0e380bb0f62204440b83fb0d6e28941dc866b211e31aa03ac0030c2a19a463e407184da07fc01d8d75044a1f2c3cf401180d2004406c405d8c2a00241298c7f0c4631cc26688af002300b4236400f8c2a000c63e8299001e3c7c63b400f8c2a000c63e8299214e31ac004800f18fe0c54640805d18e600345df80f7071a31ec0b184d51eba31d4336800d177e428c6338299050629d2007c299062a320406590eb00ce1bf47c3897f20de1a5c36b4003801a2efc00491b500061854008800f18d2019c2b190a318ce0174639861918fe0844038405d862a00345df820f0211003e00191b50012186c30f8c7f18e60c5c6d040038006269c001806900ce019432990e31396003a024d19d00763b52007c00300ce31a40328dcb18c1000e0068bbf051e000c63f91b50ca600345df800900920174634864f061e003c78880d918d60dc43e68c6f0fa6216c1788c6102ce070c1c8861700fd0176024800318fe46d4329800d177e01dc0048f0b096a0174639864700ea31dc26584cf077a31d463d807902a219da03cc00d177e108483188291022020c18a80090712095c22f878b01ca31941f98cc080eb00345df91b500ee03a403a8c67117608143a9893d18e208f401e882d0f4235d202ec315236a01dc00488af08ca31dc03c80371c96096402e4079801a2efc18a91b5001222bc63b86e51aea34ac3cf4049a36a00345df8009009231a42b183152146319c03c807518e622bc1078c7680f300345df8077001219dc8c8815302f21d5463c8c6f0a960b24746825e80eb00345df803b1f1231d42658071849231da024c00318fe46d40068bbf00120c3c0078f1101b231ac1b887cd1d5a1e640248c73098e3c12024c00d177e05f4035400f861e46d40068bbf0012035c25a800f1e0a31cc45784d909a631dc63d8c7508be20f2007c00d177e01dc004867706d620ac7508f5f02a1000e8da800d177e0024108831718ee) (q (ReplayFast.packedGroup 6 0xa34007831918d60c7463f82fd01ae0324033807718ea19b41308fc318e2015c01a8425085631cc348861914ea09545b84011801e0c646358c6f063a31fc001800d177e004463986371dc63e6481b843118ea19b402e829521ce35ec1c9867680bb31ac3e4800d177e319c13f84050fb10046007831918d60204637831d18fe0bf400187c9001a2efc02d84c700f2004463a83c7084e1274335844d0656015c3d78c670fbe4192008c00f18de0c64635831d18fe000c3e4831f0cda00441338295080a453a008c00f063231ac18e8c7f0cda01e402e80d7000600345df8011015a110c63340ad840a015c47890e680f3003c18e8c7f18de0bf400187c9001a2efc638803d00f231d415d8799051201aa04ac7c9001a2efc133829500d6319c3cf840505a6456203cc00d177e31c401e800f063a31fc263831918d6020463782fd00060a243e4800d177e0cac3d5405d801e0c7463f84c70632035c00187c9001a2efc30a862f04aa017463a807918e200f420e80111f8d01e603c90af078d017663f8c6b08ea19b43488a75002300341448bbe801f019c001800d177e00240078c771d6e31d402e8c730512004202ec00f18ee019c00484cd01b200b48da8c7d0c6e3e62008c00f18ee019c004801118f6133c4af80d918d646d41298c7f0cda46d41298c7f18fa133c001800d177e110c0e088fc802312fc041800f18ee019c00187c9001a2efc0088c7d04a631fc182845f0f161eac30a803b213a319a008c0030f9200345df8009236a03642688c7f0c321b9c6958f02801f019c00187c9063e00345df805b0012003c63e91b50dd6036425a801109e631cc3628c7f09ba135c63d8c7508be020c88a8c6e802300345df8c7d00061bac14684e10f920c7c03b8009002231cc32184d909a611a463f870b18f631d453b825704a2056402e83fe8023185425a800d177e000c375828d0f9200243628c7f09ba135c3668c7b18ea3c044158ec10fea211c71283c90b9e31940fc840101e20cbc63582d11a79003e001831f001a2efc0078c730022185431a8c7f1a6a0c143748071051201d63e4800d177e35d401b8007007622ac633882b040a1fd411a82d1065101c637484b9001a2efc3e487990f42208c42582d48023003c6398003063e00345df8009213a319c01d827f1aea1e7c3fa914d0022097c07a8c808023003c6398003063e4274633800d177e09fc01d8d750f3e1fd48a68c7f0f9202543718049002231aa024c2ff028500460338003063e00345df800921be257a007c0030f9200345df8077001218dc6e8847318ce31ec01d827f0976003c63f86e9015d003e31b800909b60042001c00d177e31b40018c7d009201c463b800f18d20c5431b820e80bb0714630400f801a2efc13b807118ee31b40248069001a2efc004800f18ce017463580ad00ea31d404580d9062e31fc63784bd110101d60078c6700ba31ac0388c77001a2efc25b8074815b01c463b800d177e12d403ac88118dd0176056807118ee31b40248069000631f40068bbf00123c4402e82a909a61b8c6388c75007a3bc2007c07118ee31b40248069001e00345df800900e902b60388c7718da0124034800f000631f40068bbf0012099c14f829918ce31a403ac0750f323ab48ef90bb18d631fc26d8f1080eb00345df803b1ae901c66368049000631f40068bbf0e0e13342714049801e000c63e8c73009201c4129870718fe02b463484fb094202ec06880e906a2099c03a40e9891e131c1898c6b0ede127c63a866d08f23c4c22d40d1884210744498c74817713ec2508e36815b000c038825318fe012463e800900ce0a6418a8c8122be3c2c7888cf320a2021c0458c6b18c631d4336896f078631ba03cc49d09f501d62638ebb223e080c633841718d501c60248c73001e002463b807118ea01d463580891e223c2c634806518c200345df89e10fb6192a03ac2b100e231d46398c770092000c63e800900ea31a414c80f7073e3c2c348916118fd01d6007800d177e3c044158ea104ee1f32038cc77009200240458f0b18d231cc0068bbf01a231fc18b81b301b101761898566809331cc007800318fa035c02480710eda017403a80791b260d5463f8c770dc602b463480f7131241ba056c2d1096a00345df830f01d209b463382e918d60e3410180ba80eb003c0018075015a31a2068c00d177e0c3c13b80e8815b100406b80d1019600345df800918de09dc186838b22ea1f4c3eb8811105a02b463f80e918ee3c9463d8773038e0ff2074c00d177e03a404b40ad801a2efc12984d7022a31da03ac05d06861db4001800f009212d406b80d1019631f40068bbf001241bc31a8c7f00ea02b463b8f25099631ec63a80ef08be09640758c65103e31ac637830b0cda1dcc35d881504b903be8a288bb05f103ae006853a815b01740018c7d001a2efc1378c7b071a20246354075800631f431a8c7f00ba0d0c168800f009200345df807518ee09bc5d180ad18dd01d625a80d701a2032c0048f25099631ec03a8c74815b0c44001800f009212d463e800d177e03a41378c7b0ee6071c484878a80bb000c0078049096a035c63e800d177e3e1c1a88c7f0e0e31dc07480eb0f0e09045ea8c69015a319c01d86f71aea1e644118f0118ea135402e8c7a81d700345df80eb18d202b419340eb801a) (ReplayFast.packedGroup 6 0xec41d383b3152e2a3c519874921c20d9c1cc80798532104a03bce7b1c9a014c1b08919123a01dc7f3810f040e00d403c8a9707562a3c3a4839b137a41fc3028d7a80f339ec03b810f1c9a014c48c891d1fce081c01a80790272381403d841521f6104a03dc59f082a104c07f81c9062603647f18487234d01e603b8c551cf501de83e83cf15120d9c1d38a8e80eb2e1c5c4891e80e31a6c34e84fa80d72fec459405d8d2e0b0434740498a36111401ec0350c0e0b14009403b826a2ed480f401389063e32008c231026a0e12007c69d1fe1003639487210731002e3b186a9114500265f2816902f205c2003c0071bb60b6c6e1400785be0b5c6df40058b3612ca001c6d70dbe135c3474001844e000c0068bbf11820efc0008c730abe31ec2aa8c79001a2efc636800518d2000c06d851f108e001c63b84bb0ba213a427784f51c4a41ec374880d18f9001e1df800118e6155463c800d177e000c080817518c90006636800518d20c040068bbf04e60efc29c80010f32208c75680070092091c009845c800f0efc29c80010f32208c636800518d20c040068bbf04e63ab403b800918ee12e422c801309f20912000c07700120544636800518d20efc29c8389000231ec2a8805c80030c040068bbf04e6000c26280010376319483c8d75020e001c7cf87d68003000c06d800d177e016c08b8049000231da002cc6d077e14e400180db001a2efc02d807718de0c0c144800518e6002c3cc879102e631ec63284c508be41e4000cf4f000235d2005c00518e600345df8c6d00ee31bc18183bf0a72000c06d805b104605e463c8ee918f6131422f90e4800b002403b815107260efc3aa8003018a156c7d0807a800701dc004801118e6002c00184d918f60714630803d02a5000e005800313c23182001c03d00d631dc01d801118e601a4001800f18d20c040068bbf04e601dc0048159071201c43cc8ead1e2a09141258c6b000a185404491431e4e036463a8c710636039463f4071807a01ac63b801118e600345df8003001e31a41398071093500f6637800b002231cc0e181c70169002e0358c770076000c0078c69060200345df82730f9201d4638803d00e21eac3cc800b1d5a09141c58c6e80eb0044639842500ea31ac044806b18ee004463980690006002403c846d01b211ac637831b037901e66378003001e31a418087c9001a2efc02d801118e6134c63a84d918f642443f6806b18ee136c63f86e90f8101d60358c77007600446398003001e31a4180800d177e09cc3e4805b0102080c4ae909f104e18543ef885d0f3a01c46388425206e3e5463a8c7f0cda1ba474d82bd0d6e0fbc6374071807a35d2035c01118e601c4001800f18d20c043e4806b18ea020c0068bbf0076004463984cd04e606fa038cc6f099a00240e181c70372318463d8c651eb6157c71985e30d861732035c01118e640dc30a8c6f002231cc721803b00061f240078c69060214e40a58c610aaa017663c800d0cb900ee0068bbf0076059c01d8c61096a00446398069001a2efc004861718fe017463d84bb098231dc63a8eb7206e057c3638f3318c9017630b8c7f0076318405c801118e6000c3e4800d0a9a15642119086807700446398069001a2efc001800f18d209cc03b800902a2054c1c4855b0abe31ec25d84c9098231dc63f8c7504a605fc2168eb7063631ac78a8ead0f3220847e1803718e23fec6018e20802301dc0048011017200ea008c01118ee00345df80030f92003c634830104e60124782403b844e3dc401d40498c46012201dc22700ca017425f803b18e901760088c770006003c6348301001a2efc13987c9022e0464024c61f04a631fa01dc01118ee002475b801118ee000c0078c69060200345df82730f92025c63f82530636187c63587cd0fae3ab4416879908ba001c410401188aa000c0078c69060200345df82730f92002449280b1097231fc0088c6b01120c6c06c806518c22784468805b104e1eac7a78ed3000a0524122401198de003c6348203010212e40068bbf00060c0413987c900b601dc0048011104e3d3c7698539048a0e441964011897200345df8003001e31a4180827300ee00240e18c61002209143eb8ead0f32208400381530a723e7a008c00f071631a2007c003001a2efc00782fd063a31fc0088c7700ba31cc01d86150512012201dc00d177e000c3e4800f05fa0c7463f831918d631bc0088c7700ba31cc01d8c67063e34d40568c71007a0a24006806b177d01760088c77001e31bc18c8c6b063a31fc17e80d700061f240068bbf00ba3d3431b8c71206e00f463a809500fd0176007831d18fe000c0088c770dd231bc18c8c6b05fa1f2418f800d177e31f4385828d14ee00ec12a8c67206e0172035cd750f3e10143fa874a80930c7c0068bbf1a6a1ba403880748077020402d803b04fe0b4c100806b0f321e7c76b87f520ca3b94024832507da1a9c4344011801e0c64635831d18fe000c3e4800d177e004463e828d0dce01e46338ecd009219ac33687f118ea1e741e38fc318e101e6001800f063a31fc0088c7d0dce00345df828d18de0c64635805d015e01e453b90af206e29cc30c8c72815f00345df828d18de0c7463f87c904aa40dc63982e50fea3c0a03cc00d177e1f241e38c711f861e7c3fa85b080bb0814001800d177e))) (q (q (ReplayFast.packedGroup 6 0xf2e68a8bf302c2302a1e4c5f90caa18321e3c72f12290f0e4fb8a8d07d228021e0c72d079645721dfc0571f4d0ef6344868f063645721ddcb0709ca2c3a0cac5a70a6d063e0c78ca28327021c45a418f832606540c78c9481f303e420c42e18fd60b82149c2931dbd03762e980dc8773381429a439f86be0e6a1cac407081a353a1c9c72d0723146428b8034836725640d98c8d092e35a21c6c4b9097a12dc6fb437d89ca1bcc37886530d4222447f7856f0b56066a1bdd0510ce61dfa1bacae307622cd2126cb2b143e077c5b240ed845a0e1a06ec4b701da0934783409781ba025a1b8c50119c2403a1b5c38f11b90d561ec89ee869b1c8c390858f0eda1a2a0ddc1bb151d0d26393867d0b250cf60e584151dcd040e08184fe833b1ccc3df819c865f1cac28785111ad63fd2196c43d13264322195c4af185612a2194c3f116210c4e5038a2b02422b7206fcabb141e049c58b409381be024a186c31306190c9e14c888905e50c96198833d20250af650881e51431094615e82508633171c3a6878086270ed41d88a48861b2b041d98a62861715447db903e860b1c9439582128537454c2c9428183ba0a02107c655041d09d613a829a86071ce44ed430188fe46aa070c0e122ad0af62cb8966805f00bc15e42738b3e09ca123c103048d0bfe34e8e7685e316946fe42eb8b2e46a2174c6991f350b9e3a8912e85cb135c42042e38b323fe216fc6930d7901f603e8c9885b300b484042d78a26436216ac6930d810b4e3b282d885971d8c4b642c98e621492162c74511a90af600d901685771d9472842a980361fa214ec5cb13ad0a5e09b813b00aa40d2122c30f04890a3e39190d2851b076c0f28a12851717e4700865512564322143c59d12ad0a1634d8fa28503385c0cb427f868a434213dc6991ced096671884cf01821732056c1cd0159085e12c821684f31cc480342738afe14ca137c59f0afe3a146578f6d0a6509b626e86dc84d31cc4886422384461e92130c59f220909767be85f084af0fa445e42538a1a2ed47a842518bde13ec2f6424b9c060f32124c449089e014472040418c1e1ff4020424789a21bfa122c4c70c463af2120d0d9091203640c0c5c9030108f61f4808f1c1a0b9a080c321020108ee3a78398844f16740c28cde844b1cbc3988b4e8423120c6b9851902720154026851a841f17e4486887d0c4d0836347868906361b7a0ffcb4b16b22d32046c08d190a321a03bc569021a1592005c00b151e01dc0ddc3a71511002e03b8a89023e08340dd8aaf21c2194c1078a9700162ab44df866114662a9c554821f209621d4400821100830d641ec837c80173a142b78a89001615ec2bf8529154a2e9c54983d9154616bc3b181ff0081002e544800b07b20846549807b86ce01ec866400b95423a143b1800b0afa2714551400b95423a142b78aa50b020ecc0058a32841f01dc1d88a88837701dc5448749123a24641d881bb152d083603b8a89041a0ec454b420d8e5243841d98a3300f2276203bcef500ee2a3c10681c58cce26da03bc20f155a07145508077152e3bd41038a8f0ade08348678aa50e8e1d6c005d1190015083e1078077152d083e0e282071c9a15bc5518581152640443b38aa10a0a047c0ff89f307ba401a0e2c1ff123a246409a813313e630843b68077152e3bd41038e4d070215bc2bf8a9320122a943b383dd03b6083c5568e81117216ac0e2847f1ff1083e54789d3041b0eb451940779dea01da103ce8b0701080e2bf876083ff1cbc55341e183ea25020ddc1bb13a1002e329866515522a9c0058a971d2a14e448d891703c22abc7398fed0d4216ac3778d610bb107862fc87370d521bbc44f88a1113a229c811887b1c0e219c21d86270c5222fc2d9890d08b20c340e38ec1082a209c0ea84e70bb5002e3a3800b00ef0eac547400b83ca2a9c3328aa90e62194c0058aaf03c207fc03b8a9283ff1cc43b381fd9a0e3a020f0cd971dea0d7c14a839880171aa400586ef1b2e227c77a886d2239077634a8e14839f06ec3c041c98ec623120e2c4e5153d070e110886d0ff21c7430741c18aa241fa0dfc3b315a506f62a891508377105420990f90efd06e60dc89f107ae27ba0dcc3e107b6282a0dbc731130906d66278493189906ce4ac8d5e811b02346428d3305be351a0d5c3b5075a2bb20bfcfa108d5007600e802f027105f606189c882ef2b1421e8ac682eb05d45384129825e04a46a841759bbe29aa0b8c66521c103ce501812302422b62053c0f3014d059e6ca8ca505b6366a0b1cb0903ca2c0a0afc3eb07ea2cb20a6c4c108ed052e0d6804d0355050e78d82ca827f0ad42fe4119822624da08bc69b184104562e0818082171a54380410980660b1c166831b19dd004e3038012820f00bc00d82348203196435489350cad03de34b82c105f103d627286ec81e31a6470440ef8d7e1dfa075c44711ed03a689f8ef481cb0d7c1c090190462053401a40d18d3a0bea05dc35f1dea3a1c209839900a6429205cc59f0be902d605a8123024a281205aca2902422b6a003c00719aa32ec1698ccc816302c4676816f17f102c60ae816517c502be0578d2d02ca3052057c17302c22ff2056ce530b990256391872b0735020683f8749073501fe069825e80f71d248708e8513b20e6c20980f7200641fa03bc0771512) (ReplayFast.packedGroup 6 0x139401d85990a1a02dc4c6858d0efa01445de403d802a006c3b18b4900761664286876516f226e405b803d0b8216ec5af80a722fa2884557808f0afe40ec1378c2f0a62164c7a9895b00aa06245ca8b85006a14fc2128b8e814f061467a87c31a5100f601d85990a1a16342bf8c2e807700ec053803c817f1aac2418f8d02160b0c1e084dd0e8a1b7a053c7650ec6006c0328b7880eb2abc0478b8d015201340278b9b203e281a033c2490a0101460c38c2f00361d8c2bd8b5f1c86054c5dd8545174100f600d876316de2d5c5b38b7b169213dc224806680771d8c00d803b0b763bfc00d876316ae16ec5af85ab0eca2de438b870f00ca2d245b78449087a26045dc884d0bc2215c65f8bae80771d8c00d85970eca2de401d850d0afe00f201dc01b0ec62d5c05b876516f200ec51085970ede019434b8b4916de1124557843d011e2e34053825c803702dc3b280bf00361d0c0288b2916a601d47398fed0b5616fc2e38b63050e231c50e80cd15a23f9c83e858511f2461a03ac74311a601443b28b6b00362d4c05f8b29016e3fb42d585bf16c601d40678ad1019a28741408b45089213dc5728cad176d033e7f68e7306c241f42c4862b028d01d602887651fda171c5ae85bf16c639cc3508b6b16ee006c5a98743016e2dc48b786550516367c5a28ad10b360a0471b80ce80a31d0c469874301de3fb402885bf0b56006c05f80b70ed201d4739917d0d9603dc58f8ac7142e2d545a78b4d15422d4487b8655044233e443040f79ce61b2c3508fed016e01d48be80510b7e16ac3a180bf0eb6194c07b80cf16562d940668a1e819f16fc2d5801b017e1c5c3b4810d019e2a5c5928b271422088409381a112561482067c769019a286c06789f2821b2c8c5b09197154a070c44f8ce481ef2af456589fd15a62a2487b8d6119c9033638b8127021901d605b859d030a1dbc739867b07a1019e272806680a31d0c05b8361079e0f34739917d230d012e00a8391224e00d201ed00f04a100ee15f8d290cfe1f8a00dc0b70b320a74286803b0a6a00f4028901d017e40ec0fa903d0036054c0258940807b00f43b280bf16520fb401d8e7b016d00f605b850d1296166401d8535204e3f4c01e8033088a109c215822712b60b8c2c985bf0b8e07043a18ba7019a0f042148361047206ec0a3803b017e07d44a08bdd011a3abc0ae8074807b005422686ab031200f201dc069023e02fc05b8769052e14b409881f5051a00ec029804d06de146c07b800b00ea2af45088b23164a2c7404781db033901d63b483b113fa2b1404781d900e90676110819c851b01a409882970af602dc2cc829d0e86252c286835d0e5a0a340c4812d0b260dbc34383d486df02fc3b283f8851b02fc0fa876502a60fcc5ae828d173a05248788afa86bb0dbc1b081368263005403487431296143405f80b70eca06140998cf5025604c4140835d0e5a0db424583f996520fb61d88ad086bb16644a583f322550a5e2cc850d016e14c402a8297030a33d421383ec852f1664286853100aa02dc1ae80690e86252c05f83ff07f2164c0c4829707e644c21ffc1f50eca2d745b1828d0aea2ec21fcc483185d0fce00a863e851b0a345b1435d802a16642e3898d05c61d344a5850d0a6237fc02a842706b90fb600a8cbc86bb327c81b430f802a398a0dac3a71579062e21e8b1e821b148473c90f6819f33941108cf9113d0336369877e817f005405b8cb91b7102de3b38ce9016e1d9c3b28b0d19d246243b38765161a01943b38b0f160e33a43a18fed1ce616ac35088d3033621943ca8b9101e902de58480698b7e3fb2033c43d176d01962cd8f4080c711147484025802a04bc8054023821a054a00bc1b517a1005600b83f3004a00540338387040e15fc8088f78802b018c0128381002a16ac72683ff040e0e1c2c081330045018e00a85ab019e0fe46e44025804a018c00a85ab004a01a403289970e8e144c2b64063a19e265a013c6552251009605b8025017e03340328063004e01ac004813303e6167c3b787610eba1c8c82086530e8a38d410c835d07e626d44d0830f1361009e1f980b7004a033405f857f004e39ec09990d4804f00942bf80150b5602dc01185a707ee1dbc013900c804700542d580cd0046062a05bc0250a720fcc0118017019e02dc3ae83ed0e4607b409b8bd6804b00941f9806718ba10244c889510a0a052420a899107e60194011801703da04e446f8e7b0246258c5cb83dd04d1102629c85811c6a266a033c06700ca250c1d3839712a10096012856f186900962b783f30046005c3b0875d0e4a0fb40f68409070604e42cf8441004a38ba220c3f30ade1d8420fc29f082510261f9856f07da07b420f43ed87e61d7439287611d0a0fb474c88f487db0fcc1c18419053e10243b6859f07d9108e0b28d3086d70dac8a58d36861f44a44d34097861e025a210c41d0881107e03280630046005c09b8008882f1a54704418b83161df2206c1331fea1cac2994025802e009447c823488130fcc00b80250ede1064177823487ff01a4032898a834f069c7f443fd8e562f5a1fdc599204106a605281a881a3027c06843f980d2019c032828f20350fde09990311f810fd6398898287e725dc1f98c5d1ad90fce4a883ab12ed02de2bf80b7019d0fb601180171d4a04e2138c2711839)) (q (ReplayFast.packedGroup 6 0x6be1d88a4080d3098403481df050e0bc4034c0150e8601a40ce81c104de098418c82530f0216ac0d78fdf03560932137cd8904c326ec00a424d8e5e006c53789eb1afe29b20fec3b1076a29020dac2f1036a2bb20f1c5cb1fd9077e5768ab3075e29420ebc34b1ce9070600a8117033906ee02b828a835f00ec14281ba82971b246db4015833a0054053c743014d0106090804081570d1419a80d8810345bc3bf40159c6a00540ce856f02960204592897b14221d0c2bf8b2303b602ac1f38249157a0d840a38e7b221600443348529025a06ba055c72f003607f2040c14b0ade00540ce801b01561cbc3a1857b0afe051c32981c107c602040ef8e810f0a16ac4e882f110e20d847268e7b043214a44cf860e81030eac1d88af501022b2a0e0c3ab076228244fe808186ce020483e41af87821cb2055c14b033a1d0c1d88acd07560ed41b08e7b15ee29c48858529015636da0a5c56f002a067400d81bb0afe052c5928a1116461cbc0ed81fc829706742bf8015037615bc00d814b0e5e06bc12681fd16c906be00a81af0e5e06ec00d81c103be07f20e0c72f028e194c00d83ab07620ed457a8acb14de3ffc0e08aa4835f1cbc0a386530376006c50f83ab07620ed450489fd13ce3ffc0e089f28297051c329819d0afe00540dd81af00362db450d8b610296077c1d883b5159a29c41af8fff154e0c8c0e08ba9053208ea0e0c9271af106ee50681c1160506be00a81af033906ce31a8398835f15fc0fa4195818a03540f8416d87e61a4200ac0150e860674053c94b014d005e0d98165002e1e8c248849717a5058e1d98dc0827f170c3c04131835e290207bc3d907ca2a4a00ac19d027e00543c48aed198e06d200ac19d027e01a41408fa30262005434f826f15fa0e8c6638ad2802b04c40ce813f0e86005407b4131833a04fc03482811d1e04c40b1816d1b2e1cbc1ff416d827e331c0ce4163833a04fc6638d98826301a40ce813f0e8600546cc8e35076215bc7d1869705021d0c5628acb15a207942fd8dd310c2221c1bd8130802b0d840998015203d04fe0b189390e86067400d81950e5e01a41308b0312f62cac55e8b2306b2075c54b8221074e0ecc71a81471d1e2bb452e8653164205c459385f9034206ec020886b0a0605b4442813f0ade378c5948b1d12c20ef20ebc19504c22cac0348b2302c62af44ba897916061cbc49c819d00360b4470b8fa30d2e3a3c58e8b29164234342ba8793117a22e47448861113e21bc0eb81e30b5616b41be89031fde3a7435082b71b7909860b180f707623b2c0b18069159607942208a89128e06740ca842904c21cbc49c87430036378c56283b5028e29043298171159e14344b083bd15a20ad435185fd126633921dec6ab09061a540c183f3077911060ca80690e5e058c49c819d1c2e3a3c1ffc3b100362b2c5628cc507fd10a60b182f1876204c2130c3b1156d06be1108a32832b033c0b1c19d0b4e04cc896876f032a052c3978fed0b5632cc2c485330a6a15bc21c82f1035e2e440b141af8266169c299856f003606bc5958b1d12422c8a0d7c1330b4e14cc2b7801b1d060eac57a41638076385c34b816307ae2cac58e8b231652066c43189d482c72c3c5868b071612058c4ea88631ba5052e0a58b24832b04cc2d3857f04e610340ca850f00ae113425184a704c216240d744099552088456743ff83ca378a1f6cc2f05c50a9e1558f75054d00ee01d8b0307c22a4a00ac9110266169c70b82310456362c00a42f18266169c29a891105e2111c161838287ab00741c243b987ce0fa45444015802a0ee20c9c01503250f4600a90fc872700541c94391802a0e42197c015065d0c9600a83248483005412040e5802a039208cc01502310f0600a8d50874b005471f4129802a04a21b7c0151d6d0db600a912286bb005466b42e1802a443a16bc01505ad0b6600a90688593005485542c3802a4022160c0151ad50afe00a82d8853b00548444297802a3f32146c0151ccd036600a80d8806b005401a428b802a3812143ca5d074a2af2137d0510cf639ca12ed0cd04a341fc1cd4249982228441f48a9684730f7c75342278b023a120e7ce430ca107061eb83dd142106ee2fc873d1cb106760348fed0b8e36ea0c4c3b1158d052e1d58af682630eac559412787b60f64544410d87b22592085cb2b01ef0ec456940cf9b322c9205bc0b721690336437871b0c1d027e34e809f05f102fe3ca890f0ddd02de1708874814f00540e7408f9a122d3203ac01523050146116833b070e0abc01eceb9083100ee1ed83d7152d006e3b1801b0eca2de401e803b0093166481c403d80361d8c3b28b79007600f42cd9038807b006c3b18b5716de112401e801b0ec62d2421e876516f202dc2ce8a210092161c03a82c1187e0172024c01b0ec61674510876516f202dc38c876920fa0f4456a82c1024e2abc16490ca807b1d943b1801b16f240e401dc763003600ec286876516f226e405b803d201e1aac0c4917d009202fc1f9804d01d5012600a8049088e146a01ec0150ec6006c01d859916f61d945bc89b9016e2d2401e8b6709ee1394028808f030a33d46c88489091630bc2bd836d08a6052a047c01b0ec62d2401d85990a1a1d945bc80b722fa2884557808f172602a44ad804d0a69014601e84f700361d8c5a48b7b16ce) (ReplayFast.packedGroup 6 0x687680150dae099c000916b0662057c01b817302ca02ec182841f040e0e1c1ea85810bca002c20982cd0bd61a7c252829901c100de20080010662057c876916b002a1b5c1338373083e081c77a838707aa16042ef85e5060a3de420982cd0bd61a7c251849f094a00dc14c848f0125000687680150dae099c000833102be02ec0b9816512620c1420f8207070e0f542c0800b1ef2104c16681fd003e00dc0268335053211bc05780e182ce349c6978097190502be2e7840106e6179c0f4876f01b21a7c25a848f107634fc69c84411aa90006000841f040d000687680150dae099c3ab80010b020cc40fe815f083e3bd41c383d5060a24c400584d508260b3400f804d066a0a64237841522fe0e1c2e7840106e607a42f385e11f5203643b78d1909ce01f425a869f091e02bc07080e309d2211c421880310d20edc159836b188630f48b18c2481c3308c16d8c40815f30ec16d8c1e800343b400a86d704ce10042248e6b00aa113c2478031084e160419884a10272173c0fe815f01420c141c38109053e134c1c6800101c2038c3db87f6812713ac0498803076e2fdc0b0838f180d024e3d28833015e137c0a6816101262fa416d8bec829b3034607841d029913ae61d8c510cda3132273cbc7179211045e744e38fde311a26fcbc102c22f1226ac13906ca044c734415da242163a070c00109aa05745f680e117dd015602a8057070d13565ef80e117c100065e0815d0001134e62d8c570cda3102267cebf1c7204d41c3419d900e067405044918a5a086e222821a861f16942488e910a66111409680eb81d60c3a266cedb1dbe0e1a265c0d7018a394c4544497917639541c08d1b070d096624880a31c9a39ec1178229025a14ac29684970ede1a7c12c847f0b1a12ac19480a084af30e41b08e7b0632095a264c4151fda104c07f8f30898f1ca421b43198e52180418c44c595f2195457b44c38bce1dba15acb15056a2ac2260c6ad16f50fa65bd8b5515fa2c3c1e28aac84d3175c37941fb87020e0c02981fa81771d2405d4259893e096417142578a521cb2066c73107d2087412b80cd04d10cc619d80ed21fe08b41988f78897f236c5bc44bd8246195425dc5f90659060e0c180348973005456a4405880a1bba235c089010a0be216ccfad08d5086e0758382801f086c16c800e896f3f7c09983bf07ed12ce5b98d63043a2a1a257c22d067f1a6c19f82f4895b048c09289fc87ff067c2c741a9862a09920abc15720b644d406081cb03510bd617a82fb1c061dd2075c72b01d50f962cb83fe83af1a640eb41c387ca070a221c3db088510362d3840c865f244419743498eda0d22180c59b060100be018802e895300545b7405f80be1e32108c59b042112861af8c128483144c120449d8eca36f224dc299234511061358804860b44d48848154814703b409a90ff0676127418280a311121102198c04d008e0c9c15240a3867603b41168fdf026a0c141938eab01450b3e3a8872909360b0a04ec69d045a03b48858363013e3de404e82fb059e0be204fc09f01a20b3e19882ce893b08b479e8889060b442c11682a51dc238e449480c306090e8e39487250e5610dc491865082830dec24680d502820e8a220c22d088224a21e8c6d507a10c6630183188937119c3284499894e3efa24bc28505820e1a075c363050a03ac16144938d4a24ea12ac25506a512463958511090f143c187447b949a0f6452d4479995637e2136d0f504da1f12176c2ed20a9115622a89ed07b627e2239c851107d061e0c3859284c7098c15643d78ece1d9452c43bd87ae0ef21f1c3e313ca0f844f1446b82820e0a234c45f045e08a422e44658302144c78b87c488c31cac1b2856488bf0e041c3812f05851176161802507050ffe0f483fe879b0d847268fe30799116e1c0838308b3041c36c43d586c60f5222ac3e907ba2a12143c5ab050d07460e885cc88970b0c18cc2850705046e28585990b1a164c18c85c902350ee61dc89f307ca27f21f1c3e907c628c2223c5970535110e1f483e513f10f5e1eb83e11529110677082ae840b081412f4429862e0ab21d0cfc9027102063a780810efe0c741d0440781a603041a843ff8b8217c21f8c767162d0fae8518412827f1d3c09f43bd95320f6c58242f1880e17620dcc1b905e20f741f48a90875f00cc00f8234874b41fc1cb43a38efa13541bd41818a26060210ac2150d190d2e1a583e507b228ba1bec1e708290dee28685990536043c2c943598a2617247eb434b947a0f6c51643298182360a18cc50d0e590afe00f82be850b04d4142425d86ce0972178c3e303710b4679c9004856f0f8c473428788ea0b8a142c12d00690a06282826884df16f42c682eb11fe121424487fe84c30c2c2b6423984723322126c515074907f60f7819d868a10620afc361070208bc093c3cf1cf6043c09c408f811e2cea05fc6a5017d03de36686cf01b1029e0538aed014e057c58140a786520fac1f88afe802b0674053801481df14ac1c1406981ee049c55b40158e8600540ce806903fa274436180ef049a3a3c1b387430a1a2e9c3048d76849b0d9c8c041fd836a067400a80690b3223e43a189bb06c2094c1c041e38e5e42a20e0c529206501a60ce874304c201a40f181c104a6077c742835f0af640540968d7683bf07f455e83b314b9)))) (q (q (q (ReplayFast.packedGroup 6 0x105202bc7290e5610dc33c896880931d6c0778760802700040518049014602b402e80570025017600082c5015a015c051869700ba0c6c81341938eb61d84392852d070502b616280a30002094c182821904061d6c3b08e6f2316051c14484f70e4a0e0c09a852b1fa61dbc11a8dd50152064c1b580170cf202b4104858b075a0c44519892f13cd0c461d6835d14da16bc53c40ad882a3ea4056834c858b094c188800101460b14334435d95ea0eb453742c5851217fc716857f075e132c1628415082603fc7c343118002028c34b8c20861f139457a401390b208d46ea801280bb000409686970456410c188836d08a20fcc02e837a84a700040518e871d0a14ac7e980ba8147028c1c3800104a60ab629682068283125c20940a38282274c05141458cce0ab2051c0a302820004129814510b10506051836f066200040a0825306ba167c1c7830f1cb50e3e1ae8e2f04050dbe00080a30282094c742835d8b3e14b474383310922396a129c00104a640d2198cc390e81094e0a0857f00010506051800102823bd41c08e4d070e0d8c3a081350896094c213837a84a705040008253206a00041c3852b136e0b463b782778e06104a129c141040e05040008387014614ac3b782530d3d096614182770845094e0a080011c9a0e041b18387026a028c77a87410602112a0a0c25913a60964051800102821d7439283af028a0e0c09a844d2069050612c80a30002094c3ad8725070604d41d782351baa00ac0a2835d0281094e05180010eae094a12cc25905a200043b08e851c6a0cc414f893108320c3c05683ec866319a43b0425981460004198822f0452104c14f875b21c2051c392893104b20e0c225852b0ede0c0434f433185a2086433490e1028e0dac1d6833086d72be457f8af7004e2bf21abc0bd01920d42168c0a3000243b43a282528147000405182d1111a0d5c33489b686af0b44103841305a20e041b18ef50002028c72a8333070e04d43948725111a14b41ab808b1c86112c4b483d107450d5e1688001070e39341bd4347839e1042198ca7114f229cc0138a7680fb01f425f431b8eb61dbc077c72501dd0c46297844519b60a12168c41300020bbc6104193802a064a000c00108250ace619816917d5025e159817902ca35946b8809719210ace0bc81651a810a46224844f084e1a5467780310c0a1a3c18d82c7027239ea000c001068a0a441c08e4d0e560d941038581082a179c798815c8523000414f822f068a1d6c3b088ef0e461c941c18139021e10542f38f310b1d064e5a48b471686009c5a0416d89f613441b780cb02d9014e8438690806f122c21b40018002014c44682b28003064c148800100a61a4c01b820683270a441ea805300021a4c7f484190702393437e908503250a4620982d100a600043498343006e0a42168c05300021a4c7f484190dfa116473d83832106064e394868a80a7014c1ea8ef50002081c4db83811c9a0e1c2c087291ef2006433484150bce07bc0f48fd301ee05fc7218413210a1a420bfc9691caa104a029c17f00020d8473d80530272043c8c683d28007000c345417f82fe064a0cec31b058d064e00087610eb61c941c18053082a160409c85e71fa6041a0bfc4150826000484186690e8a05fc3ae80ff0b021d5c2f3839f1fa622ec7c386690bfe25a4721869080133ae41c34001833a00241038009000216042f381e90bc2064c1c040018012000420c87030ede081c2cb85808013000400482d11dbd0026004819d833a00043ad872513a6116a0cec88d00010026004841283271cac7d6858e80130674000834706861c0c0bf803708b20022002ce5303260014183c48d0b290a46148875c833b06740bf8940833b0004802837f1fd2116a070c0e1071e0e2c6ab40e1a09a3732000c0e100020c1c3b0875b0e461c941c08383045e04e4087819d08290c1e07085810ec1038618383110702081c72683870e560382188c3070b02081a183c41f00010ace3ad82918e4a116a000c00114ea0eb457d874902fe0e7a144c8bb082508fe018801f027107f67bc8386839f030c06981f282ff0c141af81fa807b00f4326416781fe07cc0698350807b3e84725817e8003000401e87610eb61c8c39283810706014c4778139021e059c20c819d8bce0d5a0b3c7610eb61c941c088ef0706014c09c84150bce1dbc1778106829b0a2414182771b6900f601e820707021cac1c38e4d0b02038620a80af8bce17847d4858e807b00f42094093a2f204e201ec03d0e8a1d742c080010126105407f85e71f023e1a049cec50e8a1d742c0841501fe17ac2f3876f05de0d4422d869f062a1ca41bf83bf039e12aa028c973216900f60008668806f130c2c0400180021d6c3928381070600dc715803c806f43b400a807d08020004028875b0e4a0e041178383033a438449886d704ce23bc0af8305027207f48398031021e11bc2098335052200dc0b28d1d1a9a35143f78d5c806f005403e87610dae00dc5ff85eb02c2305a03ecdfb098100de3ad8725070241cc3b080150dae10548bf807d0b9e10041b985e70bc207a468c876f01b21a7c25a848f006e024c07184e9108e210c769880310d20edc057878f060e08fc5ea8c42815f30dc1888c28812730c460284e3188100de5e48bcf17861fbc5e5400180020a841c380471ef1) (ReplayFast.packedGroup 6 0x7c0008e4d03720e041b187290e4a1cac08881f50006030c06080c502a2084427b8105063e43b4132846d055615b432985ab0036029c1128259116e381c136400383720844001825301ee095406b846d0ada16ac00d80a70016089445b8e0704da2bb457a827b855a273c578426d87562264596425586a6465207bc0f70cca192412a82ae84a7034c06a85c906a6094c2b6400382a241c47c780d3207e0b1c1a9876d055e0a9400186350d15094e07f846c846b0e041c38e4d06c6079c14242139b4636cc3748dac8413356c0b08db080a711c482e805283cf122c1bd41d58e52069c16141bb8602166c6818034834f12047c6417f8c0a1a42074ccdd0b1d02ee2448fb881631d9c58c404f9d7e38e40238386800b0bcc17d86970425000600280011c56002420c400580020e1c75c841900023e741c34001800a013c74380010176069c47c4001809e3a1c08f8ef5043200043aa8005225a0d7c07480bb1ffe3d9c058808b1f4a40ac870856f0cd225244c789a5132a329c4d740b1809e0d7c000800501763ffc058888f028319a487040bb8176013a077cb6b16e22ddc7648b78809f0004867804f111a013c00280011cfa385c27b844901de42b400bc08b010a005c4c740ef800a000473e804f1c2e11246b780b11fba00cc018801f0cd20f04233817f218e135c20a81e705c2104a058c45f045608c422e404f882600046b7804f000a023e3818d28809f05040028001009e0e0c097808f046a1d1c2898e44811f000414f8d6e809f050445d80010e4a1ca41b1837f041208d407783bf009e094c04784ab2056155400b826c811f1c943ad814111761c94394836106fe0cc40dd820901de0efc1b18235009e094c23a83af04320c7c00280010ca6350c815856f0a9a15542ce90bd1f6240fc0ea817b04f6077404780b104da0d741448af716da13944aa42898c26408c43588611da2374c144426d84da29a2144caad15fa2dec44d8b0e84f709ec57b8b6b09522d3c58583c5154d09ee0818289155609ec5574289844a0a2402880b70d4a2c42144c01b161a2bec5bc83db0f2e226a13dc6a500a102c60ba808f04da10f45b08b6d09ca02c2136c3ad15dd023e04780b084c325c45a64253800a1d6c33489691f0e07ac85e42098e4a0a7c3ad41bb800a00041fb84b700aa028c2268427066a0d1416b4141800a0e1c1c0872502821d6c3819052828300141c087250e560e1c097833100021d6c0dd81410cd20b4416741bb800a0004198845f066a0d140dd842d05ad06ee00283810e4a00041988387068a0cd4395841503ce3d1406c85c50ad9040e1f48b76800b00148678000800b001413d80010e8e1d6c747902b000a040c3d4859b19ce19a40af830b138210540e7829d0825040e00282ff21da059c20940ff855e18dc15240ef81f2040a002c001000a3bd474380e906be1d5474790e1074207ec1ce862f07d500160dd80010e8e1d6c130820904a619a4000902b0a9a15243a3875b1d1e13dc07784670c6611241b08415039e104c762908302ce03fc8c782ef0009094e0dd826104da0826000902b0aaa1d1c3ad8e8f070e3de400f820908da43b431b80011c9a3a3c1c3811f205615bc129828884b3006c57e8a0915d20ab41ee902e84a713dc12c8253075a0ab657e830f15dd0a2600d817514d629544f383dd036d059e0b3841484c306ec13082ad0512104a162c139021e0f3a144c28900021d1c3ad8e8f20560b14199834105de08c422486690a260b942b685dd08290b962899071215a15440fd82cf0b2a0b0c1e8848b07450b1600087470eb619a414487470eb63a3c22d8729058a1942156c26104db00043a3841f0eb5098600087470eb606ec130866907021ca474783d502fe104c1c38e8f1ef2013400c838106ca1cac3a3831705a20f44104826d05c21a5c17c85c905ca0ab2168c7470eb60b167c380ff0829098674783871ef2007c00c83810e521cac1ea8e4d205643b42098335068a0cec16384c90e8e082406c8261091a1724156c56d20e21652130c0030eda17241304253984609ac61841bb80021d1c74781bb04370d7c0fd839a837700043a389ad1ce23a3c209834308b60cc43958365041206ec00f83af127d0826729841483770ce41a1828d08da0cf420a829d0ad9064e7a2910902a105b62968e5e82830c546c240f981ae03141a840ef8c5a154a056c4951a263442009c693236d002679c8008800300048088001002616041fb81931fbe107c2d3876f1fbe12dc17784128027081c71687610026107c33440a3922204cc10d405780ba11242288f53026610340dd85328027015c0008013014632c422440a380ba24440c98fdf0922199c47c885880bb169c2d4844880af004c00083f720221602009c76105a21674000c0010026133c266834501f101260bc816917e900de8aa816c802700dc00980a3000226dc3ad8e6f0326012411782290e461c844e69047089604b4245843720ae012a01bc0370002015c1568386806f004c051800121da015c77a83811c9a0e1c10389310e561ca41b181350a56112c2098fd3210a00dc029ce4300a5015e20f801381460004009838700ae40e4295852f2069015e00980a3136e00041c3813507020d8c3948e4d1dea081c0a0857f0a5a14ac7e9876f0cd20cc422580571c8618cc34882c7039e)) (q (ReplayFast.packedGroup 6 0xc0458469003e1c9404e846102ae109c1fb84d7000207fc0538d5722d2328475786df0ad623846d2409d8006022c234842707ee03dc876848b0dad025e3b18eee81272da45b684a915ee072459240778e8e352a036c22500361e14438829d05362da45b684a903922bda035cd8701dd018e6c38e4915ca2d4a026c73117660ad45be400b8dae01f40058dc51bba0b6c66c4049855e06a415540478e5e22f4437904b16e900f62458517086d004e34a8f8d033a1a22004c2a902a9000e01e804f00da004c00181fd05421d82001c003007a002402780fd0172004e01e804f00da011c0fe822d007a013c060800100da011c02681fd05260a842b780fd018a030c07d80090006012486790ed0eb61c9439a83830272018c009909a80c706e436f80a70412018c2d08f4100fa36cc0b08d5c80c7029c1128471046a165c8bc85ab1d2e09d40ec8a20809b0d8409340498552054201ec0030002099c01e83611c9a39ec8858229045e43b40269169058a1d743918361049639ec08d8c390b3e0a14298841b00c610944ad806b032a05f436f8097056601dc024816901aa2ffc1c5824480ef038462f824518a5013601e83611cf6393411780030afe0b1201ec001009a02f406381f100790136049804d045a081a026c093052201dc11f80010126000c8679169040e01343ae82c10e6a027403585e902d645e204ec0a701d63bfc2cb8225014e06e447185ec8127000c049910b01da1cac057809d01d9024e00180a90bc2179c04983830e560d940ae41118396064a049c0a900ee000c87685e71f52178404989a31359024e000801d02fa099471382a5045e024a054c003013a0e0c1b290cf02aa250204ec003219e44d4000825880ef000c023807707fa0e0a03bc0470006167c096809d0a6201dc054410581aa03ae6ab8165189103560b4817917e10276395848680ef111407540478afe000e00081f5000602f4027803d804242b44a04003807a442c392875d007a03b411680471ef2007c885872b06c21c940028003013a000403b9071037a3aa406a8306808f00f48858725008e1d72054cc2f06f5011e01e910b045a1cac1b08725000a00041b2857b02aa01da01ec03d02be00f40548291008e45a400081f500d6007400081fb226a3aa4392837f08c2030407f40a9807a000c08283870706094c1178365045206ec07b80010152078400081f520e2054487a80a721da326c03e82bd1b65041601e8105008f011c1298f78820b00f400080f7009a01da07fc0d303ce03fc12a404d803a00040fd8ea906fe034c06081e7055e199412a403d8002000c0fa804d007a0d841e6811b0186133c0358361079a030c26783370222092c0a2403d809a45a4026803d026a0e0a01ec52b04ae0dfc114822f08960134000803d0cea3d543828077006205540a8824d01a6098a01ec25706fe08a4117844b006201340018105009e38ac15082930e163ff418c874505ce00f2082c0310002041403b4257838a013209ac725135902866aa81611b590136001804d1c9a39ec1e68229045e0a1406180d70516028427f825700c604d212bc52d04ae11fc09a4257895604d634f8c2082231d1412b404d809a044415087610222013c06082d9009a08a4117844b05420a2c82280c106fe14ac09a80e90a9e1df209ac9b306f50446000804d045208bc0888076822717e414d404d87021c943ae8381070e14ac026804f0e5603047d680c10af603a2026c3870002013403b410f8186099203bc1f504b10136295830b2269000e00081f50006442c11680ed0d2e1cac3928361000a044c0878f79003e013417c82fb026a01ac89a8ea900ee0354650846c826b00040fa813504b3029c108c21102e605845f842119a4605946044135863e0004108856f026a380c1558653044a09641d58235964a2c745938a11165612f458f41358b0215542a890710cca436c8d64113845a0cfc3319110821f000c88583610e560d8c0768135089608b4392800500020d94394869703ea043c089815500d500160278ee101f6030c002411380ee10b423184670419043e00180ed0d2e316207bc5810e8e26b2001c0f7000608bc11a81d5070604e4089810f0d5507561b082c30212075211ac0f7046a199c477423581ee000c1178229046a09b413d82cf058600d41c1810f079e07fc00081f5014e355c0b08dae859f00c409c82919d160e0a13dc235205509b674581fa846b000c000822f01ee08a414882190b021d1c11a826d058600d41c1810f1f9217dc1e781b9003608943c2887104f60eac14ecb25163a062c308427b80362bb457a827b151d09d66d18bab175a36b46d48d9d1d0209d214dc72f1d8d0a262368f95206e035c10a426d800208bc018813903c2094e15088ee846b16040fd85550e520b0c24590c6830f03846d28aec82db1a4c16a868881ef000c114822f089600c4145800101ee08d473d816d009e0ca42cc804a82db00c40aa8605051607d42cc848b030e012c2e684d909ba10dc677816d00d508d6018859909160a6a07bc003045208bc2258605051603dc1b08a1483cf034c0608352823741c41e740f7889603dc1c187250c0a122c08d4111889600c4082d0711f1e1df207bc1e70895000e1c08725135a08d41c38f79008e00040fa8003226a16040354003846a0e1c7bc8047009a) (ReplayFast.packedGroup 6 0x3f640d190952189000e00a800280730a548704031874a0f3a00fc8cd0fc9003e3b187670e2e2c4c0078b16802717e4314400f887a24b4864400b822a0362004d037051200cc0574005887a2cf2001c0031b02002c00280f10016000c2d18005001e08b40098009045e0004876866722d226b4101803f0e461c9439084490706029c01d88d708d210dc00f85e107fd007e2d181ad0b1617c433a82108027433c005400f838a001600283611b22000a002c0030016168c00284690056006404282c9215a244406580bd001e00040278ea5089e029c009805d00e2005a009c69f0af217ac0824005801e43b40058003219e145c7fb803b000a03b41c1869f0e4a11fc3ae8f970152178424c4005800643b400585171fee007c019800f0002168c053800500261d84116869f08fe3e5c2f086d700fa00e2002c00121da003c00590cf0006029c28b8031022a0564022910b045a1c94002803c8077011c01d4045800243b4007800b219e3fdc00180a70062145c08a81590836007c01986d70b46173c166869f091e11fc17591af08e2068c0cf82110546386c150804f01b602841c68039008a36ac23b881b108638f40b08212808b354c6a48d23011a19b41ca8a9c807300e46d9403d8dae027201cc16102e635746258ee10071003e876800b00063a940078469010e0d2485f400f8006003c1c1813300160e0475286950892433c114910b21da1814029803c807341c408881ac801f003c00190ed0e5242fc234801f06c61cac0058039045a0dfc0ea848b04e6014c22480b8807f0bb4052804500ad00e6007800321da1ca485f8469003e0d8c0058fdf228e07540298449091602e2007c0030e4a1cac007800a80270124153810f009d003e2d18de51f5616ec234842d08c9002e001800b18720d84234910b032e06142ce85170916164a005c003000201dc001806d0066003c0008003002633bc876805d0212002c01f80a3014e01f40268df50072024a01fc00f0026000c00590ed01a200040198cef00ba0fdc084804d012633bc03e800119de0fdc019805d1bea00e60818655098a0eac593400b801e004c6778003001643b405180d100fa00e42c081ff1be100e600f842719de1d1c7b38539084a00cc02e810904ce37746f68deb007e0a7c150837f1bce312c687803901ce050a01fc48f031a0dcc1338dc50402385425384a319b237bc071803f01220b6c111400b80060fdc06880130066003c677805d021243b4000804d0126027c2178003008e43b4005803ba0ae3e5a005c00101a2027c007801319de000c019805d21da194c08484630076002c10c806a801700040018047001e01f46f6805d0b52123c1c3800b01323b840d281a301fe095427f8c4b1b663bcc17e8def00b603746f9409f8002000c1fb80330026003c677805d01a20424876804d0ca6027c05483810432030c049c3bd0125030e01d806a813f11fc009405d845a027a009d0ed0026109402e800307ee0004023842f0066003c06180d1018a2c6c27b82cd009a01f401d876b1bd237bc049859d0b26202c13082ad02f60d6c1dd40d18002029a061d0ed002610c402e8003008e00cc007868902fe1a5c16390851c06030c732405d8006004c21780470cca0174116820720b23e5a04ec07d189605946ae405d8006003c00980470cca0304218801f006200b401986890eda1a5c029902b20b2012a02bc0c304c5004e02b800300260174224813301da396a009c0130152442c04e40a98e56131a009c00f086a004c001843300ae00cc05480c1018b442c1168725000a0122060c69f1a5102a600784350026000c21383f70866015c000809d221608b40768725000a02a40ff8581014e01f46f840a9890a06042ce8ea9064a0a9419381a504b1027602b869f1a52000a02bc01f006200b4019800f00061814245868902fe1db434b82c701a6035c28b804b086e173473e844880271994479400f8002000c0078047002616a465a8469084a0304658842f0dae119c02b4013800600040098077813a11a2009c003001e011c26d8033086206640098077135a199c392874507063ff43708e7f085101de16f84af02d9004e00780330332000c0098431003e011c26d800121da031436f856b041a11c4069876d0d2e1d1c052804f03f23e8405482a4808f022c2168468801f000c0238cb1001d01563c281b7138e21c428e400f80ee011c001800f002743b436b400f81820154051844f006600c42158013045a003c12380d081831a542d484b11f4a11a43028109034d01de0238003011611fc23440478006011c036d169135a1c941c1813301ed015e2ce8f970b2613740e840478006011c02b84490266411202bc3f711dd011e03b80030cca1b5c023910b045a02e47ef8448808f1994062807700060004023844900ae01748508133065e39f406081b0808f199436b8653000201dc350800307ee02e41c082190036029c01d8225012601b402387111af9031606180c50dbd03066e784531f2d02e63958729086e42fc23440af8c0a05b2054c37f036102762ce8cb480ef01dc001808b08d200cc08e855d045a135c87686d70ad61a5c17a40778006022c234842707ee007c26b800100ee055c2c0916919421b7c2b580c301a60c740fc81ff030d0136397804c80ef324c001808b08d202742138076813b))) (q (q (ReplayFast.packedGroup 6 0x2419c86fd0936085400f84890519007e0a783968013106402b803b1ce21a4c03d8009003e02542dc401f800a347c119801f007e00ec3498e7100f6002402b81cf1ca6001468f8e8f027619ac11984010e920d64289829722ba00dc5e68a32803f001402b803b1ce21d24289801e80af00ec3498cb71d09007e746801e809301b4041403f807e0122025c413010603e4785403b800a3a148708749007600c42ff80570096104c20a805f83d60e5c7c38eea809700ec1be8005009600c412d8057007610640f5824080af00ec1be808300760df40028413009703e478581eb082901260a68271183100fe13e826b0506309a01dc413000a059a01bc9f502de306a018d0e1000a19a200fc34704bd00160028003003e33444858fdd007d007e0028031216e001401889bf003e000c0b887490eba15fc00b91b500ad005e00c802d089e02f406480c70196433c64580168063007c4df80050052000c00c80c7017a07e468b81370196022c042802d09fe00c422788d9095602b407b40319296001200bc0bd003238e40648029011207dc01b8016803f001474290e1010e022c014841305320e5c7f28ee90b2900164df8031000a00ec01f8367003e01244d589d11c6a1544040401f8062001400f800301ad007e0028031007600fc00f817100062b4401f83670096230c0778ac30caa1a8c20586ef113e221c2fe82b1030a0f4a025c003016e2af4201840b159e1954749908a803f00140b883670e920f7c1bb800301fe007c593403f800624e201dc03b233200ec34b8031000a000c6948472807700c40028003047100c67ee8005000601ec0344005937e00ec01f800b007e3f7401d803f1d0a15fc870865321da01d420080030e5e001418980b501e61d8c88986a90e6e22f443c8d7d10de012a002ce850afe15bc8708653219e43b403a8003000a00c458d805f07ea01e45ae8a271591017e04f8072800b3a142bf856f21c2194c867807500f6017c20b800f07ea00140db407987ea2a8a02fc0751d0a15fc03d80e70006438432990ed082e02745508221158d00ee4df803b1fba00fa025d04b0136004a01dc0970096030401f8e850ade438432990ed012e01d40258197163600ec001872f0b52017c45e886f00f2361c8258b7080f30de42048ad115120aec569407395a22b6c56c82bb1515017e3298b1b0006099c3978389117a1e4c03c887b1192028421f843b04f21c6c389850700fa0a6c07284090ede1ddc314807300bd0286563809f8142088455040798e5e06dc6f0919316fd012e03c803f012e1674025409d9c920a6c2fc80d081370de42204097807e01e487080970826053c14c8396812b053c0e6809520350266241859b201e1644391872b04a101e6113803b807e01d401f90e100f23a3c01d8396812f104c20a8e530155020e7de8cce80c334a47ee8413013a1a7a018cfdd006100d6286837d12c200d407484450305002e8708eb104fe0cd414c8fe50015012e0c080bb0156104a01fc015007e05c44df800304ce1cbc085804b003603fc03e80fb07f222f43c9873701c225ac24e80971afa0b4c2fc887b113e23240418309038e189c37780d500c2446a046c89f1192035202bc72f0b2e03fc3b1810b0f26227c4648057011a2ca421c818b0d4a03ec15d90b112d62a5c27084751e6e03da02bc3b101aa2b3a025c65501f500ee83f8057018900d61fd850d0b322584095803508fe00ec17185931fb6026484a84aa807f00544df804b00061cbc0b88e8f01da042c00d80ff01f61954354803f01ee0f1c21c809f2161012e3a489bf0006028c07e80db0eba1d6c0b8865301f6042c07f809b15921d8c01f807101ba0f2421c80f7009627f206ec0eb1579026e3b1803f0762026c20b8b2e813704941d887630ade141403880dd087203dc508804b8a02146c2ef809b009503fe56a83b11659037606e83c881fb1d2400180db0eba15fc076c189163d036e0b889bf00061cbc07d80ed07622cac5918b2d01b62c82076cac915a62b2c0768ad481ef03dc56240fb959e0ec459340f787622c72077cae707622ce201fc72f007d03b639780da81d721ac4368e07113e035206ec0dd10e5039e3b183f081cb2abc1108ad481c716bc10740e18ec61aa485840df8b5e0bc43bc40dd90aa148a06ac6a901a9015602a87150e2e2e9430840db8ec61fea06bcb2b07be2b4a06ac405117d03465a1843d16a103162cc850d01d1030e11080a18e5e028205cc86d038630b412140b791d62b42058c753043502be053846a81530d7c1c0822b1d0e08fc07240a78056006411b40a58ec61d9c06f8b9881470da4127839880cf120c34a80668097167478b804a814322f4647829a813f1384280409d8302339c05540998b52129c622409389e20f9467b85a10d32075c384832b08fa0a32028c6a100a102463b180b0811b37848c98b36801f1c54007405d8c06017203bc753036501c62b9828080974304025400ba166168c137800a80630d9c8288d3d006101b60e5839680d7115422183e706a901761b4821680b70da412f405783a61df2029c9ff22022ae2027c10d156d01362ba8c9680931d3c12e4047810a02f47bb40458aae0e7201fc43d2325004600883810456112a01ec321016d00e62bf8e848007000c3a4835f073200e477a403b8b520e4423f8fcb1f2e) (ReplayFast.packedGroup 6 0x1a3401b808b003200b42278085095646d40314025804a002405e8005018e3a7c2ce876d03e602bc1ab8410804b3a142c080239296002200ec009000a23f2004c749000a0024867875d0afe008c1af80250039008e011805f0e9200243ad802f00461d742bf8033008200142cb88f9046604ec0788449076600dc2568ac5087a3412017c02300be00243a4875d0eb6001433480230b2e194c2bf856f00f600440178fd31c6e4044018403387662b1a018c03107662b444fe85fb02460cb45624031806a1cbc1d98add00a60112017c0090e921d743ad80050cd2004403d80230ca615fc8679011001f003c1d989fc801f00c41d98ad30ade003c0178ad1006e2a2401e8ab6801f048c00780cd151100c601a83b301ce00cc0358a8b15ba0b2c7248ad1005e05da011c0090b2e008c47c80050e920024867875d0afe1d6c0118661003a01cc3a490cf0eba15fc3ad8661003a194c03d803100833a943818eb0806315bc4f38031087205d41748093005e04c453a847500a100c60188123009e149a017c301005d00c65218a7b14ae28dc4f485f904420102011c74900121d6c3ae857f000a19a4011835f004b00947438031025e3bd4094822b072500be04c85df00cd008e0028073004600243a4875d0eb600142cb86530afe433c03d8fd31c6e05d4224805506fa07b4758802f17ba054c1e5405582ea01541eb89e7148229b41f3807080ab290c52b8a7d07b23782011c009000a01cc00287490eba1d6c33486530afe15bc867807b0022008c808834b026208cc09d80a513ce01c453640238696290c51b80e70442030c6c38055024229f40ba81dd13d100761af801d1d0e008c1158ef4809f214c43880591496090c51d402586be009201ac3b315b500ce10f919a80631d243ae857f01610096012845a8023433c09f8056801300240088033044e013c00480330022089c0188ef5045608c474381190069016e1da8b2a809f1a6c69480a8806b02c4094902880670174004888d000a077c008800900ea001487086531d0a15bc03d8033076612e4569807b1d0a15bc8708653006a2b1c027805b087a385c562405ba0463f84022c49315a100d63b1872f0f0a2b1c01a843d158a1a7405f806515a100d64e3871b03c500ce5378a4114f229dc03b87630e5e1e4c456886110aa00cc5358ab517ce140c21c837102e900ce3b1872f006900460048005008a0d7c74380110066016c1af874921c23a3c330802280b70114896800906be00447438033000a0afc3a4866911da008a022c0150012045c0048005008a016c03683b3076a2b0a036ca4f14cd016e0048045000a01b402f874911a60014747872f00b629041ef8a5c80b71d8c45688b700fa219c7038a3f01be2912022c05b000a43843298e850ade1d24747825d037e011202dc00521c2194c742856f0e923a3c12e804500b60ecc56a405b800a43843298e850ade1d24747825d008a016c1d98aca80b7001487086531d0a15bc3a48e8f04ba011403c805b0766013c56485a70e7216bc7e98e1115a1016e747872f00b60ecc5644079843e09f461086970d3a2b4466585fb0d4a19c41438268808b3a3c397804515062a0453f847b00b5011653c8a410e5e308434b804500ef0f6452a405b8ec63a544be40458ec600d63c9849314e900761af8025003a0e140838399040a0e6c0698152804b0d7c0414009806a002403c807700fe020403c800500b61d243ae858106be116c1af87491dea3a1c1d7812f004a3cac105804480b7002401a807900ee01fc3a4875d0ade0014397912d1d1e016c1da801b165a2c841248c9d1421016e870866106be052c02d8205047501fe0028a6f0e921d742b790e10cc2194c002807f14ba023c00d811314e5023e87086610ca60f8c1f08e87196228dc51d811f097628d202ac72f00aa039c724407f8e921d742b790e10cc2194c002872f225a3a3c03f8015003629e44f38a6d0b5e0ada02dc05b202901fe747800514ca279452f904b10e6219c026801514cd01de03c800900ee01fc04083b516560d7c3a480050cb2006c58f8a970aee033450880839dea3a1c0978f2b073101fe03c8009002a0014537872f14ba079400d8a7714f228cc1f091130f0a20643f39103112e0fbc52a4077802a0014004803500f201fc03b8081876a2c8a03bc00500fe44b40fa834f076a44b41af872f003609245958a11165a2a5c32c832103b6040411e8e0f1b4e0b2c14d8b27163a0ac403b8b290bee41b203fc0150e5e44b41f18a5d13d6006c53b8a791466279c8d083231032383c20782b107de3f9c52a40798012017603c83b500ba01e203ec3b114b901e60028073835e2972036c06d076a0ecc55f406d948e0ec45304069876a0ecc4fd405f876a01761d98abc80b70d7c3a4875d0b02008c0e08e8d073100d610c80091dea001425983b50261007600e802387360e6403f802280130004870800900b6003604784128013105402d8009000a00d48708e850cd207ac1be87491a521a7c67380d904b6104c006805e806b3a142c090e1000a19a402d8e8f001227741198413211e01742d380751a5200d434f405b800a00ee209803b0829015e8708db70c6a020a01dc749039e394c2dc82b9080e0e6c1cb8e7100b5002601d86931a52002201bc21d043e2a22004c03b0d264384738807b00ae)) (q (ReplayFast.packedGroup 5 0x440a4800915963ac44fe899911d22b1a004c04300022b3c35486ed0bf225142ba804d01ea332c00485af1ace038c4fe84210a8e232c22b81dd103a142443d90990015006625c8acf0d5200145598013113a1bbc18f886b03420864376801b219e2b2c665801905ba2a2434e82f4801b000c00b8001000a0ecc1d38a5121da2be400a8af715fe3f740068026800f001400b87611cde1d6c2b787230e8e0044003801d1192233c4278867074e007c10190f315e1007e0a38005074e2bfc4778af50b5e01340cd8a0915de385c2d38a8f098a02e457b401d800e000c00b875b0e8e004473781470002001400d83b3074e2bfc57c8a511ace2bd47ee9011040628241dc807115e1001e0018001002e2b34000800515660eb4520814715aa39bc56786a90caa004c435889d03421bbc10c831f055e4494770800705e62a22001c005000606d2009c6a90e76381c43b8013117d006639d88bd1afa21ec009c38b0025000e0028019000606ac52840198756001400181ab14b9005e00b80010031005e00c8003002d00665698005074e2bf200bc05b14ed004600b80111591005e00283a715e50046002800314da000459083a915e5003e3978010801b2acc1108a8e801315c42d785050606151c46488cf109e219c0ad8e6c800b002400289a48013002400180051b120004004c009000a003a004c009002d002e39e8dfb0c5100267ee800d219e002c004801d001a39c420a81e903de012a005c009003a00240a090e104ee003420a84c31d09002600690cf0016007c00280090e9226fc3ad81710032008432984a9000a0dd423c87630f26008c560808d15c100866c68b3080170034867800d000a008400583c28043007c01040238ec62712010c00d00ea0014742807b0ade02440058a23169e0fd45ad401f8072003200ec0050619006656f83b11665005e00280ce80231ccc566400d800a033c002800d21da003e53883b3159900360078011001a4382008c00f137e00ea007c1410826003c8708299003e0cd41a284150b720904030400fa1c2104c14c804908290026398873315ad001600480c700521d24002835f001e433c6bb400f9d0e000406380bd03f20082002c01d00be002400c90cf018e00a40a980c9011600ac002807b2166003c738825f051e111a007c00900321d243ae857f000a42cc03d90cf0ade1d6c00e91b5002e19a40088597001e38dc0184019803a001400480a7017a006403780c7010a00a40438023027a00940fc804700d2063c1418190804b002400c8023003a001405380bd00de032404580890056438403d802505ee02cc738890b04be00fc38186fd0e0e) (ReplayFast.packedGroup 2 0x240018001000a001c0b189d314a100260018001074e0eb400389d31481001e0018001000a003400390ed1bad001e001800d000e005c33480010ca60054566800f000212e456786a9000a2acc009889d0dde0c7c43583c90872068442f884d0032))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29037 : (runProg 6 (evenMask 217) (s29037,get4 s29037 0) p29037).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 10] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [57] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6679 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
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
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h36 h46 h54 h64 h76 h94 h95 h100 h109 h114 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s29037 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z4946 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z6764,Z1606,Z1606⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3799,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z983,Z5175,Z983,Z983⟩,⟨Z1903,Z6901,Z1903,Z1903⟩,Z2757⟩,⟨⟨(R u71 Z369 71),(R Z4167 u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1135 7),(R Z5458 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2082 u100 100),Z7083,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z2916⟩,⟨⟨(R u109 Z629 109),Z4443,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6029,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨(R (R Z2290 u76 76) u100 100),Z7314,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z882,(R (R Z5001 u36 36) u100 100),Z882,Z882⟩,⟨(R u1 Z1672 1),Z6800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2629⟩,⟨⟨Z294,Z3828,Z294,Z294⟩,⟨Z1012,(R (R Z5248 u36 36) u100 100),Z1012,Z1012⟩,⟨Z1956,Z6931,Z1956,Z1956⟩,Z2825⟩,⟨⟨(R u12 Z452 12),Z4212,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1195,(R (R Z5589 u36 36) u100 100),Z1195,Z1195⟩,⟨(R Z2159 u46 46),Z7190,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2955 121)⟩,⟨⟨Z680,(R (R (R Z4490 u36 36) u100 100) u114 114),Z680,Z680⟩,⟨(R Z1393 u95 95),Z6215,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2388 126),Z7428,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3679,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z932,(R (R Z5076 u36 36) u100 100),Z932,Z932⟩,⟨(R Z1734 u36 36),Z6824,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2657⟩,⟨⟨(R u71 Z320 71),Z3878,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1058,(R Z5346 u114 114),Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z6965,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2855⟩,⟨⟨(R Z492 u76 76),Z4260,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1222,(R (R (R Z5657 u36 36) u100 100) u114 114),Z1222,Z1222⟩,⟨Z2200,Z7223,Z2200,Z2200⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z720 7),Z4540,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1459,Z6714,Z1459,Z1459⟩,⟨(R u109 Z2431 109),Z7516,(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3759,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z967,Z5120,Z967,Z967⟩,⟨Z1791,Z6884,Z1791,Z1791⟩,(R u124 Z2697 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z4076 u36 36) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1098 u54 54),(R Z5403 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2030,Z7024,Z2030,Z2030⟩,Z2877⟩,⟨⟨(R u28 (R u12 Z552 12) 28),Z4371,(R u28 (R u12 Z552 12) 28),(R u28 (R u12 Z552 12) 28)⟩,⟨(R u121 Z1268 121),(R (R (R Z5687 u36 36) u100 100) u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2234,Z7267,Z2234,Z2234⟩,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u12 Z775 12),Z4719,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u62 Z1515 62),Z6737,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2487,Z7673,Z2487,Z2487⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3594,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R (R Z4954 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1614,(R Z6784 u95 95),Z1614,Z1614⟩,(R Z2556 u114 114)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3805,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u28 Z987 28),(R (R Z5196 u36 36) u100 100),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u109 Z1911 109),Z6906,(R u109 Z1911 109),(R u109 Z1911 109)⟩,(R Z2766 u125 125)⟩,⟨⟨(R u1 Z389 1),Z4187,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1143 7),(R (R Z5525 u36 36) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),Z7101,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R Z2928 u128 128)⟩,⟨⟨(R u109 Z644 109),Z4467,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1341,Z6043,Z1341,Z1341⟩,⟨(R u109 Z2334 109),Z7335,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z892,Z5018,Z892,Z892⟩,⟨(R u65 Z1694 65),(R Z6809 u95 95),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2635⟩,⟨⟨Z298,Z3833,Z298,Z298⟩,⟨Z1019,(R (R Z5253 u36 36) u100 100),Z1019,Z1019⟩,⟨Z1971,(R Z6937 u95 95),Z1971,Z1971⟩,Z2830⟩,⟨⟨Z472,Z4220,Z472,Z472⟩,⟨Z1205,(R (R Z5594 u36 36) u100 100),Z1205,Z1205⟩,⟨Z2166,Z7197,Z2166,Z2166⟩,(R u121 Z2962 121)⟩,⟨⟨(R Z699 u94 94),(R (R Z4495 u36 36) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1399 28),Z6305,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2394 126),(R Z7454 u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3694,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z941,(R Z5082 u114 114),Z941,Z941⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6852 u95 95),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,Z2661⟩,⟨⟨(R u71 Z325 71),Z3882,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1072,(R (R Z5354 u36 36) u100 100),Z1072,Z1072⟩,⟨(R u7 Z1997 7),Z6977,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2860⟩,⟨⟨(R u12 Z503 12),Z4272,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1227,(R (R Z5662 u36 36) u100 100),Z1227,Z1227⟩,⟨Z2217,(R Z7229 u95 95),Z2217,Z2217⟩,(R u124 (R u121 Z3048 121) 124)⟩,⟨⟨(R u71 Z733 71),(R Z4567 u114 114),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1472,Z6718,Z1472,Z1472⟩,⟨(R u109 Z2440 109),Z7585,(R u109 Z2440 109),(R u109 Z2440 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3763,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R Z5127 u36 36) u100 100),Z971,Z971⟩,⟨Z1808,Z6888,Z1808,Z1808⟩,(R (R Z2715 u100 100) u114 114)⟩,⟨⟨(R u7 Z341 7),Z4095,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,(R (R Z5419 u36 36) u100 100),Z1103,Z1103⟩,⟨(R Z2052 u36 36),Z7038,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z2888⟩,⟨⟨(R u28 (R u12 Z556 12) 28),Z4395,(R u28 (R u12 Z556 12) 28),(R u28 (R u12 Z556 12) 28)⟩,⟨(R u121 Z1276 121),(R (R (R Z5693 u36 36) u100 100) u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z7278,Z2239,Z2239⟩,(R u62 Z3183 62)⟩,⟨⟨Z794,Z4911,Z794,Z794⟩,⟨(R u62 Z1520 62),Z6750,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2495,(R Z7775 u95 95),Z2495,Z2495⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4979 u36 36) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1653 u92 92) u94 94) u95 95),Z6788,(R (R (R Z1653 u92 92) u94 94) u95 95),(R (R (R Z1653 u92 92) u94 94) u95 95)⟩,(R Z2585 u54 54)⟩,⟨⟨Z269,Z3818,Z269,Z269⟩,⟨Z997,Z5222,Z997,Z997⟩,⟨Z1925,Z6913,Z1925,Z1925⟩,(R Z2771 u125 125)⟩,⟨⟨(R u65 Z421 65),Z4200,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R (R Z5531 u36 36) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2119 121),Z7146,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2939 57)⟩,⟨⟨Z654,(R (R Z4474 u36 36) u100 100),Z654,Z654⟩,⟨Z1358,Z6079,Z1358,Z1358⟩,⟨(R (R u109 Z2345 109) u125 125),Z7377,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5060,Z907,Z907⟩,⟨(R u65 Z1701 65),Z6813,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2644⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1023,(R Z5271 u114 114),Z1023,Z1023⟩,⟨Z1975,Z6948,Z1975,Z1975⟩,Z2839⟩,⟨⟨Z484,Z4236,Z484,Z484⟩,⟨Z1209,(R Z5611 u114 114),Z1209,Z1209⟩,⟨(R Z2183 u122 122),Z7202,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R Z704 u94 94),(R (R Z4502 u36 36) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 (R u12 Z1406 12) 28),Z6335,(R u28 (R u12 Z1406 12) 28),(R u28 (R u12 Z1406 12) 28)⟩,⟨Z2408,(R Z7459 u95 95),Z2408,Z2408⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3710,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z947,(R (R Z5090 u36 36) u100 100),Z947,Z947⟩,⟨(R Z1763 u114 114),Z6862,(R Z1763 u114 114),(R Z1763 u114 114)⟩,Z2665⟩,⟨⟨(R u71 Z329 71),(R (R Z3927 u36 36) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1076,(R (R Z5359 u36 36) u100 100),Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z6986,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2865⟩,⟨⟨(R Z540 u76 76),(R (R Z4322 u36 36) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1231,(R (R Z5667 u36 36) u100 100),Z1231,Z1231⟩,⟨Z2222,(R Z7257 u95 95),Z2222,Z2222⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z746 71),Z4588,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z6723,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2459,(R Z7604 u95 95),Z2459,Z2459⟩,Z3501⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3780,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u28 Z975 28),(R (R (R Z5132 u36 36) u100 100) u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1816 u100 100),Z6893,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R Z2740 u54 54)⟩,⟨⟨(R u71 Z361 71),Z4119,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1118,(R (R Z5444 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2070,Z7052,Z2070,Z2070⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u28 (R u12 Z562 12) 28),Z4419,(R u28 (R u12 Z562 12) 28),(R u28 (R u12 Z562 12) 28)⟩,⟨Z1282,(R (R Z5698 u36 36) u100 100),Z1282,Z1282⟩,⟨Z2243,Z7289,Z2243,Z2243⟩,Z3211⟩,⟨⟨(R Z805 u76 76),Z4924,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1560,(R Z6755 u95 95),Z1560,Z1560⟩,⟨(R Z2504 u128 128),(R Z7793 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R (R Z4995 u36 36) u100 100),Z864,Z864⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),Z6793,(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,Z2619⟩,⟨⟨Z288,Z3824,Z288,Z288⟩,⟨Z1003,(R Z5241 u114 114),Z1003,Z1003⟩,⟨(R (R Z1948 u46 46) u54 54),Z6920,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u126 Z2812 126)⟩,⟨⟨(R u65 Z428 65),(R (R Z4206 u36 36) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),(R Z5576 u114 114),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z7179 u95 95),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,(R u57 Z2944 57)⟩,⟨⟨(R Z676 u46 46),(R (R Z4480 u36 36) u100 100),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R (R Z1389 u92 92) u95 95),Z6115,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z7405,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3671,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z915 u114 114),Z5066,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1712,Z6818,Z1712,Z1712⟩,Z2651⟩,⟨⟨(R u7 Z315 7),Z3874,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1044,Z5330,Z1044,Z1044⟩,⟨(R u7 Z1984 7),Z6956,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2850⟩,⟨⟨(R Z488 u76 76),Z4251,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1217,Z5646,Z1217,Z1217⟩,⟨Z2189,Z7210,Z2189,Z2189⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 Z713 7),(R (R Z4512 u36 36) u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1447,Z6615,Z1447,Z1447⟩,⟨(R Z2427 u45 45),Z7506,(R Z2427 u45 45),(R Z2427 u45 45)⟩,Z3441⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,⟨Z958,Z5111,Z958,Z958⟩,⟨(R Z1787 u36 36),Z6875,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2679⟩,⟨⟨(R u71 Z333 71),Z4060,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1081,Z5377,Z1081,Z1081⟩,⟨(R u71 Z2021 71),(R Z7008 u95 95),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2873⟩,⟨⟨Z545,Z4336,Z545,Z545⟩,⟨(R u57 Z1242 57),(R (R Z5673 u36 36) u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2226,(R Z7262 u95 95),Z2226,Z2226⟩,(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩,⟨⟨(R u12 Z770 12),(R Z4679 u114 114),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u62 Z1507 62),Z6732,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7627,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),Z3786,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u28 Z979 28),(R (R Z5137 u36 36) u100 100),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1894,Z6897,Z1894,Z1894⟩,Z2748⟩,⟨⟨(R u71 Z365 71),(R (R Z4142 u36 36) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1127 u94 94),(R (R Z5449 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2078 u100 100),(R Z7059 u95 95),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z2908⟩,⟨⟨(R u28 (R u12 Z566 12) 28),(R (R Z4423 u36 36) u100 100),(R u28 (R u12 Z566 12) 28),(R u28 (R u12 Z566 12) 28)⟩,⟨(R u28 Z1302 28),(R (R Z5704 u36 36) u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2269,Z7294,Z2269,Z2269⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z809 u76 76),Z4938,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1575,Z6759,Z1575,Z1575⟩,⟨(R u57 Z2509 57),Z7824,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3583,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z823 1),Z4947,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u28 Z1607 28),Z6767,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3800,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z984 28),Z5191,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u109 Z1905 109),Z6902,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2758⟩,⟨⟨(R u71 Z370 71),Z4175,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1137 7),(R (R Z5509 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,Z7084,Z2083,Z2083⟩,Z2917⟩,⟨⟨(R u109 Z632 109),(R Z4447 u114 114),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6031,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2323 109),Z7326,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3642,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z885,(R Z5015 u114 114),Z885,Z885⟩,⟨(R u1 Z1675 1),Z6801,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2632⟩,⟨⟨Z295,Z3829,Z295,Z295⟩,⟨Z1015,(R (R Z5249 u36 36) u100 100),Z1015,Z1015⟩,⟨Z1962,Z6932,Z1962,Z1962⟩,Z2826⟩,⟨⟨(R u12 Z453 12),Z4215,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1197,(R (R Z5591 u36 36) u100 100),Z1197,Z1197⟩,⟨Z2160,(R Z7193 u95 95),Z2160,Z2160⟩,(R u121 Z2956 121)⟩,⟨⟨Z683,(R (R (R Z4491 u36 36) u100 100) u114 114),Z683,Z683⟩,⟨(R u28 Z1395 28),Z6245,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2390 126),(R Z7435 u95 95),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z5078,Z935,Z935⟩,⟨(R Z1735 u36 36),Z6828,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2658⟩,⟨⟨(R u71 Z321 71),Z3879,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1064,Z5351,Z1064,Z1064⟩,⟨(R u7 Z1993 7),Z6968,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2856⟩,⟨⟨Z493,(R (R Z4266 u36 36) u100 100),Z493,Z493⟩,⟨Z1223,(R (R Z5658 u36 36) u100 100),Z1223,Z1223⟩,⟨Z2206,Z7224,Z2206,Z2206⟩,(R u124 (R u121 Z3045 121) 124)⟩,⟨⟨(R u7 Z722 7),Z4541,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z6715,Z1461,Z1461⟩,⟨Z2437,Z7520,Z2437,Z2437⟩,Z3456⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3760,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z968,(R Z5121 u114 114),Z968,Z968⟩,⟨Z1802,Z6885,Z1802,Z1802⟩,Z2699⟩,⟨⟨(R u7 Z338 7),Z4080,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1100 u54 54),(R Z5405 u114 114),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2038,Z7025,Z2038,Z2038⟩,Z2878⟩,⟨⟨(R u12 Z553 12),(R (R Z4374 u36 36) u100 100),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1270 121),(R (R Z5689 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2235,Z7273,Z2235,Z2235⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u12 Z776 12),Z4904,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u62 Z1516 62),Z6743,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2489,Z7675,Z2489,Z2489⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3596,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),Z4966,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u28 Z1617 28),Z6785,(R u28 Z1617 28),(R u28 Z1617 28)⟩,Z2576⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3806,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u28 Z988 28),Z5198,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u109 Z1914 109),Z6909,(R u109 Z1914 109),(R u109 Z1914 109)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u1 Z398 1),Z4192,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5526 u36 36) u100 100) u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2112 121),Z7107,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R Z2929 u128 128)⟩,⟨⟨Z646,(R (R Z4470 u36 36) u100 100),Z646,Z646⟩,⟨(R u28 Z1346 28),Z6053,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u109 Z2336 109),Z7336,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3649,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z895,Z5020,Z895,Z895⟩,⟨(R u65 Z1695 65),Z6810,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2640⟩,⟨⟨(R u7 Z302 7),Z3837,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1020 u92 92),(R (R Z5254 u36 36) u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z1972,Z6940,Z1972,Z1972⟩,Z2833⟩,⟨⟨Z473,Z4227,Z473,Z473⟩,⟨Z1206,(R (R Z5595 u36 36) u100 100),Z1206,Z1206⟩,⟨Z2175,Z7198,Z2175,Z2175⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z701 u94 94),(R (R Z4498 u36 36) u100 100),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 (R u12 Z1400 12) 28),(R Z6313 u95 95),(R u28 (R u12 Z1400 12) 28),(R u28 (R u12 Z1400 12) 28)⟩,⟨Z2401,(R Z7455 u95 95),Z2401,Z2401⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3696,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z942,Z5083,Z942,Z942⟩,⟨(R Z1760 u100 100),(R Z6855 u95 95),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2662⟩,⟨⟨(R u71 Z326 71),Z3883,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1073,(R (R Z5356 u36 36) u100 100),Z1073,Z1073⟩,⟨(R u71 Z2007 71),Z6979,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2862⟩,⟨⟨Z519,Z4276,Z519,Z519⟩,⟨Z1228,(R (R Z5663 u36 36) u100 100),Z1228,Z1228⟩,⟨Z2219,Z7235,Z2219,Z2219⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z736 71),Z4575,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1490,Z6719,Z1490,Z1490⟩,⟨(R u109 Z2443 109),(R Z7600 u95 95),(R u109 Z2443 109),(R u109 Z2443 109)⟩,Z3495⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3775,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z972 28),(R (R Z5128 u36 36) u100 100),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1813 u100 100),Z6889,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2719⟩,⟨⟨(R u7 Z342 7),(R Z4099 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1106,Z5427,Z1106,Z1106⟩,⟨(R Z2053 u36 36),Z7040,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z2897⟩,⟨⟨(R u12 Z557 12),(R Z4399 u114 114),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1277 121),(R (R (R Z5694 u36 36) u100 100) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,Z7284,Z2240,Z2240⟩,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z798,Z4914,Z798,Z798⟩,⟨Z1554,Z6751,Z1554,Z1554⟩,⟨Z2498,(R Z7781 u95 95),Z2498,Z2498⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),Z4987,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z6789,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128)⟩,(R Z2586 u54 54)⟩,⟨⟨Z270,Z3821,Z270,Z270⟩,⟨Z999,(R (R Z5223 u36 36) u100 100),Z999,Z999⟩,⟨Z1928,Z6914,Z1928,Z1928⟩,(R u126 Z2800 126)⟩,⟨⟨(R u65 Z422 65),Z4201,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),Z5541,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z7147,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,(R u57 Z2940 57)⟩,⟨⟨Z657,(R (R Z4475 u36 36) u100 100),Z657,Z657⟩,⟨Z1381,Z6083,Z1381,Z1381⟩,⟨(R (R u109 Z2346 109) u125 125),Z7387,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3665,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z912 u114 114),(R (R Z5061 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u65 Z1703 65),Z6814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2645⟩,⟨⟨(R u7 Z308 7),Z3866,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1027,(R (R Z5315 u36 36) u100 100),Z1027,Z1027⟩,⟨Z1976,(R Z6950 u95 95),Z1976,Z1976⟩,Z2846⟩,⟨⟨Z485,Z4239,Z485,Z485⟩,⟨Z1210,(R Z5619 u114 114),Z1210,Z1210⟩,⟨(R Z2185 u122 122),Z7203,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z705,(R (R Z4503 u36 36) u100 100),Z705,Z705⟩,⟨(R u28 (R u12 Z1408 12) 28),(R Z6457 u95 95),(R u28 (R u12 Z1408 12) 28),(R u28 (R u12 Z1408 12) 28)⟩,⟨Z2409,(R Z7460 u95 95),Z2409,Z2409⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z948,Z5102,Z948,Z948⟩,⟨(R (R Z1764 u100 100) u114 114),Z6865,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,Z2666⟩,⟨⟨(R u71 Z330 71),Z3947,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1077,(R (R Z5360 u36 36) u100 100),Z1077,Z1077⟩,⟨(R u71 Z2016 71),Z6987,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2866⟩,⟨⟨(R Z541 u76 76),(R (R Z4323 u36 36) u100 100),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1232,(R (R Z5668 u36 36) u100 100),Z1232,Z1232⟩,⟨Z2223,(R Z7259 u95 95),Z2223,Z2223⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z749 71),Z4608,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6725,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2463,Z7607,Z2463,Z2463⟩,Z3503⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3782,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z976,(R (R Z5133 u36 36) u100 100),Z976,Z976⟩,⟨Z1817,Z6894,Z1817,Z1817⟩,(R Z2741 u54 54)⟩,⟨⟨(R u71 Z362 71),Z4123,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1123 u94 94),(R (R Z5445 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2072,Z7054,Z2072,Z2072⟩,(R (R Z2904 u54 54) u64 64)⟩,⟨⟨(R u28 (R u12 Z563 12) 28),Z4420,(R u28 (R u12 Z563 12) 28),(R u28 (R u12 Z563 12) 28)⟩,⟨Z1288,(R (R Z5699 u36 36) u100 100),Z1288,Z1288⟩,⟨(R u12 Z2246 12),Z7290,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3231⟩,⟨⟨(R Z806 u76 76),(R (R Z4925 u36 36) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1563,Z6756,Z1563,Z1563⟩,⟨(R Z2505 u128 128),(R Z7795 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R (R (R Z4996 u36 36) u100 100) u114 114),Z875,Z875⟩,⟨Z1659,Z6794,Z1659,Z1659⟩,Z2620⟩,⟨⟨Z291,Z3825,Z291,Z291⟩,⟨Z1006,Z5242,Z1006,Z1006⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6923 u95 95),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u126 Z2813 126)⟩,⟨⟨(R u65 Z430 65),(R (R Z4207 u36 36) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1171 71),Z5583,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,Z7185,Z2136,Z2136⟩,(R u57 Z2945 57)⟩,⟨⟨(R Z677 u46 46),(R (R Z4486 u36 36) u100 100),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1390 u92 92) u95 95),Z6139,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z7411,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3674,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z916 u114 114),Z5068,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1720,Z6821,Z1720,Z1720⟩,Z2652⟩,⟨⟨(R u7 Z317 7),Z3875,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,Z5339,Z1046,Z1046⟩,⟨(R u7 Z1986 7),Z6957,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2851⟩,⟨⟨(R Z489 u76 76),Z4252,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1219,(R (R Z5653 u36 36) u100 100),Z1219,Z1219⟩,⟨Z2194,Z7219,Z2194,Z2194⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z714 7),Z4516,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1449,Z6635,Z1449,Z1449⟩,⟨(R u109 Z2428 109),Z7507,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z5112,Z961,Z961⟩,⟨(R Z1788 u36 36),Z6877,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2689 u36 36)⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,⟨Z1082,Z5379,Z1082,Z1082⟩,⟨(R u71 Z2022 71),Z7010,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2874⟩,⟨⟨(R u12 Z547 12),Z4344,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u57 Z1248 57),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2230,(R Z7263 u95 95),Z2230,Z2230⟩,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩,⟨⟨(R u12 Z771 12),(R Z4683 u114 114),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u62 Z1509 62),Z6733,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7641,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3519⟩⟩,⟨⟨⟨Z194,Z3787,Z194,Z194⟩,⟨Z980,Z5152,Z980,Z980⟩,⟨(R Z1897 u45 45),Z6898,(R Z1897 u45 45),(R Z1897 u45 45)⟩,Z2749⟩,⟨⟨(R u71 Z366 71),(R (R Z4143 u36 36) u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1128 u94 94),(R (R Z5450 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2079 u100 100),Z7068,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z2910⟩,⟨⟨Z599,(R (R Z4424 u36 36) u100 100),Z599,Z599⟩,⟨Z1305,(R (R Z5706 u36 36) u100 100),Z1305,Z1305⟩,⟨(R u124 Z2271 124),Z7295,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3254⟩,⟨⟨(R Z810 u76 76),Z4939,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1577,Z6760,Z1577,Z1577⟩,⟨(R u57 Z2512 57),Z7831,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3585,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4949,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u28 Z1611 28),Z6774,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3801,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z985 28),Z5194,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u109 Z1908 109),Z6903,(R u109 Z1908 109),(R u109 Z1908 109)⟩,Z2761⟩,⟨⟨Z386,Z4177,Z386,Z386⟩,⟨(R u7 Z1139 7),(R Z5515 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2086 57),Z7087,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z2920⟩,⟨⟨(R u109 Z635 109),Z4455,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6035,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u109 Z2325 109),Z7329,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3644,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,Z5016,Z887,Z887⟩,⟨(R u65 Z1689 65),Z6806,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2633⟩,⟨⟨Z296,Z3830,Z296,Z296⟩,⟨(R Z1017 u92 92),(R (R Z5251 u36 36) u100 100),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1966,Z6933,Z1966,Z1966⟩,Z2827⟩,⟨⟨(R u12 Z456 12),Z4216,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1203,(R (R (R Z5592 u36 36) u100 100) u114 114),Z1203,Z1203⟩,⟨(R Z2161 u46 46),Z7194,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2957 121)⟩,⟨⟨Z689,(R (R (R Z4492 u36 36) u100 100) u114 114),Z689,Z689⟩,⟨(R u28 Z1396 28),Z6247,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2391 126),Z7440,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z938,Z5079,Z938,Z938⟩,⟨Z1743,Z6833,Z1743,Z1743⟩,Z2659⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1067,(R (R Z5352 u36 36) u100 100),Z1067,Z1067⟩,⟨(R u7 Z1995 7),Z6975,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2857⟩,⟨⟨(R u12 Z496 12),(R (R Z4267 u36 36) u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1225,(R (R Z5659 u36 36) u100 100),Z1225,Z1225⟩,⟨Z2207,Z7226,Z2207,Z2207⟩,(R u124 (R u121 Z3046 121) 124)⟩,⟨⟨(R u7 Z723 7),Z4543,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1469,Z6716,Z1469,Z1469⟩,⟨(R u109 Z2438 109),(R Z7538 u95 95),(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3761,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z5122,Z969,Z969⟩,⟨Z1803,Z6886,Z1803,Z1803⟩,(R u124 Z2701 124)⟩,⟨⟨(R u7 Z339 7),Z4083,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1101 u54 54),Z5409,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2044,Z7026,Z2044,Z2044⟩,Z2884⟩,⟨⟨(R u28 (R u12 Z554 12) 28),(R (R Z4376 u36 36) u100 100),(R u28 (R u12 Z554 12) 28),(R u28 (R u12 Z554 12) 28)⟩,⟨(R u121 Z1271 121),(R (R Z5690 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2236,Z7274,Z2236,Z2236⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u12 Z777 12),Z4908,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u62 Z1518 62),Z6744,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2491,(R Z7701 u95 95),Z2491,Z2491⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3606,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4967 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u28 Z1623 28),Z6786,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R Z2581 u54 54)⟩,⟨⟨Z247,Z3808,Z247,Z247⟩,⟨Z989,(R Z5202 u114 114),Z989,Z989⟩,⟨Z1920,Z6911,Z1920,Z1920⟩,(R Z2769 u125 125)⟩,⟨⟨(R u65 Z415 65),Z4196,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R (R Z5528 u36 36) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u109 Z2115 109) 121),Z7112,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,(R Z2930 u128 128)⟩,⟨⟨Z652,(R (R Z4471 u36 36) u100 100),Z652,Z652⟩,⟨(R u28 Z1347 28),Z6071,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R u109 Z2342 109) u125 125),Z7337,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z901,Z5057,Z901,Z901⟩,⟨(R u65 Z1698 65),Z6811,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2642⟩,⟨⟨(R u7 Z304 7),Z3839,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1021 u92 92),(R (R Z5255 u36 36) u100 100),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z1973,Z6946,Z1973,Z1973⟩,Z2836⟩,⟨⟨Z476,(R Z4231 u114 114),Z476,Z476⟩,⟨Z1207,(R (R Z5597 u36 36) u100 100),Z1207,Z1207⟩,⟨Z2177,Z7199,Z2177,Z2177⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R Z702 u94 94),(R (R Z4499 u36 36) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u28 (R u12 Z1402 12) 28),(R Z6315 u95 95),(R u28 (R u12 Z1402 12) 28),(R u28 (R u12 Z1402 12) 28)⟩,⟨Z2406,(R Z7456 u95 95),Z2406,Z2406⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3707,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,Z5085,Z943,Z943⟩,⟨(R (R Z1761 u100 100) u114 114),Z6857,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,Z2663⟩,⟨⟨(R u71 Z327 71),Z3884,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1074,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1074,Z1074⟩,⟨(R u71 Z2010 71),Z6980,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2863⟩,⟨⟨Z535,Z4278,Z535,Z535⟩,⟨Z1229,(R (R Z5665 u36 36) u100 100),Z1229,Z1229⟩,⟨Z2220,Z7237,Z2220,Z2220⟩,(R u121 Z3056 121)⟩,⟨⟨(R u71 Z740 71),Z4576,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),Z6720,(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2452,(R Z7601 u95 95),Z2452,Z2452⟩,Z3498⟩⟩,⟨⟨⟨Z179,Z3776,Z179,Z179⟩,⟨Z973,(R (R Z5129 u36 36) u100 100),Z973,Z973⟩,⟨(R Z1814 u100 100),Z6890,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2735⟩,⟨⟨(R u7 Z343 7),Z4107,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1114,(R (R Z5431 u36 36) u100 100),Z1114,Z1114⟩,⟨Z2054,Z7048,Z2054,Z2054⟩,(R (R Z2899 u54 54) u64 64)⟩,⟨⟨(R u28 (R u12 Z558 12) 28),Z4407,(R u28 (R u12 Z558 12) 28),(R u28 (R u12 Z558 12) 28)⟩,⟨(R u121 Z1279 121),(R (R (R Z5695 u36 36) u100 100) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2241,Z7286,Z2241,Z2241⟩,(R u126 Z3207 126)⟩,⟨⟨Z800,Z4921,Z800,Z800⟩,⟨Z1556,Z6752,Z1556,Z1556⟩,⟨(R Z2501 u128 128),(R Z7786 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3612,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),Z4990,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z6790,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128)⟩,Z2613⟩,⟨⟨Z284,Z3822,Z284,Z284⟩,⟨Z1000,(R Z5229 u114 114),Z1000,Z1000⟩,⟨Z1931,Z6918,Z1931,Z1931⟩,(R u126 Z2806 126)⟩,⟨⟨(R u65 Z424 65),Z4203,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5545 u114 114),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2123 121),Z7158,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2942 57)⟩,⟨⟨Z663,(R (R Z4476 u36 36) u100 100),Z663,Z663⟩,⟨Z1387,Z6087,Z1387,Z1387⟩,⟨(R (R u109 Z2347 109) u125 125),Z7398,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3666,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z913 u114 114),Z5062,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u65 Z1704 65),Z6815,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2646⟩,⟨⟨(R u7 Z309 7),Z3868,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1032,Z5327,Z1032,Z1032⟩,⟨Z1977,Z6952,Z1977,Z1977⟩,Z2848⟩,⟨⟨Z486,Z4240,Z486,Z486⟩,⟨Z1213,(R Z5640 u114 114),Z1213,Z1213⟩,⟨(R Z2187 u122 122),Z7204,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3018⟩,⟨⟨(R u7 Z707 7),(R (R Z4510 u36 36) u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u28 (R u12 Z1411 12) 28),Z6471,(R u28 (R u12 Z1411 12) 28),(R u28 (R u12 Z1411 12) 28)⟩,⟨(R Z2425 u45 45),Z7490,(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z950,(R (R Z5103 u36 36) u100 100),Z950,Z950⟩,⟨Z1765,Z6866,Z1765,Z1765⟩,Z2667⟩,⟨⟨(R u71 Z331 71),Z4055,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1078,(R (R Z5362 u36 36) u100 100),Z1078,Z1078⟩,⟨(R u71 Z2018 71),Z6990,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2868⟩,⟨⟨(R Z543 u76 76),Z4332,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1233,(R (R Z5669 u36 36) u100 100),Z1233,Z1233⟩,⟨Z2224,(R Z7260 u95 95),Z2224,Z2224⟩,(R u121 Z3060 121)⟩,⟨⟨Z758,Z4620,Z758,Z758⟩,⟨(R (R Z1499 u95 95) u125 125),Z6726,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2472,Z7615,Z2472,Z2472⟩,Z3505⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3783,(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z977,(R (R Z5134 u36 36) u100 100),Z977,Z977⟩,⟨Z1871,Z6895,Z1871,Z1871⟩,(R Z2743 u54 54)⟩,⟨⟨(R u71 Z363 71),Z4126,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1124 u94 94),(R (R Z5447 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2076,Z7055,Z2076,Z2076⟩,Z2905⟩,⟨⟨(R u12 Z564 12),(R (R Z4421 u36 36) u100 100),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u28 Z1290 28),(R (R Z5701 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u12 Z2249 12),Z7291,(R u12 Z2249 12),(R u12 Z2249 12)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z807 u76 76),Z4927,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1566,Z6757,Z1566,Z1566⟩,⟨(R Z2506 u128 128),(R Z7796 u95 95),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3632,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R (R Z4998 u36 36) u100 100),Z877,Z877⟩,⟨(R u1 Z1663 1),Z6795,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2621⟩,⟨⟨Z292,Z3826,Z292,Z292⟩,⟨Z1008,Z5243,Z1008,Z1008⟩,⟨Z1951,Z6925,Z1951,Z1951⟩,(R u126 Z2818 126)⟩,⟨⟨Z436,(R (R Z4208 u36 36) u100 100),Z436,Z436⟩,⟨(R u71 Z1174 71),(R (R Z5587 u36 36) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2145,Z7187,Z2145,Z2145⟩,(R u57 Z2946 57)⟩,⟨⟨(R Z678 u46 46),(R (R Z4487 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1391 u92 92),Z6175,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z7414 u95 95),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3675,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,Z5074,Z917,Z917⟩,⟨Z1729,Z6822,Z1729,Z1729⟩,Z2655⟩,⟨⟨(R u71 Z318 71),Z3876,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1049,(R (R Z5340 u36 36) u100 100),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6958,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2852⟩,⟨⟨(R Z490 u76 76),Z4254,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1220,(R (R Z5654 u36 36) u100 100),Z1220,Z1220⟩,⟨Z2196,Z7220,Z2196,Z2196⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z716 7),(R Z4531 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1450,Z6679,Z1450,Z1450⟩,⟨(R u109 Z2429 109),Z7509,(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3446⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3756,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z964,(R (R Z5115 u36 36) u100 100),Z964,Z964⟩,⟨(R Z1789 u36 36),Z6878,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2690 u36 36) u60 60)⟩,⟨⟨(R u7 Z335 7),Z4064,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1087,Z5381,Z1087,Z1087⟩,⟨(R u71 Z2023 71),Z7016,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2875⟩,⟨⟨(R u28 (R u12 Z549 12) 28),Z4350,(R u28 (R u12 Z549 12) 28),(R u28 (R u12 Z549 12) 28)⟩,⟨(R u57 Z1251 57),(R (R Z5676 u36 36) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2232,(R Z7264 u95 95),Z2232,Z2232⟩,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩,⟨⟨Z773,(R Z4691 u114 114),Z773,Z773⟩,⟨(R u62 Z1510 62),Z6735,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2484,(R Z7659 u95 95),Z2484,Z2484⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u28 Z981 28),Z5153,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u109 Z1899 109),Z6899,(R u109 Z1899 109),(R u109 Z1899 109)⟩,Z2751⟩,⟨⟨(R u71 Z367 71),(R (R Z4144 u36 36) u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1129,(R (R Z5451 u36 36) u100 100),Z1129,Z1129⟩,⟨Z2080,Z7070,Z2080,Z2080⟩,Z2911⟩,⟨⟨(R Z621 u45 45),Z4435,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1313,(R Z5775 u114 114),Z1313,Z1313⟩,⟨(R u124 Z2274 124),(R Z7298 u95 95),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z811,(R (R Z4940 u36 36) u100 100),Z811,Z811⟩,⟨Z1578,Z6761,Z1578,Z1578⟩,⟨(R u57 Z2518 57),Z7847,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3589,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),Z4951,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u28 Z1612 28),Z6780,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3803,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z986,Z5195,Z986,Z986⟩,⟨Z1909,Z6905,Z1909,Z1909⟩,Z2764⟩,⟨⟨Z387,Z4179,Z387,Z387⟩,⟨(R u7 Z1141 7),(R (R Z5521 u36 36) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),Z7089,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z2923⟩,⟨⟨(R u109 Z641 109),Z4457,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6041,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨(R u109 Z2330 109),Z7332,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z888,Z5017,Z888,Z888⟩,⟨(R u65 Z1692 65),Z6807,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2634⟩,⟨⟨Z297,Z3831,Z297,Z297⟩,⟨(R Z1018 u92 92),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z1969,Z6934,Z1969,Z1969⟩,Z2828⟩,⟨⟨Z459,Z4219,Z459,Z459⟩,⟨Z1204,(R (R Z5593 u36 36) u100 100),Z1204,Z1204⟩,⟨(R Z2162 u46 46),Z7195,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 Z2961 121)⟩,⟨⟨Z691,(R (R Z4494 u36 36) u100 100),Z691,Z691⟩,⟨(R u28 (R u12 Z1397 12) 28),Z6271,(R u28 (R u12 Z1397 12) 28),(R u28 (R u12 Z1397 12) 28)⟩,⟨(R u126 Z2393 126),Z7442,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z940,Z5081,Z940,Z940⟩,⟨Z1756,(R Z6851 u95 95),Z1756,Z1756⟩,Z2660⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,(R (R Z5353 u36 36) u100 100),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z6976,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2858⟩,⟨⟨(R u12 Z499 12),(R (R Z4268 u36 36) u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1226,(R (R Z5660 u36 36) u100 100),Z1226,Z1226⟩,⟨Z2212,Z7227,Z2212,Z2212⟩,(R u124 (R u121 Z3047 121) 124)⟩,⟨⟨(R u7 Z725 7),Z4563,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1470,Z6717,Z1470,Z1470⟩,⟨(R u109 Z2439 109),(R Z7569 u95 95),(R u109 Z2439 109),(R u109 Z2439 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3762,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z970,Z5126,Z970,Z970⟩,⟨Z1805,Z6887,Z1805,Z1805⟩,(R u124 Z2710 124)⟩,⟨⟨(R u7 Z340 7),Z4084,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1102 u54 54),Z5411,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2050,Z7037,Z2050,Z2050⟩,Z2885⟩,⟨⟨(R u12 Z555 12),Z4383,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1274 121),(R (R Z5692 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2237,Z7275,Z2237,Z2237⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z787,(R (R Z4909 u36 36) u100 100),Z787,Z787⟩,⟨(R u62 Z1519 62),Z6749,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2493,(R Z7704 u95 95),Z2493,Z2493⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),Z4978,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1630 u64 64),Z6787,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R Z2582 u54 54)⟩,⟨⟨Z267,Z3809,Z267,Z267⟩,⟨(R u28 Z990 28),(R (R Z5210 u36 36) u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1924,Z6912,Z1924,Z1924⟩,(R Z2770 u125 125)⟩,⟨⟨(R u65 Z418 65),Z4199,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R (R Z5529 u36 36) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2117 121),(R Z7144 u95 95),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2938 57)⟩,⟨⟨Z653,(R (R Z4472 u36 36) u100 100),Z653,Z653⟩,⟨(R u28 Z1349 28),Z6075,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z7367 u95 95),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z5059,Z904,Z904⟩,⟨(R u65 Z1700 65),Z6812,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2643⟩,⟨⟨(R u7 Z305 7),Z3854,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1022 u92 92),(R (R Z5257 u36 36) u100 100),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z1974,Z6947,Z1974,Z1974⟩,Z2837⟩,⟨⟨Z483,(R Z4232 u114 114),Z483,Z483⟩,⟨Z1208,Z5599,Z1208,Z1208⟩,⟨Z2180,Z7201,Z2180,Z2180⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R Z703 u94 94),(R (R Z4500 u36 36) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1405 28),Z6319,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2407,(R Z7457 u95 95),Z2407,Z2407⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3708,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z945,Z5087,Z945,Z945⟩,⟨(R (R Z1762 u100 100) u114 114),Z6858,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,Z2664⟩,⟨⟨(R u71 Z328 71),Z3885,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1075,(R (R Z5358 u36 36) u100 100),Z1075,Z1075⟩,⟨(R u71 Z2012 71),Z6981,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2864⟩,⟨⟨Z538,Z4310,Z538,Z538⟩,⟨Z1230,(R (R (R Z5666 u36 36) u100 100) u114 114),Z1230,Z1230⟩,⟨Z2221,(R Z7239 u95 95),Z2221,Z2221⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z742 71),Z4587,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R Z6722 u95 95),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2454,(R Z7602 u95 95),Z2454,Z2454⟩,Z3500⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3778,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z974,(R (R Z5131 u36 36) u100 100),Z974,Z974⟩,⟨(R Z1815 u100 100),(R Z6892 u95 95),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2738⟩,⟨⟨(R u7 Z344 7),Z4111,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1115,(R (R Z5443 u36 36) u100 100),Z1115,Z1115⟩,⟨(R Z2055 u36 36),Z7049,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R (R Z2900 u54 54) u64 64)⟩,⟨⟨(R u28 (R u12 Z560 12) 28),Z4408,(R u28 (R u12 Z560 12) 28),(R u28 (R u12 Z560 12) 28)⟩,⟨(R u121 Z1280 121),(R (R (R Z5697 u36 36) u100 100) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,Z7287,Z2242,Z2242⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z804,Z4923,Z804,Z804⟩,⟨Z1557,Z6753,Z1557,Z1557⟩,⟨(R Z2503 u128 128),(R Z7790 u95 95),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R (R Z4992 u36 36) u100 100),Z859,Z859⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z6792,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,Z2616⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z1002,(R (R Z5235 u36 36) u100 100),Z1002,Z1002⟩,⟨Z1937,Z6919,Z1937,Z1937⟩,(R u126 Z2807 126)⟩,⟨⟨(R u65 Z427 65),(R (R Z4205 u36 36) u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5550,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z7173,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,(R u57 Z2943 57)⟩,⟨⟨(R Z674 u46 46),(R (R Z4478 u36 36) u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R (R Z1388 u92 92) u95 95),Z6103,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z7399,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3341⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨(R Z914 u114 114),Z5063,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1706,Z6817,Z1706,Z1706⟩,Z2649⟩,⟨⟨(R u7 Z310 7),Z3873,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1038,(R (R Z5328 u36 36) u100 100),Z1038,Z1038⟩,⟨(R u7 Z1981 7),Z6953,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2849⟩,⟨⟨(R Z487 u76 76),Z4243,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1215,Z5643,Z1215,Z1215⟩,⟨(R Z2188 u122 122),(R Z7206 u95 95),(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z4511 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R u28 Z1416 28) u60 60),Z6611,(R (R u28 Z1416 28) u60 60),(R (R u28 Z1416 28) u60 60)⟩,⟨Z2426,(R Z7492 u95 95),Z2426,Z2426⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z952,Z5105,Z952,Z952⟩,⟨Z1779,Z6869,Z1779,Z1779⟩,Z2670⟩,⟨⟨(R u71 Z332 71),Z4056,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1079,(R Z5376 u114 114),Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z7003 u95 95),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2872⟩,⟨⟨(R Z544 u76 76),Z4334,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1234,(R (R Z5671 u36 36) u100 100),Z1234,Z1234⟩,⟨Z2225,(R Z7261 u95 95),Z2225,Z2225⟩,(R u124 Z3105 124)⟩,⟨⟨(R u12 Z765 12),(R Z4651 u114 114),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u62 Z1504 62),Z6731,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7624,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),Z3784,(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u28 Z978 28),(R (R Z5135 u36 36) u100 100),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R Z1893 u45 45),Z6896,(R Z1893 u45 45),(R Z1893 u45 45)⟩,(R Z2744 u54 54)⟩,⟨⟨(R u71 Z364 71),Z4130,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1126 u94 94),(R (R (R Z5448 u36 36) u100 100) u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2077 u100 100),Z7056,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z2907⟩,⟨⟨(R u28 (R u12 Z565 12) 28),(R (R Z4422 u36 36) u100 100),(R u28 (R u12 Z565 12) 28),(R u28 (R u12 Z565 12) 28)⟩,⟨(R u28 Z1299 28),(R (R Z5702 u36 36) u100 100),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u12 Z2255 12),Z7293,(R u12 Z2255 12),(R u12 Z2255 12)⟩,(R Z3233 u64 64)⟩,⟨⟨Z808,(R Z4931 u114 114),Z808,Z808⟩,⟨Z1574,Z6758,Z1574,Z1574⟩,⟨Z2507,Z7822,Z2507,Z2507⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3633,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R (R Z4999 u36 36) u100 100),Z879,Z879⟩,⟨(R u1 Z1666 1),Z6798,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2623⟩,⟨⟨Z293,Z3827,Z293,Z293⟩,⟨Z1009,(R (R Z5247 u36 36) u100 100),Z1009,Z1009⟩,⟨Z1953,Z6926,Z1953,Z1953⟩,(R Z2821 u114 114)⟩,⟨⟨Z440,Z4211,Z440,Z440⟩,⟨Z1182,(R (R Z5588 u36 36) u100 100),Z1182,Z1182⟩,⟨(R Z2157 u46 46),Z7189,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z2948 57)⟩,⟨⟨Z679,(R (R Z4488 u36 36) u100 100),Z679,Z679⟩,⟨(R (R Z1392 u92 92) u95 95),Z6207,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u126 Z2386 126),Z7417,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3677,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z928,Z5075,Z928,Z928⟩,⟨Z1732,Z6823,Z1732,Z1732⟩,Z2656⟩,⟨⟨(R u71 Z319 71),Z3877,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1051,Z5345,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z6959,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2853⟩,⟨⟨Z491,Z4256,Z491,Z491⟩,⟨Z1221,(R (R Z5656 u36 36) u100 100),Z1221,Z1221⟩,⟨Z2198,Z7222,Z2198,Z2198⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z719 7),Z4539,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1458,Z6713,Z1458,Z1458⟩,⟨(R u109 Z2430 109),Z7510,(R u109 Z2430 109),(R u109 Z2430 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3758,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z966,Z5118,Z966,Z966⟩,⟨(R Z1790 u36 36),Z6880,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R Z2691 u36 36) u60 60)⟩,⟨⟨(R u7 Z336 7),(R (R Z4074 u36 36) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,(R Z5384 u114 114),Z1088,Z1088⟩,⟨Z2024,Z7022,Z2024,Z2024⟩,Z2876⟩,⟨⟨(R u12 Z551 12),Z4366,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1265 121),(R (R Z5679 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2233,Z7266,Z2233,Z2233⟩,(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩,⟨⟨Z774,Z4711,Z774,Z774⟩,⟨(R u62 Z1513 62),Z6736,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2485,Z7672,Z2485,Z2485⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3795,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,Z5162,Z982,Z982⟩,⟨(R u109 Z1902 109),Z6900,(R u109 Z1902 109),(R u109 Z1902 109)⟩,Z2755⟩,⟨⟨(R u71 Z368 71),Z4163,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1132 7),(R (R Z5453 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2081 u100 100),(R Z7073 u95 95),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z2914⟩,⟨⟨(R Z625 u45 45),Z4441,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1322,Z5779,Z1322,Z1322⟩,⟨(R u124 Z2280 124),Z7308,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R (R (R Z3259 u95 95) u125 125) u128 128)⟩,⟨⟨(R u1 Z814 1),Z4942,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1579,Z6763,Z1579,Z1579⟩,⟨(R u121 Z2544 121),Z7850,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3569⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29037 ok29037)
